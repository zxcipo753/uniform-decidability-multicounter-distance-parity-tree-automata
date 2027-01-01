#!/usr/bin/env python3
"""Finite regression tests for multi-counter distance-parity tree automata.

Use Python 3.8 or later. The command line re-enables assertions if needed.
Each suite has its own scope for the game solver, action encoding, caches
and statistics. Only standard library imports are shared. These tests do not
implement general synthesis or verify the infinite and computability arguments.
"""
import argparse
import collections
import itertools as it
import json
import random
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from random import Random

if not __debug__:
    if __name__ != "__main__":
        raise RuntimeError("Import with assertions enabled.")
    # Optimization removes the checks themselves. Restart in isolation so
    # PYTHONOPTIMIZE cannot turn them off again.
    import os
    import sys
    os.execv(sys.executable, [sys.executable, "-I", "-B", "-W", "error",
                              os.path.abspath(__file__), *sys.argv[1:]])


def boundedness(extended):
    """Games, response tables, normalization, routing and private paths."""
    stats = collections.Counter()
    rng = random.Random(4802)
    WIN, LOSE = "even-sink", "odd-sink"  # From the perspective of Runner.


    class Game:
        """Total finite maximum-parity game, including explicit absorbing sinks."""

        def __init__(self):
            self.owner, self.colour, self.out = {}, {}, {}
            self.add(WIN, 0, 0, [WIN])
            self.add(LOSE, 1, 1, [LOSE])

        def add(self, x, owner, priority, edges):
            edges = tuple(dict.fromkeys(edges))
            self.owner[x] = owner
            self.colour[x] = priority
            self.out[x] = edges or ((LOSE if owner == 0 else WIN),)

        def solve(self):
            """Zielonka recursion with simultaneous positional strategies."""
            pred = {v: [] for v in self.out}
            for v, edges in self.out.items():
                for w in edges:
                    pred[w].append(v)

            def attract(arena, player, targets):
                todo = collections.deque(sorted(targets, key=serial.__getitem__))
                done, strategy = set(todo), {}
                while todo:
                    y = todo.popleft()
                    for x in pred[y]:
                        if x not in arena or x in done:
                            continue
                        if self.owner[x] == player:
                            strategy[x] = y
                        elif any(z in arena and z not in done for z in self.out[x]):
                            continue
                        done.add(x)
                        todo.append(x)
                return done, strategy

            def solve_sub(arena):
                if not arena:
                    return [set(), set()], [{}, {}]
                highest = max(self.colour[v] for v in arena)
                p = highest % 2
                other = 1 - p
                top = {v for v in arena if self.colour[v] == highest}
                a, reach = attract(arena, p, top)
                winners, strategy = solve_sub(arena - a)
                if not winners[other]:
                    winners[p].update(a)
                    strategy[p].update(reach)
                    for v in top:
                        if self.owner[v] == p:
                            strategy[p][v] = next(w for w in self.out[v] if w in arena)
                    return winners, strategy
                b, reach = attract(arena, other, winners[other])
                w, strat = solve_sub(arena - b)
                w[other].update(b)
                strat[other].update(reach)
                strat[other].update(strategy[other])
                return w, strat

            serial = {x: j for j, x in enumerate(self.out)}
            stats["parity_games"] += 1
            wins, strategies = solve_sub(set(self.out))
            assert (wins[0] | wins[1]) == set(self.out) and not (wins[0] & wins[1])
            for p, area in enumerate(wins):
                for x in area:
                    if self.owner[x] == p:
                        assert strategies[p][x] in self.out[x] and strategies[p][x] in area
                    else:
                        assert all(y in area for y in self.out[x])
                self.certify(area, p, strategies[p])
            return wins, strategies

        def certify(self, area, player, policy):
            """Independent cycle test of the returned positional certificate.

            After fixing policy, a losing path exists iff a vertex of some
            adverse priority p lies on a cycle using only priorities <= p.
            Check this by iterative Kosaraju, independently of attractors.
            """
            edges = {x: (policy[x],) if self.owner[x] == player else self.out[x]
                     for x in area}
            for p in {self.colour[x] for x in area if self.colour[x] % 2 != player}:
                nodes = {x for x in area if self.colour[x] <= p}
                rev = {x: [] for x in nodes}
                for x in nodes:
                    for y in edges[x]:
                        if y in nodes:
                            rev[y].append(x)
                seen, order = set(), []
                for x in nodes:
                    if x in seen:
                        continue
                    todo = [(x, False)]
                    while todo:
                        v, leaving = todo.pop()
                        if leaving:
                            order.append(v)
                        elif v not in seen:
                            seen.add(v)
                            todo.append((v, True))
                            todo.extend((w, False) for w in edges[v]
                                        if w in nodes and w not in seen)
                seen.clear()
                for x in reversed(order):
                    if x in seen:
                        continue
                    todo, component = [x], set()
                    while todo:
                        v = todo.pop()
                        if v not in seen:
                            seen.add(v)
                            component.add(v)
                            todo.extend(rev[v])
                    if len(component) > 1 or x in edges[x]:
                        assert all(self.colour[v] != p for v in component)
            stats["certified_regions"] += 1


    def actions(values, operations):
        assert len(values) == len(operations)
        assert all(op in ".ir" for op in operations)
        return tuple(0 if op == "r" else v + (op == "i")
                     for v, op in zip(values, operations))


    def accepts(tree, delta, count, cap, start="q"):
        """Rooted regular tree as list of (letter, left, right) records.

        delta(q, letter) is a disjunction of tuples of (direction, state,
        operation string, priority) occurrences. Occurrences may share directions.
        There is no counter argument to delta. Products use cap only in the solver.
        """
        game = Game()
        init = (0, start, (0,) * count)
        todo, seen = [init], {init}
        while todo:
            node = todo.pop()
            v, q, c = node
            letter, left, right = tree[v]
            offers = []
            for j, offer in enumerate(delta(q, letter)):
                choice = ("offer", node, j)
                offers.append(choice)
                replies = []
                for h, (direction, target, op, priority) in enumerate(offer):
                    event = ("step", choice, h)
                    replies.append(event)
                    after = actions(c, op)
                    dest = ((left, right)[direction], target, after)
                    if max(after, default=0) > cap:
                        dest = LOSE
                    elif dest not in seen:
                        seen.add(dest)
                        todo.append(dest)
                    game.add(event, 0, priority, [dest])
                game.add(choice, 1, 0, replies)
            game.add(node, 0, 0, offers)
        stats["tree_cap_queries"] += 1
        return init in game.solve()[0][0]


    def test_trees():
        one = [("a", 0, 0)]

        def same(q, ops, p):
            return [(0, q, ops, p), (1, q, ops, p)]

        def reset(q, a):
            return [same("t", "i", 3)] if q == "q" else [same("q", "r", 4)]

        assert [accepts(one, reset, 1, n) for n in range(3)] == [False, True, True]

        def split(q, a):
            if q == "q":
                return [[(0, "l", "i.", 1), (1, "r", ".i", 1)]]
            rows = {"l": ("ll", "i.", 3), "ll": ("l", "ri", 4),
                    "r": ("rr", ".i", 1), "rr": ("r", "ir", 2)}
            return [same(*rows[q])]

        # One growing coordinate deep inside each side, on incomparable branches.
        assert not any(accepts(one, split, 2, n) for n in range(5))

        def separate(q, a):
            if q == "q":
                return [[(0, "l", "i.", 1), (1, "r", ".i", 1)]]
            rows = {"l": ("ll", "ir", 3), "ll": ("l", "ri", 4),
                    "r": ("rr", "ri", 1), "rr": ("r", "ir", 2)}
            return [same(*rows[q])]

        assert [accepts(one, separate, 2, i) for i in range(4)] == [False, False, True, True]

        for p in (4, 5):
            def interleave(q, a):
                return [same(*{"q": ("a", "ir", 3), "a": ("b", "ii", p),
                               "b": ("q", "ri", 1)}[q])]
            assert [accepts(one, interleave, 2, i) for i in range(4)] == [
                False, False, p == 4, p == 4]

        def alt(q, a):
            if q == "q":
                return [[(0, "l", "..", 0), (0, "r", "..", 0)]]
            return separate(q, a)

        assert [accepts(one, alt, 2, i) for i in range(3)] == [False, True, True]

        def guess(q, a):
            if q == "q":
                return [[(0, k, ".", 0), (1, "ok", ".", 0)] for k in "ab"]
            if q == "ok" or q == a:
                return [same("ok", ".", 0)]
            return []

        assert all(accepts([("a", 1, 0), (ch, 1, 1)], guess, 1, 0) for ch in "ab")
        assert not any(all(ch == guess_ for ch in "ab") for guess_ in "ab")

        def finite_cost(q, a):
            if q == "ok" or (q in ("q", "wait") and a == "b"):
                return [same("ok", ".", 0)]
            if a == "b":
                return []
            return [[(0, mode, op, p), (1, "ok", ".", 0)]
                    for mode, op, p in [("all", ".", 0), ("wait", "i", 1)]
                    if q in ("q", mode)]

        assert accepts(one, finite_cost, 1, 0)
        for h in range(18):
            tree = [("a", i + 1, i) for i in range(h)] + [("b", h, h)]
            assert accepts(tree, finite_cost, 1, h)
            if h:
                assert not accepts(tree, finite_cost, 1, h - 1)
            stats["regular_witnesses"] += 1

        # A spine carrying disjoint finite bursts of lengths 1,...,h.
        # The infinite comb is an analytic example in the paper.
        def burst(q, a):
            return [same("q", {"a": "rr", "b": "ir", "c": "ri"}[a], 2)]
        for h in range(1, 11):
            tree = [("a", 0, 0)]
            spine = 0
            for j in reversed(range(1, h + 1)):
                branch = 0
                for _ in range(j):
                    tree.append(("b" if j % 2 else "c", branch, branch))
                    branch = len(tree) - 1
                tree.append(("a", spine, branch))
                spine = len(tree) - 1
            root = [("a", spine + 1, 1)] + [(l, x + 1, y + 1) for l, x, y in tree]
            assert not accepts(root, burst, 2, h - 1) and accepts(root, burst, 2, h)
            stats["comb_trees"] += 1

        # A regular three-level example with two identical-state arrivals at x.
        def fork(q, a):
            if q == "q":
                return [[(0, "x", op, 1), (1, "ok", "..", 0)] for op in ("i.", ".i")]
            if q == "x":
                return [[(0, "ok", "i.", 0), (1, "ok", ".i", 0)]]
            return [same("ok", "..", 0)]
        assert not accepts(one, fork, 2, 1) and accepts(one, fork, 2, 2)

        # Enumerate every root answer (direction and slot) and every x table.
        # Right at the root is immediately won by Runner. The only way to spoil
        # both histories on the left is to route them to different slots.
        for width in (1, 2):
            defeating = 0
            for table in it.product(it.product(range(2), range(width)), repeat=2):
                for reply in it.product(range(2), repeat=width):
                    stats["fork_tables"] += 1
                    defeated = []
                    for j, (side, slot) in enumerate(table):
                        v = actions((0, 0), ("i.", ".i")[j])
                        w = actions(v, ("i.", ".i")[reply[slot]])
                        defeated.append(side == 0 and max(w) > 1)
                    defeating += all(defeated)
            assert defeating == (0 if width == 1 else 2)


    # Hierarchical operation (kind, zero-based level), idle at level k.
    def primitive(k):
        return [(".", k)] + [(op, j) for j in range(k) for op in "ir"]


    def paid(c, op, mask):
        kind, i = op
        assert 0 <= mask < (1 << i)
        out = list(c)
        for j in range(i):
            if mask & (1 << j):
                out[j] += 1
                out[j + 1:] = [0] * (len(c) - j - 1)
        if kind != ".":
            out[i] = out[i] + 1 if kind == "i" else 0
            out[i + 1:] = [0] * (len(c) - i - 1)
        return tuple(out)


    def test_permutation():
        # Compute exact separate suprema at each (order,shadow) by relaxation.
        # Original values never determine an edge. Each coordinate update commutes
        # with componentwise maximum, so merging maxima is exact per coordinate.
        for k in (1, 2, 3):
            for n in range(4):
                key0 = (tuple(range(k)), (0,) * k)
                best, todo = {key0: (0,) * k}, collections.deque([key0])
                bound = (n + 1) ** k - 1
                while todo:
                    order, shadow = todo.popleft()
                    real = best[order, shadow]
                    for kind, i in primitive(k):
                        nxt = order
                        new = list(real)
                        if kind == "r":
                            new[order[i]] = 0
                            nxt = order[:i] + order[i + 1:] + (order[i],)
                        elif kind == "i":
                            new[order[i]] += 1
                        # Check the no-tick pointwise invariant at its least input.
                        minimal = [shadow[order.index(j)] for j in range(k)]
                        if kind != ".":
                            minimal[order[i]] = 0 if kind == "r" else minimal[order[i]] + 1
                        plain = paid(shadow, (kind, i), 0)
                        assert all(plain[j] <= minimal[nxt[j]] for j in range(k))
                        for mask in range(1 << i):
                            after = paid(shadow, (kind, i), mask)
                            if max(after) > n:
                                continue
                            stats["legal_paid_relaxations"] += 1
                            assert max(new) <= bound
                            key = (nxt, after)
                            old = best.get(key, (-1,) * k)
                            joined = tuple(map(max, old, new))
                            if joined != old:
                                best[key] = joined
                                todo.append(key)
                stats["permutation_products"] += len(best)
                assert max(map(max, best.values())) == bound


    # A row is a finite list of (operation, priority, possible targets).
    # Each row can be unfolded on a full tree, with one reply per direction.
    def random_rows(size, no_reset=False):
        options = primitive(2)
        if no_reset:
            options.remove(("r", 0))
        return [[(rng.choice(options), rng.randrange(3),
                  (rng.randrange(size), rng.randrange(size)))
                 for _ in range(rng.randint(1, 3))] for _ in range(size)]


    def full_product(rows, n, test=None):
        """Keep the maximum since the last outer reset, also on idle steps."""
        arena = Game()
        for x, peak, a, b in it.product(range(len(rows)), range(3),
                                        range(n + 1), range(n + 1)):
            node = (x, peak, a, b)
            offers = []
            for j, (op, priority, targets) in enumerate(rows[x]):
                for mask in range(1 << op[1]):
                    c = paid((a, b), op, mask)
                    if max(c) > n:
                        continue
                    choice = ("o", node, j, mask)
                    offers.append(choice)
                    after = max(peak, priority)
                    reset = op == ("r", 0)
                    high = reset and after == 2
                    replies = []
                    for target in targets:
                        y = (target, 0 if reset else after, *c)
                        replies.append(y if test is None else test(y, reset, high))
                    arena.add(choice, 1, priority, replies)
            arena.add(node, 0, 0, offers)
        return arena


    def configs(winning):
        return {q for q in winning if isinstance(q, tuple) and len(q) == 4 and
                isinstance(q[0], int)}


    def test_ranks():
        # Real low resets can continue forever. A later path can also choose
        # a priority-2 event followed by a priority-1 reset. A finite number
        # of these marked resets must not count as a recurring even peak.
        r, i, t, z = ("r", 0), ("i", 0), ("i", 1), (".", 2)
        example = [[(r, 1, (0, 0)), (t, 2, (1, 1))],
                   [(i, 0, (2, 2))],
                   [(r, 1, (3, 3))],
                   [(r, 1, (3, 3)), (z, 1, (3, 3))]]
        n, small = 3, 1
        for case, rows in enumerate([example] + [random_rows(4) for _ in range(18)]):
            direct = configs(full_product(rows, n).solve()[0][1])
            ranks, old = {}, set()
            # In a finite parity product a positional win excludes a reachable
            # cycle containing a distinguished reset. Iteration must recover
            # exactly the unrestricted winning set at the least high-event budget.
            for level in range(1 + len(direct) + 1):
                def previous(y, reset, high):
                    if high:
                        return LOSE if y in old else WIN
                    return y

                new = configs(full_product(rows, n, previous).solve()[0][1])
                assert old <= new <= direct
                for x in new - old:
                    ranks[x] = level
                if new == old:
                    break
                old = new
            assert new == direct
            if not case:
                assert ranks[0, 0, 0, 0] == 1
                assert ranks[3, 0, 0, 0] == 0
                assert ranks[0, 0, 0, n] == 1  # inserted tick is possible
            for (x, p, a, b), rank in ranks.items():
                if a < n:
                    assert ranks[x, p, a + 1, 0] <= rank
                    stats["rank_shifts"] += 1
                if b < n:
                    assert ranks[x, p, a, b + 1] <= rank
            inf = float("inf")
            for offset in range(n - small):
                for threshold in range(max(ranks.values(), default=0) + 2):
                    for strict in (False, True):
                        def good(v):
                            return v < threshold if strict else v <= threshold

                        def segment(y, reset, high):
                            x, p = y[:2]
                            check = 0 if reset else offset + small + 1
                            rank = ranks.get((x, p, check, 0), inf)
                            if high:
                                return LOSE if rank < threshold else WIN
                            return y if good(rank) else WIN

                        won = configs(full_product(rows, small, segment).solve()[0][1])
                        for x, p in it.product(range(len(rows)), range(3)):
                            if good(ranks.get((x, p, offset, 0), inf)):
                                assert (x, p, 0, 0) in won
                                stats["segment_entries"] += 1
                        stats["segment_games"] += 1
            stats["rank_arenas"] += 1


    def test_routing():
        # Exhaustive order types at the five offsets. The top number can
        # stand for infinity. Check the induction's local guarantees, without
        # assuming that each abstract tuple is realizable by an arena.
        old = 2
        outer = 4
        for ascending in it.combinations_with_replacement(range(6), 5):
            r0, b, h, u, last = reversed(ascending)
            for origin, step in it.product(("P", "S", "Y", "Z", "waiting", "U"),
                                          ("ordinary", "low", "high")):
                ordinary = step == "ordinary"
                if origin in ("P", "S"):
                    ok = ((h if origin == "P" else u) <= old if ordinary else
                          (r0 <= old if step == "low" else r0 < old))
                else:
                    limit = old if origin == "Y" else outer
                    ok = ((last if origin == "U" else b) if ordinary else r0) < limit
                if not ok:
                    continue
                stats["local_routing_cases"] += 1
                assert (last if ordinary else r0) < outer
                if origin in ("P", "Y") or (origin == "S" and not ordinary):
                    assert h <= old                  # cannot see full Z
                if origin == "Y" or (origin in ("P", "S") and step == "high"):
                    assert b < old
                if origin in ("S", "Z") and h > old:
                    assert u < outer
                    if ordinary and b >= outer:
                        stats["unfinished_survivors"] += 1
                if origin == "waiting" or (origin == "U" and not ordinary):
                    assert b < outer
                assert not (b < old and h > old)
        assert stats["unfinished_survivors"] > 0


    def test_phase_changes():
        """Width two, all monotone tuples at the incoming and the other position.

        Forget self-continuations. Every remaining edge is a transfer, including
        immediate termination/reactivation. Even this overapproximation must be
        acyclic for a finite height alphabet.
        """
        alpha = 3
        ranks = [tuple(reversed(t))
                 for t in it.combinations_with_replacement(range(alpha + 2), 5)]
        waiting = [(None, "G"), (None, "U")]
        active = list(it.product(range(alpha), "PSYZ"))
        transfers = {x: set() for x in waiting + active}
        for source in transfers:
            beta, part = source
            for incoming, kind in it.product(ranks, ("ordinary", "low", "high")):
                zero, b, h, u, last = incoming
                ordinary = kind == "ordinary"
                if part in ("P", "S"):
                    if ordinary:
                        ok = (h if part == "P" else u) <= beta
                    else:
                        ok = zero < beta if kind == "high" else zero <= beta
                elif part == "Y":
                    ok = (b if ordinary else zero) < beta
                elif part == "U":
                    ok = (last if ordinary else zero) < alpha
                else:
                    ok = (b if ordinary else zero) < alpha
                if not ok:
                    continue
                assert (last if ordinary else zero) < alpha
                for other in ranks + [None]:
                    maximum = max(b, other[1]) if other else None
                    full_y = (beta is not None and other is not None and
                              maximum < beta)
                    full_z = (beta is not None and other is not None and
                              min(h, other[2]) > beta)
                    assert not (full_y and full_z)
                    if full_z:
                        assert part in "SZ" and (part != "S" or ordinary)
                    if beta is None or full_z:
                        if maximum is not None and maximum < alpha:
                            target = (maximum, "P")
                            if full_z:
                                stats["immediate_reactivations"] += 1
                        elif full_z or (part == "U" and ordinary):
                            if full_z:
                                assert u < alpha
                            target = (None, "U")
                        else:
                            assert b < alpha
                            target = (None, "G")
                    elif full_y:
                        target = (maximum, "P")
                    elif part == "Z" and h <= beta:
                        target = (beta, "S")
                    elif part in "PS" and kind == "high":
                        assert zero < beta
                        target = (beta, "Y")
                    else:
                        target = source
                    stats["width_two_boundary_cases"] += 1
                    if target != source:
                        transfers[source].add(target)
        stats["transfer_edges"] = sum(map(len, transfers.values()))
        assert stats["immediate_reactivations"] > 0
        remaining = set(transfers)
        while remaining:
            sinks = {x for x in remaining if not (transfers[x] & remaining)}
            assert sinks, "a cycle would allow infinitely many transfers"
            remaining -= sinks


    def check_two_indices(rows, n):
        """Construct the two-index strategy on no-outer-reset finite products.

        The inner graphs here are exact positional products at cap n. Thus this
        exercises the assembly itself at equal caps and does not presuppose or
        verify a cap-independent lower-level compression.
        """
        direct = configs(full_product(rows, n).solve()[0][1])
        size = len(rows)
        U = [{x for x in range(size) if (x, 0, j, 0) in direct} for j in range(n + 1)]
        U.append(set(range(size)))
        assert all(x <= y for x, y in zip(U, U[1:]))
        minimum = [next(i for i in range(n + 2) if x in U[i]) for x in range(size)]
        inner = []
        for l in range(n + 1):
            game = Game()
            for x, b in it.product(range(size), range(n + 1)):
                offers = []
                for j, (op, p, targets) in enumerate(rows[x]):
                    mandatory = op == ("i", 0)
                    if mandatory and l == n:
                        continue
                    flags = (0,) if mandatory else range(1 << (op[1] - 1))
                    for mask in flags:
                        a, new = paid((l, b), op, mask << 1)
                        if max(a, new) > n:
                            continue
                        key = ("reply", x, b, j, mask)
                        offers.append(key)
                        # Insert a forced vertex so terminal replies keep their name.
                        named = []
                        for y in targets:
                            rule = ("named", key, y)
                            named.append(rule)
                            goal = LOSE if mandatory else (y, new)
                            game.add(rule, 1, 0, [goal if y in U[l + 1] else WIN])
                        game.add(key, 1, p, named)
                game.add((x, b), 0, 0, offers)
            wins, strategies = game.solve()
            assert all((x, 0) in wins[1] for x in U[l])
            inner.append(strategies[1])

        def route(x, index, simulated):
            assert minimum[x] <= index + 1
            if index > minimum[x]:
                stats["index_replacements"] += 1
                index, simulated = minimum[x], 0
            assert index in (minimum[x] - 1, minimum[x]) and 0 <= index <= n
            return x, index, simulated

        # Build all reachable legal plays at the actual cap and check that the
        # projected strategy is independent of the actual counter vector.
        initial = [(route(x, 0, 0), 0, 0) for x in U[0]]
        seen, todo = set(initial), list(initial)
        graph, table = Game(), {}
        while todo:
            pos = todo.pop()
            slot, a, b = pos
            x, l, sim = slot
            assert l <= a and sim <= b
            offers = []
            for j, (op, p, targets) in enumerate(rows[x]):
                for mask in range(1 << op[1]):
                    c, d = paid((a, b), op, mask)
                    if max(c, d) > n:
                        continue
                    tick, compulsory = bool(mask & 1), op == ("i", 0)
                    k, start = (l + 1, 0) if tick else (l, sim)
                    if tick:
                        assert minimum[x] <= k <= n
                        stats["optional_outer_replies"] += 1
                    if compulsory:
                        stats["compulsory_exits"] += 1
                    choice = ("reply", x, start, j, mask >> 1)
                    y = inner[k][choice][-1]
                    assert y in targets
                    nextsim = 0 if compulsory else paid((k, start), op, mask & ~1)[1]
                    dest = route(y, k + int(compulsory), nextsim)
                    key = (slot, j, mask)
                    assert table.setdefault(key, dest) == dest
                    node = (dest, c, d)
                    if node not in seen:
                        todo.append(node)
                        seen.add(node)
                    step = ("step", pos, j, mask)
                    offers.append(step)
                    graph.add(step, 1, p, [node])
            graph.add(pos, 0, 0, offers)
        assert seen <= graph.solve()[0][1]
        stats["two_index_positions"] += len(seen)
        stats["two_index_arenas"] += 1


    def test_indices():
        # X has a forced payment, then an idle odd loop permitting extra ticks.
        example = [[(("i", 0), 2, (1, 1))],
                   [((".", 2), 1, (1, 1)), (("i", 1), 1, (1, 1))]]
        for n in range(4):
            check_two_indices(example, n)
            for _ in range(12):
                check_two_indices(random_rows(4, no_reset=True), n)
        for key in ("compulsory_exits", "optional_outer_replies", "index_replacements"):
            assert stats[key] > 0


    # Matrix labels. The strings in ".ir" represent joined operation profiles.
    ORDER = ".ir"
    IDENTITY = frozenset((q, q, -1, "..") for q in (0, 1))


    @lru_cache(None)
    def join(a, b):
        return "".join(ORDER[max(ORDER.index(x), ORDER.index(y))] for x, y in zip(a, b))


    @lru_cache(200000)
    def multiply(left, right):
        return frozenset((x, z, max(p, q), join(c, d))
                         for x, y, p, c in left for w, z, q, d in right if w == y)


    def prod(word):
        value = IDENTITY
        for letter in word:
            value = multiply(value, letter)
        return value


    def sharp(f):
        good = frozenset((x, y, p, c) for x, y, p, c in f if x == y and "i" not in c)
        return multiply(multiply(f, good), f)


    def cheap_paths(word, cap):
        layer = {(q, q, -1, "..", (0, 0)) for q in (0, 1)}
        for letter in word:
            after = set()
            for x, y, p, c, v in layer:
                for mid, z, q, d in letter:
                    if y == mid:
                        w = actions(v, d)
                        if max(w) <= cap:
                            after.add((x, z, max(p, q), join(c, d), w))
            layer = after
        return frozenset(row[:4] for row in layer)


    def monoid(letters):
        found, todo = {IDENTITY: ()}, [IDENTITY]
        while todo:
            x = todo.pop()
            for y in letters:
                z = multiply(x, y)
                if z not in found:
                    found[z] = found[x] + (y,)
                    todo.append(z)
        return found


    def alphabet():
        return tuple(map(frozenset, [
            [(0, 0, 1, "i."), (1, 1, 2, ".i")],
            [(0, 1, 3, "ir"), (1, 0, 2, "ri")],
            [(0, 0, 2, "ri"), (0, 1, 3, "ir"), (1, 1, 1, "r.")],
            [(0, 0, 4, "rr"), (1, 1, 2, "..")],
        ]))


    def ideals(m):
        return {x: {multiply(u, v) for u in {multiply(y, x) for y in m} for v in m}
                for x in m}


    def stream_trial(word, n, index, stable):
        """Simulate the coverage policy. Retain full lists here to check the cuts."""
        need = 2 * (n + 1) ** 2 + 2
        lists = [[] for _ in stable]
        for pos, letter in enumerate(word):
            block = (letter, pos, pos + 1)
            for j, pending in enumerate(lists):
                pending.append(block)
                seq = [f for f, start, end in pending]
                value = prod(seq)
                assert index[value] >= j
                if index[value] == j:
                    assert all(index[f] == j for f in seq)
                    colours, idems, witness = {}, {}, None
                    suffix = [IDENTITY] * (len(seq) + 1)
                    for k in reversed(range(len(seq))):
                        suffix[k] = multiply(seq[k], suffix[k + 1])
                    prefix = IDENTITY
                    for k in range(1, len(seq)):
                        prefix = multiply(prefix, seq[k - 1])
                        colour = (prefix, suffix[k])
                        locations = colours.setdefault(colour, [])
                        if locations:
                            f = prod(seq[locations[-1]:k])
                            assert multiply(f, f) == f and f == idems.setdefault(colour, f)
                            stats["equal_colour_intervals"] += 1
                        locations.append(k)
                        if len(locations) >= need + 1:
                            witness = locations
                    if stable[j] or witness is None:
                        break
                    a, b = witness[0], witness[-1]
                    f = prod(seq[a:witness[1]])
                    value = prod(seq[:a] + [sharp(f)] + seq[b:])
                    assert index[value] > j
                    stats["online_shortenings"] += 1
                start, end = pending[0][1], pending[-1][2]
                block = value, start, end
                pending.clear()
                assert j + 1 < len(lists)
            blocks = [item for pending in reversed(lists) for item in pending]
            assert blocks[0][1] == 0 and blocks[-1][2] == pos + 1
            assert all(x[2] == y[1] for x, y in zip(blocks, blocks[1:]))
            assert cheap_paths(word[:pos + 1], n) <= prod(x[0] for x in blocks)
            stats["stream_prefixes"] += 1


    def test_matrices():
        letters = alphabet()
        exact = monoid(letters)
        for f, block in exact.items():
            assert cheap_paths(block, len(block)) == f
            if block and multiply(f, f) == f:
                for cap in range(3):
                    length = 2 * (cap + 1) ** 2 + 2
                    for copies in (length, length + 3):
                        assert cheap_paths(block * copies, cap) <= sharp(f)
                        assert sharp(f) <= cheap_paths(block * copies, 3 * len(block))
                        stats["idempotent_repetitions"] += 1
        # Include all the sharps as generators before computing ideals.
        generators = letters
        while True:
            m = monoid(generators)
            missing = {sharp(x) for x in m if multiply(x, x) == x} - set(m)
            if not missing:
                break
            generators += tuple(sorted(missing, key=lambda f: sorted(f)))
        ideal = {x: frozenset(items) for x, items in ideals(m).items()}
        classes = sorted(set(ideal.values()), key=lambda c: (-len(c), min(
            tuple(sorted(x)) for x in c)))
        index = {x: classes.index(ideal[x]) for x in m}
        stable = [None] * len(classes)
        for f in m:
            if multiply(f, f) != f:
                continue
            u = sharp(f)
            assert u <= f and multiply(u, u) == u
            assert multiply(f, u) == multiply(u, f) == u
            assert u == f or ideal[u] < ideal[f]
            j = index[f]
            assert stable[j] is None or stable[j] == (f == u)
            stable[j] = f == u
            stats["sharp_idempotents"] += 1
        stable = [s is not False for s in stable]
        stats["matrix_monoid_size"] = len(m)
        stats["matrix_classes"] = len(classes)
        assert not all(stable)
        for n in (0, 1, 2):
            for pattern in ((letters[0],), (letters[1],), (letters[2], letters[3])):
                stream_trial(pattern * 30, n, index, stable)
            for _ in range(8):
                stream_trial(tuple(rng.choice(letters) for _ in range(24)), n, index, stable)
        assert stats["online_shortenings"] > 0


    def test_checks():
        # Enumerate actual checked prefixes and all possible stop/continue
        # decisions. An S witness is a successful cheap check on the path.
        for n in range(3):
            for seq in it.product("irc.", repeat=6):
                real, high, low = 0, False, False
                b_live = {(0, True)}
                s_live = {(0, True)}
                found = False
                for op in seq:
                    if op == "c":
                        high |= real > n
                        low |= real <= n
                    elif op == "i":
                        real += 1
                    elif op == "r":
                        real = 0
                    for is_b, live in ((True, b_live), (False, s_live)):
                        after = set()
                        for v, active in live:
                            if op == "r":
                                after.add((0, True))
                            elif op == "i" and active:
                                after.add((v, False))
                                if v < n:
                                    after.add((v + 1, True))
                            elif op == "c" and is_b and not active:
                                continue
                            else:
                                if op == "c" and not is_b and active:
                                    found = True
                                after.add((v, active))
                        live.clear()
                        live.update(after)
                    assert bool(b_live) == (not high) and found == low
                    stats["check_prefixes"] += 1


    # Complementary tests. Here D denotes a hierarchical increment.
    ID, INC, RESET = ".", "+", "r"
    IDLE = (ID, ID)
    OK, BAD, START, LEN, MASS = ("yes",), ("no",), ("start",), ("length",), ("mass",)


    def update(counts, ops):
        assert len(counts) == len(ops)
        assert all(a in (ID, INC, RESET) for a in ops)
        return tuple(0 if a == RESET else c + (a == INC) for c, a in zip(counts, ops))


    # Each instruction is halt, increment(register, target), or
    # test/decrement(register, zero_target, positive_target). Only this generator
    # sees numerical machine registers. The checker below sees symbols alone.
    HALTER = (("+", 0, 1), ("+", 1, 2), ("-", 0, 3, 2),
              ("-", 1, 4, 3), ("h",))
    GROW = (("+", 0, 1), ("+", 1, 0))
    CYCLE = (("+", 0, 1), ("-", 0, 0, 0))


    def trace(machine, limit):
        pc, c = 0, [0, 0]
        result = []
        for _ in range(limit):
            result.append((pc, *c))
            op = machine[pc]
            if op[0] == "h":
                break
            i = op[1]
            if op[0] == "+":
                c[i] += 1
                pc = op[2]
            elif c[i] == 0:
                pc = op[2]
            else:
                c[i] -= 1
                pc = op[3]
        return result


    def symbols(trace_list):
        word = []
        for q, x, y in trace_list:
            word.extend([q] + ["x"] * x + ["|"] + ["y"] * y + [";"])
        return word


    def level_tree(prefix, period=("$",)):
        """Finite graph of an infinite tree. Both directions have the same suffix."""
        letters = list(prefix) + list(period)
        assert period
        following = list(range(1, len(letters))) + [len(prefix)]
        return [(a, nxt, nxt) for a, nxt in zip(letters, following)]


    def fork(left, right):
        """Identify roots of equal label, with the left and right subtrees independent."""
        assert left[0][0] == right[0][0]
        delta = len(left)
        result = list(left) + [(a, i + delta, j + delta) for a, i, j in right]
        result[0] = (left[0][0], left[0][1], right[0][2] + delta)
        return result


    def priority(state):
        if state == BAD:
            return 1
        if state[0] == "header":
            return 3
        if state[0] in ("X", "Y"):
            return 2
        return 0


    def parser(machine, state, letter):
        # Deterministic bad-syntax recognizer on one chosen branch.
        # A valid finite stop goes to BAD. A malformed prefix goes to OK.
        tag, pc, first, *flags = state
        if tag == "header":
            if letter == "$" and not first:
                return BAD
            if pc is None or letter != pc:
                return OK
            return ("X", pc, first, False)
        if tag == "X":
            if letter == "x" and not first:
                return ("X", pc, first, True)
            if letter == "|":
                return ("Y", pc, first, flags[0], False)
            return OK
        assert tag == "Y"
        if letter == "y" and not first:
            return ("Y", pc, first, flags[0], True)
        if letter != ";":
            return OK
        op = machine[pc]
        if op[0] == "h":
            target = None
        elif op[0] == "+":
            target = op[2]
        else:
            # Only a finite control bit recording a seen input symbol.
            target = op[3] if flags[op[1]] else op[2]
        return ("header", target, False)


    def offers(machine, state, letter):
        """Complete unguarded finite transition relation. No numeric budget argument."""
        if state == START:
            for q in (("header", 0, True), LEN, MASS):
                yield from offers(machine, q, letter)
        elif state in (OK, BAD):
            yield IDLE, state, state
        elif state in (LEN, MASS):
            ops, dest = IDLE, state
            if letter == "$":
                dest = OK
            elif type(letter) is int:
                ops = (INC, ID) if state == LEN else (RESET, ID)
            elif state == MASS:
                ops = {"x": (INC, ID), "|": (ID, RESET), "y": (ID, INC)}.get(letter, IDLE)
            yield ops, dest, dest
        else:
            nxt = parser(machine, state, letter)
            yield IDLE, nxt, OK
            yield IDLE, OK, nxt


    def zielonka(owners, priorities, successors):
        """Both winning regions of a finite total maximum-parity game."""
        def attract(player, target, arena):
            region = set(target)
            while True:
                add = set()
                for u in arena - region:
                    choices = successors[u] & arena
                    assert choices
                    if (bool(choices & region) if owners[u] == player else choices <= region):
                        add.add(u)
                if not add:
                    return region
                region.update(add)

        def solve(arena):
            if not arena:
                return [set(), set()]
            highest = max(priorities[u] for u in arena)
            p = highest % 2
            top = {u for u in arena if priorities[u] == highest}
            a = attract(p, top, arena)
            win = solve(arena - a)
            if not win[1 - p]:
                win[p].update(a)
                return win
            b = attract(1 - p, win[1 - p], arena)
            win = solve(arena - b)
            win[1 - p].update(b)
            return win

        return solve(set(owners))


    def capped_win(machine, tree, cap, initial=START):
        # Unfold the full regular tree only up to its graph, keeping *all*
        # nondeterministic moves and both universal children at every position.
        root = (0, initial, (0, 0))
        queue, seen = deque([root]), {root}
        lose = ("overflow",)
        own, col, succ = {lose: 1}, {lose: 1}, {lose: {lose}}
        while queue:
            vertex = queue.popleft()
            v, q, counts = vertex
            a, i, j = tree[v]
            own[vertex], col[vertex], succ[vertex] = 0, priority(q), set()
            for h, (ops, l, r) in enumerate(offers(machine, q, a)):
                after = update(counts, ops)
                if max(after) > cap:
                    succ[vertex].add(lose)
                    continue
                reply = ("reply", vertex, h)
                succ[vertex].add(reply)
                own[reply], col[reply] = 1, 0
                succ[reply] = {(i, l, after), (j, r, after)}
                for nxt in succ[reply]:
                    if nxt not in seen:
                        seen.add(nxt)
                        queue.append(nxt)
        win = zielonka(own, col, succ)
        assert not (win[0] & win[1]) and win[0] | win[1] == set(own)
        return root in win[0]


    def diagnostic_examples():
        honest = trace(HALTER, 20)
        assert honest == [(0, 0, 0), (1, 1, 0), (2, 1, 1), (2, 0, 1),
                          (3, 0, 1), (3, 0, 0), (4, 0, 0)]
        assert trace(CYCLE, 12) == [(0, 0, 0), (1, 1, 0)] * 6
        output = {}

        def check(name, machine, tree, predicted):
            wins = [capped_win(machine, tree, b) for b in range(predicted + 2)]
            assert wins == [False] * predicted + [True, True], (name, wins)
            output[name] = wins.index(True)

        good = level_tree(symbols(honest))
        check("halt_exact", HALTER, good, 1)
        check("initial_prefix", HALTER, level_tree(symbols(honest[:1])), 0)
        periodic = level_tree([], symbols(trace(CYCLE, 2)))
        check("diverge_periodic", CYCLE, periodic, 1)
        assert not capped_win(CYCLE, periodic, 8, LEN)
        assert not capped_win(CYCLE, periodic, 8, ("header", 0, True))
        assert capped_win(CYCLE, periodic, 1, MASS)
        for n in (1, 2, 3, 5, 8):
            increasing = trace(GROW, 2*n + 1)
            assert increasing[-1] == (0, n, n)
            check("grow_prefix_%d" % n, GROW, level_tree(symbols(increasing)), n)
            forged = honest[:2] + [(2, n, 1)] * n + honest[3:]
            assert (forged == honest) == (n == 1)
            fake = level_tree(symbols(forged))
            check("halt_loop_%d" % n, HALTER, fake, n)
            check("fork_honest_loop_%d" % n, HALTER, fork(good, fake), n)
        broken = level_tree(symbols(honest) + [1, "x", "|", ";"])
        check("after_halt", HALTER, broken, 0)
        check("malformed_right", HALTER, fork(fake, broken), 0)
        check("malformed_left", HALTER, fork(broken, fake), 0)
        check("unfinished_infinite_block", HALTER,
              level_tree(symbols(honest[:1]) + [1], ["x"]), 0)
        return output


    # Zero-based indices in these functions. A letter (base, i, mask) has
    # optional charges at the smaller indices whose bits are set.
    @lru_cache(None)
    def letters(k):
        base = [("E", k)] + [(z, i) for i in range(k) for z in ("D", "R")]
        return tuple((z, i, mask) for z, i in base for mask in range(1 << i))


    @lru_cache(None)
    def hierarchical(k, action):
        z, i, mask = action
        assert 0 <= mask < 1 << i
        ops = [(ID,)*j + (INC,) + (RESET,)*(k-j-1)
               for j in range(i) if mask & (1 << j)]
        if z == "D":
            ops.append((ID,)*i + (INC,) + (RESET,)*(k-i-1))
        elif z == "R":
            ops.append((ID,)*i + (RESET,)*(k-i))
        else:
            assert z == "E" and i == k
        return tuple(ops)


    @lru_cache(None)
    def physical(counts, action, cap):
        for ops in hierarchical(len(counts), action):
            counts = update(counts, ops)
            if max(counts) > cap:
                return None
        return counts


    def real_step(c, action):
        # Track true values by name in the current permutation. On promotion
        # a surviving name keeps its entire value. Only the reset name moves.
        z, i, _ = action
        if z == "R":
            return c[:i] + c[i+1:] + (0,)
        if z == "D":
            return c[:i] + (c[i]+1,) + c[i+1:]
        return c


    def normalization(k, b):
        # Reachability to a fixed point, with no finite length cutoff.
        # The componentwise check for the uncharged run uses a separate traversal.
        zero = (0,)*k
        stats = []
        for charged in (False, True):
            todo = deque([(zero, zero)])
            seen = {(zero, zero)}
            largest, edges = 0, 0
            alphabet = [a for a in letters(k) if charged or not a[2]]
            while todo:
                real, sim = todo.popleft()
                for a in alphabet:
                    new_real = real_step(real, a)
                    new_sim = physical(sim, a, b)
                    if charged:
                        if new_sim is None:
                            continue
                        assert max(new_real) <= (b+1)**k-1
                    else:
                        if max(new_real) > b:
                            continue
                        assert new_sim is not None
                        assert all(h <= v for h, v in zip(new_sim, new_real))
                    edges += 1
                    largest = max(largest, max(new_real))
                    if (new_real, new_sim) not in seen:
                        seen.add((new_real, new_sim))
                        todo.append((new_real, new_sim))
            stats.append(dict(states=len(seen), transitions=edges, max_real=largest))
        return stats


    def fresh_shift():
        assert physical((0, 1), ("D", 1, 0), 1) is None
        assert physical((1, 0), ("D", 1, 0), 1) == (1, 1)
        assert physical((0, 1), ("D", 1, 1), 1) == (1, 1)
        checked = 0
        for k in range(1, 5):
            for cap in range(1, 4):
                for a in range(cap):
                    for z, i, mask in letters(k):
                        fresh = physical((a+1,) + (0,)*(k-1), (z, i, mask), cap)
                        if fresh is None:
                            continue
                        inserted = (z, i, (mask | 1) if i else mask)
                        for inner in product(range(cap+1), repeat=k-1):
                            old = physical((a,) + inner, inserted, cap)
                            assert old is not None
                            assert all(x <= y for x, y in zip(old, fresh))
                            checked += 1
        return checked


    def adjacent_indices():
        visits = Counter()
        for n in range(17):
            for c in range(n+1):
                for j in range(c+1):
                    for m in range(j+2):
                        l = min(j, m)
                        assert l in (m-1, m) and 0 <= l <= c
                        assert (m != n+1) or c == l == n
                        for next_m in range(l+2):
                            assert min(l, next_m) <= c
                            visits["uncharged"] += 1
                        if c < n:
                            assert m <= l+1 <= c+1 <= n
                            for next_m in range(l+3):
                                # Optional charge has child graph l+1, with
                                # threshold <= l+2. Compulsory D_1 demands <= l+1.
                                index = min(l+1, next_m)
                                assert index in (next_m-1, next_m) and index <= c+1
                                visits["optional"] += 1
                                if next_m <= l+1:
                                    assert index == next_m
                                    visits["mandatory"] += 1
        return dict(visits)


    def colour_loops():
        count = 0
        alphabet = [(a, p) for a in ("E", "D1", "D2", "R1", "R2") for p in range(3)]
        for length in range(1, 5):
            for block in product(alphabet, repeat=length):
                # One traversal flushes arbitrary initial registers at every
                # recurrent reset level. Test limsup on the next traversal.
                regs = [2, 1]
                for _ in range(2):
                    shifted = []
                    for op, p in block:
                        regs = [max(c, p) for c in regs]
                        if op.startswith("R"):
                            i = int(op[1])-1
                            shifted.append((8 if i == 0 else 4) + regs[i])
                            regs[i] = 0
                        else:
                            shifted.append(p)
                assert max(shifted) % 4 == max(p for _, p in block)
                count += 1
        return count


    def rank_routes():
        """Finite local interface check, assuming the segment inequalities (grouping lower resets with ordinary moves)."""
        alpha = 4  # 5 represents infinity
        tuples = [t[::-1] for t in combinations_with_replacement(range(6), 5)]
        transfers, totals = set(), Counter()
        for w in (1, 2):
            space = [t for t in tuples if w > 1 or t[0] == t[1]]
            for t in space:
                r0, rb, rh, ru, rl = t
                # By symmetry the arrival is at the first position. Only the
                # two comparison ranks of a possible second position are read.
                others = [()] if w == 1 else [None] + sorted(set(x[1:3] for x in space))
                for other in others:
                    full = other is not None
                    maximum = max(rb, other[0]) if other else rb
                    minimum = min(rh, other[1]) if other else rh
                    activate = full and maximum < alpha
                    for old in [None] + list(range(alpha)):
                        waiting = old is None
                        drop = not waiting and full and maximum < old
                        terminate = not waiting and full and minimum > old
                        assert not (drop and terminate)
                        # The predicate next to each component is its guaranteed
                        # arrival contract (ordinary, marked), before rerouting.
                        contracts = ({"G": (rb < alpha, r0 < alpha),
                                      "A": (rl < alpha, r0 < alpha)}
                                     if waiting else
                                     {"P": (rh <= old, r0 < old),
                                      "S": (ru <= old, r0 < old),
                                      "Y": (rb < old, r0 < old),
                                      "Z": (rb < alpha, r0 < alpha)})
                        for origin, allowed in contracts.items():
                            if w == 1 and origin in ("G", "Y", "Z"):
                                continue
                            for mark in (False, True):
                                if not allowed[mark]:
                                    continue
                                totals["ordinary" if not mark else "marked"] += 1
                                assert (r0 if mark else rl) < alpha
                                if terminate:
                                    assert (origin == "S" and not mark) or origin == "Z"
                                    totals["full_Z"] += 1
                                next_beta = old
                                if drop or ((waiting or terminate) and activate):
                                    dest, next_beta = "P", maximum
                                    assert rb <= next_beta < alpha
                                    if drop:
                                        assert next_beta < old
                                elif waiting or terminate:
                                    next_beta = None
                                    if terminate:
                                        assert ru < alpha
                                        dest = "A"
                                    elif origin == "G" or mark:
                                        assert rb < alpha
                                        if origin == "A":
                                            assert r0 < alpha
                                        dest = "G"
                                    else:
                                        dest = "A"
                                elif origin == "Z":
                                    dest = "Z" if rh > old else "S"
                                elif origin == "Y" or mark:
                                    assert rb < old
                                    if origin in ("P", "S"):
                                        assert r0 < old
                                    dest = "Y"
                                else:
                                    dest = origin
                                src, dst = (w, old, origin), (w, next_beta, dest)
                                if src != dst:
                                    transfers.add((src, dst))
                                else:
                                    assert not drop and not terminate
                                    if origin in ("P", "S", "A"):
                                        assert not mark
        # All transfers between components must stop. Internal continuations
        # of a smaller graph are covered by its contract, not by this DAG test.
        nodes = {v for edge in transfers for v in edge}
        while nodes:
            removable = {v for v in nodes
                         if not any(x == v and y in nodes for x, y in transfers)}
            assert removable
            nodes -= removable
        totals["distinct_transfers"] = len(transfers)
        return dict(totals)


    def sparse_join(m1, m2):
        # Sparse 2-state matrices, one priority and two counter profiles.
        return frozenset((i, j, max(p, q), max(u, x), max(v, y))
                         for i, h, p, u, v in m1 for l, j, q, x, y in m2 if l == h)


    def sparse_sharp(f):
        d = [a for a in f if a[0] == a[1] and 1 not in a[3:]]
        return sparse_join(sparse_join(f, d), f)


    def profiles():
        # All subsets of two fixed small alphabets of edges. Among these test
        # every idempotent. Include I/R coordinates on opposite edges.
        stats = Counter()
        for alphabet in (
            [(i, j, p, u, v) for i, j in product(range(2), repeat=2)
             for p, u, v in [(0, 0, 0), (1, 1, 2), (2, 2, 1)]],
            [(i, j, p, u, v) for i, j in product(range(2), repeat=2)
             for p, u, v in [(2, 0, 1), (0, 2, 0), (1, 1, 2)]]):
            for mask in range(1 << len(alphabet)):
                f = frozenset(a for i, a in enumerate(alphabet) if mask & (1 << i))
                stats["matrices"] += 1
                if sparse_join(f, f) != f:
                    continue
                g = sparse_sharp(f)
                stats["idempotents"] += 1
                stats["stable"] += int(g == f)
                assert g <= f and sparse_join(g, g) == g
                assert sparse_join(f, g) == sparse_join(g, f) == g
                # Realize each profile of f as a single elementary vector.
                # Enumerate *all* reachable concrete profiles by dynamic
                # programming for capped paths of length s*(n+1)^k + 2.
                for n in (0, 1):
                    states = {(i, i, -1, 0, 0, 0, 0) for i in range(2)}
                    for _ in range(2*(n+1)**2 + 2):
                        reachable = set()
                        for start, h, p, u, v, a, b in states:
                            for l, j, q, x, y in f:
                                if h != l:
                                    continue
                                after_a = 0 if x == 2 else a+x
                                after_b = 0 if y == 2 else b+y
                                if max(after_a, after_b) <= n:
                                    reachable.add((start, j, max(p, q), max(u, x),
                                                   max(v, y), after_a, after_b))
                        states = reachable
                    assert all(v[:5] in g for v in states)
                    stats["covered_endpoints"] += len(states)
        return dict(stats)


    def complementary_checks():
        norms = {}
        for k in (1, 2, 3):
            for b in (0, 1, 2):
                plain, enlarged = normalization(k, b)
                assert enlarged["max_real"] == (b+1)**k-1
                norms["k%d_b%d" % (k, b)] = {"plain": plain, "charged": enlarged}
        results = dict(diagnostic_optima=diagnostic_examples(),
                       normalization=norms, shift_checks=fresh_shift(),
                       adjacent=adjacent_indices(), periodic_colours=colour_loops(),
                       rank_routing=rank_routes(), profiles=profiles())
        return results

    test_trees()
    test_permutation()
    test_ranks()
    test_routing()
    test_phase_changes()
    test_indices()
    test_matrices()
    test_checks()
    result = {"status": "PASS", "seed": 4802, "counts": dict(stats)}
    if extended:
        stats.clear()
        for seed in range(4803, 4813):
            rng.seed(seed)
            test_ranks()
            test_indices()
        result["additional_runs"] = {"seed_range_inclusive": [4803, 4812],
                                     "counts": dict(stats)}
    result["complementary"] = complementary_checks()
    return result


def domination(extended):
    """All-trace bounds, delayed routing and fair continuations."""
    stats = collections.Counter()
    R, O, I = -1, 0, 1


    def closure(starts, children):
        seen = set(starts)
        stack = list(seen)
        while stack:
            for w in children(stack.pop()):
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        return seen


    def update(z, a):
        return tuple(0 if d == R else x + d for x, d in zip(z, a))


    def pair_example():
        # The two directions have identical continuation on each level.
        # At the first c all counters reset and remain zero forever.
        @lru_cache(None)
        def value(z, remaining):
            if remaining == 0:
                return max(z)
            def rec(i):
                after = z[:i] + (z[i] + 1,) + z[i + 1:]
                return value(after, remaining - 1)
            return min(max(rec(i), rec(j)) for i, j in combinations(range(len(z)), 2))

        results = {}
        for k in (3, 4):
            for length in range(13):
                opt = value((0,) * k, length)
                assert opt == (length + k - 2) // (k - 1)
                results[k, length] = opt
                stats["pair_values"] += 1
        for cap in range(5):
            left = [results[3, t] for t in range(13) if results[4, t] <= cap]
            assert max(left) == results[3, 3 * cap] == (3 * cap + 1) // 2
        # If B counts b instead, every one of the trees above has zero
        # right value. There is no b anywhere on the inputs.
        assert results[4, 0] == 0 and results[3, 12] == 6


    # 1. All unordered pairs of edges per vertex, two vertices, four
    # (action, priority) labels and three fairness events. The vertices here
    # already include any trace state. Event 0 is quiet, 1 is an arrival,
    # and 2 is an arrival with emission. Fair iff Inf(arrival) -> Inf(emission).
    # Max-parity on 0 and 1 means that priority 1 must occur finitely often.
    def exact_fair_graph(graph):
        # Enumerate all nonempty closed walks by union of observed event bits.
        # An infinite counterexample has such a lasso: its recurrent edges form
        # a strongly connected graph and a closed walk can visit them all.
        fair_bases, bad_bases = set(), set()
        for start in range(2):
            seen = {(start, 0)}
            todo = list(seen)
            while todo:
                x, flags = todo.pop()
                for y, op, p, event in graph[x]:
                    mask = flags | (1 << event) | (p << 3)
                    if (y, mask) not in seen:
                        seen.add((y, mask))
                        todo.append((y, mask))
                    if y == start and ((mask & 4) or not (mask & 2)):
                        fair_bases.add(start)
                        if mask & 8:
                            bad_bases.add(start)
        # Direct cap-two product. Overflow remains a failure after a reset.
        seen = {(0, 0)}
        todo = list(seen)
        while todo:
            x, val = todo.pop()
            if x in bad_bases or (x in fair_bases and val == 3):
                return False
            for y, op, _, _ in graph[x]:
                z = 3 if val == 3 else (0 if op == R else val + op)
                if (y, z) not in seen:
                    seen.add((y, z))
                    todo.append((y, z))
        return True


    def live_graph_test(graph):
        # Independent two-vertex cycle calculation, without a counter product.
        # With both cross edges the vertices form one SCC. Otherwise only
        # self-loops can recur. Fair closed walks either use an emission or
        # consist entirely of quiet edges.
        rows = [[], []]
        quiet = [[], []]
        for x, row in enumerate(graph):
            rows[x] = list(row)
            quiet[x] = [e for e in row if e[3] == 0]

        def recurrent(sub):
            both = any(e[0] == 1 for e in sub[0]) and any(e[0] == 0 for e in sub[1])
            if both:
                yield {0, 1}, sub[0] + sub[1]
            else:
                for x in (0, 1):
                    loops = [e for e in sub[x] if e[0] == x]
                    if loops:
                        yield {x}, loops

        reach = {0, 1} if any(e[0] == 1 for e in rows[0]) else {0}
        live = set()
        for sub, need_emit in ((rows, True), (quiet, False)):
            for component, edges in recurrent(sub):
                if need_emit and not any(e[3] == 2 for e in edges):
                    continue
                live.update(component)
                if component & reach and any(e[2] for e in edges):
                    return False
        live.update(x for x in (0, 1) if any(e[0] in live for e in rows[x]))
        live &= reach
        no_reset = [[e for e in rows[x] if x in live and e[0] in live and e[1] != R]
                    for x in (0, 1)]
        return not any(any(e[1] == I for e in edges)
                       for _, edges in recurrent(no_reset))


    def exhaustive_graphs():
        labels = [(I, 0), (R, 0), (O, 0), (O, 1)]
        edges = [(y, op, p, event) for y in (0, 1)
                 for op, p in labels for event in range(3)]
        rows = list(combinations_with_replacement(edges, 2))
        for graph in product(rows, repeat=2):
            direct = exact_fair_graph(graph)
            assert live_graph_test(graph) == direct, graph
            stats["two_vertex_graphs"] += 1
            stats["two_vertex_positive"] += int(direct)
        assert stats["two_vertex_graphs"] == 90000
        # Dropping the live-prefix test falsely accepts the first example.
        # In the second, a cone with no fair continuation is harmless.
        wait, leave = (0, I, 0, 1), (1, O, 0, 2)
        good, dead = (1, O, 0, 2), (1, I, 0, 1)
        graph1 = ((wait, leave), (good, good))
        graph2 = (((0, O, 0, 2), leave), (dead, dead))
        assert not live_graph_test(graph1) and not exact_fair_graph(graph1)
        assert live_graph_test(graph2) and exact_fair_graph(graph2)
        # The only closed walks of graph1 from 0 are pure waits, all unfair.
        # Fair paths leave after any number of waits, then stay at vertex 1.
        for j in range(17):
            assert sum(e[1] == I for e in [wait] * j + [leave, good]) == j
        stats["guard_examples"] = 2


    # 2. A finite maximum-parity solver returning a policy, for both exact
    # cap games and qualitative trace games. Priorities are on edges of
    # alternating (controller, opponent) rounds, converted to vertices.
    def parity_game(root, choices):
        ids, queue = {}, collections.deque()
        owner, colour, edges = [], [], []

        def vertex(player, p):
            i = len(owner)
            owner.append(player)
            colour.append(p)
            edges.append([])
            return i

        def number(x):
            if x not in ids:
                ids[x] = vertex(0, 0)
                queue.append(x)
            return ids[x]

        number(root)
        while queue:
            x = queue.popleft()
            u = ids[x]
            for actions in choices(x):
                v = vertex(1, 0)
                edges[u].append(v)
                for y, priority in set(actions):
                    w = vertex(0, priority)
                    edges[v].append(w)
                    edges[w].append(number(y))
                assert edges[v]
            assert edges[u]
        pred = [[] for _ in edges]
        for x, row in enumerate(edges):
            for y in row:
                pred[y].append(x)

        def attract(arena, side, target):
            got, todo, policy = set(target), list(target), {}
            while todo:
                y = todo.pop()
                for x in pred[y]:
                    if x not in arena or x in got:
                        continue
                    if owner[x] == side:
                        policy[x] = y
                    elif any(z in arena and z not in got for z in edges[x]):
                        continue
                    got.add(x)
                    todo.append(x)
            return got, policy

        def solve(arena):
            if not arena:
                return [set(), set()], [{}, {}]
            p = max(colour[x] for x in arena)
            i = p % 2
            j = 1 - i
            top = {x for x in arena if colour[x] == p}
            a, pa = attract(arena, i, top)
            win, pol = solve(arena - a)
            if not win[j]:
                win[i].update(a)
                pol[i].update(pa)
                for x in top:
                    if owner[x] == i:
                        pol[i][x] = next(y for y in edges[x] if y in arena)
                return win, pol
            b, pb = attract(arena, j, win[j])
            final, fp = solve(arena - b)
            final[j].update(b)
            fp[j].update(pol[j])
            fp[j].update(pb)
            return final, fp

        win, pol = solve(set(range(len(edges))))
        # Verify both strategies without using the solver's recursion.
        # Search for a cycle containing an adverse priority p in the induced
        # subgraph with priorities <= p, from any vertex of the claimed region.
        assert win[0].isdisjoint(win[1]) and len(win[0] | win[1]) == len(edges)
        for side in (0, 1):
            chosen = {}
            for x in win[side]:
                ys = [pol[side][x]] if owner[x] == side else edges[x]
                assert all(y in win[side] and y in edges[x] for y in ys)
                chosen[x] = ys
            for p in {colour[x] for x in chosen if colour[x] % 2 != side}:
                sub = {x for x in chosen if colour[x] <= p}
                # Iterative Kosaraju on this threshold graph.
                back = {x: [] for x in sub}
                for x in sub:
                    for y in chosen[x]:
                        if y in sub:
                            back[y].append(x)
                seen, order = set(), []
                for start in sub:
                    if start in seen:
                        continue
                    stack = [start]
                    while stack:
                        x = stack.pop()
                        if x < 0:
                            order.append(~x)
                        elif x not in seen:
                            seen.add(x)
                            stack.append(~x)
                            stack.extend(y for y in chosen[x] if y in sub and y not in seen)
                left = set(sub)
                for start in reversed(order):
                    if start not in left:
                        continue
                    component = {start}
                    todo = [start]
                    left.remove(start)
                    while todo:
                        for x in back[todo.pop()]:
                            if x in left:
                                left.remove(x)
                                component.add(x)
                                todo.append(x)
                    if len(component) > 1 or start in chosen[start]:
                        assert all(colour[x] != p for x in component)
        stats["parity_games"] += 1
        stats["parity_vertices"] += len(edges)
        if ids[root] in win[1]:
            return None
        return {x: edges[u].index(pol[0][u]) for x, u in ids.items() if u in win[0]}


    # 3. Regular public history trees. A public edge (direction, signal, child)
    # models Inspector's direction and later summary moves. Several edges can
    # share a direction. Offers contain (direction, action id, next state).
    # Action labels are (two operations, good). Mode 0 uses F = Inf(signal),
    # E = Inf(good). Mode 1 uses F = Fin(signal), E = Fin(not good).
    class Instance:
        def __init__(self, public, table, labels, mode):
            self.public, self.table, self.labels, self.mode = public, table, labels, mode
            self.start = tuple(range(2 * len(labels)))
            self.lar = lru_cache(None)(self.monitor)
            for node, rows in enumerate(table):
                for offers in rows:
                    assert offers and all({d for d, _, _ in a} == {0, 1} for a in offers)
                assert public[node]
            self.live = self.live_nodes()

        def live_nodes(self):
            def next_all(x):
                return [z for _, _, z in self.public[x]]

            def next_quiet(x):
                return [z for _, event, z in self.public[x] if not event]

            recurrent = set()
            for x, row in enumerate(self.public):
                for _, event, y in row:
                    if self.mode == 0:
                        ok = event and x in closure([y], next_all)
                    else:
                        ok = not event and x in closure([y], next_quiet)
                    if ok:
                        recurrent.add(x)
            return {x for x in range(len(self.public)) if closure([x], next_all) & recurrent}

        def monitor(self, order, act, signal):
            # Muller-to-parity latest appearance record for the *qualitative*
            # the conditional parity and Streett test, on live vertices. Each letter is (act, signal).
            letter = 2 * act + signal
            pos = order.index(letter) + 1
            inf = order[:pos]
            moves = [self.labels[i // 2] for i in inf]
            sig = any(i % 2 for i in inf)
            fair = sig if self.mode == 0 else not sig
            even = any(g for _, g in moves) if self.mode == 0 else all(g for _, g in moves)
            streett = all(not any(ops[j] == I for ops, _ in moves)
                          or any(ops[j] == R for ops, _ in moves) for j in range(2))
            accept = streett and (not fair or even)
            new_order = (letter,) + tuple(i for i in order if i != letter)
            return new_order, 2 * pos - int(not accept)

        def choices(self, x, q):
            for offer in self.table[x][q]:
                yield [(y, r, a, sig) for d, sig, y in self.public[x]
                       for direction, a, r in offer if d == direction]

        def precise(self, cap):
            # Uses no live labels or LAR. None is the sticky overflow state.
            def expand(state):
                x, q, z = state
                for offer in self.choices(x, q):
                    actions = []
                    for y, r, a, sig in offer:
                        ops, good = self.labels[a]
                        z2 = None if z is None else update(z, ops)
                        if z2 is None or max(z2) > cap:
                            z2, good = None, False
                        if self.mode == 0:
                            p = 2 if good else int(sig)
                        else:
                            p = 2 if sig else int(not good)
                        actions.append(((y, r, z2), p))
                    yield actions
            return parity_game((0, 0, (0, 0)), expand) is not None

        def qualitative(self):
            def expand(state):
                if state is None:
                    yield [(None, 0)]
                    return
                x, q, order = state
                for offer in self.choices(x, q):
                    actions = []
                    for y, r, a, sig in offer:
                        if y not in self.live:
                            actions.append((None, 0))
                        else:
                            following, p = self.lar(order, a, sig)
                            actions.append(((y, r, following), p))
                    yield actions

            root = (0, 0, self.start) if 0 in self.live else None
            return parity_game(root, expand)

        def replay(self, policy):
            # At the public node we remember the *previous public signal*.
            # The table routes by (pre-round state, action) before the current
            # public signal is known. Reconstruct the full trace graph.
            if 0 not in self.live:
                stats["vacuous"] += 1
                return 0
            root = (0, 0, None, None)
            todo, graph = [root], {}
            while todo:
                key = todo.pop()
                if key in graph:
                    continue
                x, q, oldsig, slot = key
                s = self.start if slot is None else self.lar(*slot, oldsig)[0]
                idx = policy[x, q, s]
                # One offer and one route per occurrence, fixed now.
                offer = self.table[x][q][idx]
                routes = [(d, r, (s, a)) for d, a, r in offer]
                graph[key] = []
                for d, r, newslot in routes:
                    possible = set()
                    for direction, event, y in self.public[x]:
                        if direction != d or y not in self.live:
                            continue
                        possible.add(event)
                        newkey = (y, r, event, newslot)
                        nextstate = self.lar(*newslot, event)[0]
                        assert (y, r, nextstate) in policy
                        graph[key].append((newkey, newslot[1], event))
                        todo.append(newkey)
                    if len(possible) > 1:
                        stats["shared_routes_distinct_signals"] += 1
            # Exact largest counts by coordinatewise relaxation. Reachability
            # precedes the calculation, so starting a finite suffix at zero
            # cannot overestimate a maximum. An increase past |V| is a bug.
            values = {x: [0, 0] for x in graph}
            pending = list(graph)
            while pending:
                x = pending.pop()
                for y, a, _ in graph[x]:
                    moved = update(values[x], self.labels[a][0])
                    for j in range(2):
                        if moved[j] > values[y][j]:
                            values[y][j] = moved[j]
                            assert moved[j] <= len(graph)
                            pending.append(y)
            # Check F => E directly on the replay graph, independently of LAR.
            # A violation needs a cycle using the designated event and
            # avoiding good (mode 0) or avoiding signal (mode 1).
            sub = {}
            special = []
            for x in graph:
                sub[x] = []
                for y, a, sig in graph[x]:
                    good = self.labels[a][1]
                    if (good if self.mode == 0 else sig):
                        continue
                    sub[x].append(y)
                    if (sig if self.mode == 0 else not good):
                        special.append((x, y))
            for x, y in special:
                assert x not in closure([y], sub.__getitem__)
            stats["replayed_live_vertices"] += len(graph)
            return max(max(v) for v in values.values())


    def check_instance(case, expected_cap=None):
        exact = [case.precise(m) for m in range(3)]
        assert exact == sorted(exact)
        policy = case.qualitative()
        if policy is None:
            assert not any(exact)
            assert expected_cap is None
            stats["qualitative_loss"] += 1
        else:
            cap = case.replay(policy)
            if expected_cap is not None:
                assert cap == expected_cap
            assert (exact[cap] if cap < 3 else case.precise(cap))
            stats["qualitative_win"] += 1
            stats["max_extracted_cap"] = max(stats["max_extracted_cap"], cap)
        stats["regular_public_instances"] += 1
        return exact


    def alternating_tests():
        # Two histories arrive in the same direction and same state at the
        # next node. At cap one, the controller must choose the opposite
        # increment. Committing to one offer for both histories costs two.
        labels = (((I, O), True), ((O, I), True), ((R, R), True))
        public = [[(0, 1, 1), (1, 1, 1)], [(0, 1, 2), (1, 1, 2)],
                  [(0, 1, 2), (1, 1, 2)]]
        def both(a):
            return [(0, a, 0), (1, a, 0)]
        table = [[[[*both(0), *both(1)]]], [[both(0), both(1)]], [[both(2)]]]
        assert check_instance(Instance(public, table, labels, 0)) == [False, True, True]
        for fixed in (0, 1):
            locked = [table[0], [[both(fixed)]], table[2]]
            assert check_instance(Instance(public, locked, labels, 0)) == [False, False, True]

        # Both outputs of this single public node have direction 0.
        # The controller must keep changing offers to supply both resets.
        labels = (((I, R), True), ((R, I), True))
        case = Instance([[(0, 0, 0), (0, 1, 0)]], [[[both(0), both(1)]]], labels, 0)
        assert check_instance(case) == [False, True, True]

        # Separate the parity requirement on fair outcomes from the cost
        # requirement on all live prefixes. Mode 0 makes a waiting loop
        # unfair. The idle odd loop is safe, but its increment variant is
        # impossible at every uniform cap once a fair exit is available.
        public = [[(0, 0, 0), (1, 1, 1)], [(0, 1, 1), (1, 1, 1)]]
        table = [[[[(0, 0, 0), (1, 1, 0)]]], [[both(1)]]]
        for op in (O, I):
            labels = (((op, O), False), ((O, O), True))
            case = Instance(public, table, labels, 0)
            assert check_instance(case) == [op == O] * 3
            if op == I:
                assert case.qualitative() is None

        # Arbitrarily long forced finite bursts. The sharp cap is the burst
        # length, and both counters must be considered along the same trace.
        labels = (((I, O), True), ((O, I), True), ((R, R), True))
        for size in (1, 2, 3, 5, 9):
            public = [[(0, 0, x + 1), (0, 1, x + 1), (1, 0, x + 1)]
                      for x in range(size)] + [[(0, 1, 0), (1, 1, 0)]]
            table = [[[[*both(0), *both(1)]]] for _ in range(size)] + [[[both(2)]]]
            case = Instance(public, table, labels, 0)
            assert check_instance(case, size) == [m >= size for m in range(3)]
            assert not case.precise(size - 1) and case.precise(size)

        rng = random.Random(31301)
        families = [
            ((I, O), (O, I), (R, R)),
            ((R, I), (I, R), (O, O)),
            ((I, I), (R, O), (O, R)),
            ((I, O), (R, I), (R, R)),
        ]
        for trial in range(64):
            n = rng.randrange(1, 5)
            mode = trial % 2
            labels = tuple((ops, bool(rng.randrange(2))) for ops in families[trial // 2 % 4])
            if trial >= 56:
                labels = (((I, R), True), ((R, I), True), ((I, I), False))
            public, table = [], []
            for x in range(n):
                row = [(d, rng.randrange(2), rng.randrange(n)) for d in range(2)]
                if rng.randrange(2):
                    row.append((0, 1 - row[0][1], rng.randrange(n)))
                public.append(row)
                states = []
                for q in range(2):
                    offers = []
                    for _ in range(2):
                        dirs = [0, 1, rng.randrange(2)]
                        offers.append([(d, rng.randrange(3), rng.randrange(2)) for d in dirs])
                    if trial >= 56:
                        offers = [[(d, a, rng.randrange(2)) for d in (0, 0, 1)]
                                  for a in (0, 1)]
                    states.append(offers)
                table.append(states)
            check_instance(Instance(public, table, labels, mode))
        assert stats["shared_routes_distinct_signals"] > 0
        assert stats["qualitative_loss"] and stats["qualitative_win"]


    # 4. Projection with serial instructions and all optional tick subsets.
    # Keep the true vector in the search so no comparison is approximate.
    def projection_tests(extended):
        cases = [(1, 0), (1, 3), (2, 0), (2, 1), (2, 2),
                 (2, 3), (3, 0), (3, 1)]
        if extended:
            cases.append((3, 2))
        for k, b in cases:
            upper = (b + 1) ** k - 1
            maximum = 0
            zero = (0,) * k
            root = (tuple(range(k)), zero, zero)
            seen, todo = {root}, [root]
            while todo:
                perm, z, true = todo.pop()
                for i, op in [(k, O)] + list(product(range(k), (I, R))):
                    newperm, actual = list(perm), list(true)
                    if op == R:
                        actual[perm[i]] = 0
                        newperm.append(newperm.pop(i))
                    elif op == I:
                        actual[perm[i]] += 1
                    for ticks in range(1 << i):
                        y = list(z)
                        legal = True
                        for j in range(i):
                            if ticks & (1 << j):
                                y[j] += 1
                                legal &= y[j] <= b
                                y[j + 1:] = zero[j + 1:]
                        if not legal:
                            continue
                        if op == I:
                            y[i] += 1
                            if y[i] > b:
                                continue
                            y[i + 1:] = zero[i + 1:]
                        if op == R:
                            y[i:] = zero[i:]
                        assert max(actual) <= upper
                        maximum = max(maximum, max(actual))
                        new = (tuple(newperm), tuple(y), tuple(actual))
                        if new not in seen:
                            seen.add(new)
                            todo.append(new)
            assert maximum == upper
            stats["projection_cases"] += 1
            stats["projection_configurations"] += len(seen)


    # 5. Profile estimates for all 2 x 2 matrices on a single counter
    # and fixed priority 0. Here 0=idle, 1=increment, 2=reset are profile
    # labels. Each entry is realized by a one-instruction concrete edge.
    def compose(left, right):
        return frozenset((x, z, max(a, b)) for x, y, a in left
                         for w, z, b in right if y == w)


    def concrete_profiles(matrix, length, cap):
        # Direct actual-vector calculation independent of matrix powering.
        paths = {(q, q, 0, 0) for q in range(2)}
        for _ in range(length):
            nxt = set()
            for x, y, a, count in paths:
                for w, z, b in matrix:
                    if y != w:
                        continue
                    cost = 0 if b == 2 else count + int(b == 1)
                    if cost <= cap:
                        nxt.add((x, z, max(a, b), cost))
            paths = nxt
        return {(x, y, a) for x, y, a, count in paths}


    def profile_tests():
        universe = list(product(range(2), range(2), range(3)))
        for mask in range(1 << len(universe)):
            f = frozenset(x for i, x in enumerate(universe) if mask & (1 << i))
            stats["profile_matrices"] += 1
            if compose(f, f) != f:
                continue
            stats["idempotents"] += 1
            d = frozenset((x, y, a) for x, y, a in f if x == y and a != 1)
            sharp = compose(compose(f, d), f)
            assert sharp <= f
            assert compose(sharp, sharp) == compose(f, sharp) == compose(sharp, f) == sharp
            stats["strict_shortenings"] += int(sharp != f)
            for cap in range(3):
                r = 2 * (cap + 1) + 2
                for length in (r, r + 2):
                    assert concrete_profiles(f, length, cap) <= sharp
                    stats["coverage_tests"] += 1
            for length in (3, 4, 7, 10):
                assert sharp <= concrete_profiles(f, length, 3)
                stats["realization_tests"] += 1
        # Include end blocks at both sides of the longest idempotent factor.
        for q in range(2, 16):
            for a in range(q + 2):
                for b in range(q + 2 - a):
                    s = q + 1 - a - b
                    for t in range(1, s - 1):
                        # Factors of lengths t,1,s-t-1, taking t to be maximal.
                        if t >= s - t - 1:
                            assert a + 3 * t + b <= 3 * (q + 1)
                            stats["shortening_budgets"] += 1


    # 6. Resume eager shortening after any pending prefix.
    # The 15-element monoid uses a state permutation (identity or swap)
    # with every possible subset of the three one-counter labels. The
    # empty relation is shared. Enumerate pending-list automaton states
    # after arbitrary retentions, then retain only when no shortening is possible.
    def prefix_tests():
        monoid = {frozenset((x, x ^ flip, b) for x in (0, 1)
                            for b in range(3) if mask & (1 << b))
                  for mask in range(8) for flip in (0, 1)}
        assert len(monoid) == 15
        mul = {(x, y): compose(x, y) for x in monoid for y in monoid}
        assert set(mul.values()) <= monoid
        ideals = {x: frozenset(mul[mul[a, x], b] for a in monoid for b in monoid)
                  for x in monoid}
        classes = {frozenset(x for x in monoid if ideals[x] == ideal)
                   for ideal in set(ideals.values())}
        for cls in classes:
            idem = [x for x in cls if mul[x, x] == x]
            stable = []
            for x in idem:
                good = frozenset(t for t in x if t[0] == t[1] and t[2] != 1)
                sharp = compose(compose(x, good), x)
                assert sharp in monoid
                assert sharp == x or ideals[sharp] < ideals[x]
                stable.append(sharp == x)
            assert len(set(stable)) <= 1
            if all(stable):
                continue
            stats["unstable_classes"] += 1
            # Key: product, set of incomplete factorizations, found a triple.
            # A partial record consists of e, number of complete e factors,
            # and the current factor product (None means still empty).
            start = (None, frozenset(), False)
            todo, eager = [start], {}
            while todo:
                state = todo.pop()
                if state in eager:
                    continue
                eager[state] = set()
                p, parts, done = state
                for y in cls:
                    z = y if p is None else mul[p, y]
                    if z not in cls:
                        continue  # ordinary emission
                    found, after = done, set()
                    for e, j, u in parts | {(e, 0, None) for e in idem}:
                        v = y if u is None else mul[u, y]
                        after.add((e, j, v))
                        if v == e:
                            if j == 2:
                                found = True
                            else:
                                after.add((e, j + 1, None))
                    target = (z, frozenset(after), found)
                    todo.append(target)  # arbitrary earlier policy might retain
                    if not found:
                        eager[state].add(target)
            assert any(s[2] for s in eager)
            stats["pending_prefix_states"] += len(eager)
            # Delete sinks in the eager graph. A residue would support
            # infinite further arrivals without emission from some prefix.
            layers = 0
            left = set(eager)
            while left:
                sinks = {s for s in left if not (eager[s] & left)}
                assert sinks, "cycle after resumption of eager shortening"
                left -= sinks
                layers += 1
            assert layers <= 3 * len(monoid) ** 2 + 2
            stats["max_eager_layers"] = max(layers, stats["max_eager_layers"])
        assert stats["unstable_classes"] > 0

    pair_example()
    exhaustive_graphs()
    alternating_tests()
    projection_tests(extended)
    profile_tests()
    prefix_tests()
    return {"status": "PASS", "counts": dict(stats)}


def stabilization():
    """Regular witnesses, threshold translations, mixed reports and ranks."""
    stats = Counter()


    # -------- Maximum parity games, finite graph presentations --------

    def regions(owner, color, out):
        """Return the two winning regions via recursive attractors."""
        assert len(owner) == len(color) == len(out) and all(out)
        n = len(out)
        pred = [[] for _ in range(n)]
        for v, adj in enumerate(out):
            for w in adj:
                pred[w].append(v)

        def attract(arena, pl, target):
            seen = set(target)
            todo = deque(seen)
            while todo:
                v = todo.popleft()
                for u in pred[v]:
                    if u in arena and u not in seen:
                        if owner[u] == pl or all(w not in arena or w in seen
                                                 for w in out[u]):
                            seen.add(u)
                            todo.append(u)
            return seen

        def rec(arena):
            if not arena:
                return [set(), set()]
            p = max(color[v] for v in arena)
            i = p % 2
            top = {v for v in arena if color[v] == p}
            A = attract(arena, i, top)
            win = rec(arena - A)
            if not win[1-i]:
                win[i].update(A)
                return win
            B = attract(arena, 1-i, win[1-i])
            ans = rec(arena - B)
            ans[1-i].update(B)
            return ans

        result = rec(set(range(n)))
        assert result[0].isdisjoint(result[1]) and len(result[0] | result[1]) == n
        for i in (0, 1):
            for v in result[i]:
                quant = any if owner[v] == i else all
                assert quant(w in result[i] for w in out[v])
        stats["parity_games"] += 1
        return result


    def test_parity_solver():
        """Independent positional-strategy enumeration on small games."""
        gen = Random(730)
        for size in range(1, 6):
            for _ in range(24):
                owner = [gen.randrange(2) for _ in range(size)]
                color = [gen.randrange(6) for _ in range(size)]
                out = [tuple(sorted({gen.randrange(size), gen.randrange(size)}))
                       for _ in range(size)]
                plans = [[dict(zip(keys, vals)) for vals in product(*(out[v] for v in keys))]
                         for keys in [[v for v in range(size) if owner[v] == i]
                                      for i in (0, 1)]]

                def even(v, a, b):
                    nxt = {**a, **b}
                    path = []
                    while v not in path:
                        path.append(v)
                        v = nxt[v]
                    return max(color[w] for w in path[path.index(v):]) % 2 == 0

                expected = {v for v in range(size)
                            if any(all(even(v, a, b) for b in plans[1]) for a in plans[0])}
                assert expected == regions(owner, color, out)[0]
                stats["exhaustive_strategy_comparisons"] += 1


    def solve_rows(rows, start_memory, advance):
        """Rows of offers, each a tuple of replies (target, priority, operations).
        Build only reachable ordinary positions in the finite presentation.
        The opponent chooses the reply after the offer. Priorities are on replies.
        """
        owners, colors, edges = [], [], []

        def vertex(pl, prio):
            index = len(edges)
            owners.append(pl)
            colors.append(prio)
            edges.append([])
            return index

        lose = vertex(0, 1)
        edges[lose].append(lose)
        main = {}
        todo = deque()

        def entry(key):
            if key not in main:
                main[key] = vertex(0, 0)
                todo.append(key)
            return main[key]

        initial = entry((0, start_memory))
        while todo:
            q, mem = key = todo.popleft()
            for offer in rows[q]:
                reply = vertex(1, 0)
                edges[main[key]].append(reply)
                for target, priority, actions in offer:
                    res = advance(mem, priority, actions)
                    if res is None:
                        edges[reply].append(lose)
                        continue
                    memory, emitted = res
                    mid = vertex(0, emitted)
                    edges[reply].append(mid)
                    edges[mid].append(entry((target, memory)))
        return initial in regions(owners, colors, edges)[0], len(main)


    def capped(rows, n, kind="all"):
        """Direct cap game. For 'S' ask for s > n. 'check' uses B reports only."""
        k = len(rows[0][0][0][2])

        def advance(values, p, actions):
            nv = list(values)
            for j, word in enumerate(actions):
                for op in word:
                    if op == "i":
                        nv[j] = min(n+1, nv[j]+1)
                        if kind == "all" and nv[j] > n:
                            return None
                    elif op == "r":
                        nv[j] = 0
                    elif op == "c":
                        if (kind == "S" and nv[j] <= n) or (kind == "check" and nv[j] > n):
                            return None
                    else:
                        assert op == "."
            return tuple(nv), p

        return solve_rows(rows, (0,)*k, advance)[0]


    def monitor(rows):
        """Envelope condition implemented by latest appearance, no counts."""
        alphabet = tuple(sorted({(p, a) for row in rows for offer in row
                                 for _, p, a in offer}))

        @lru_cache(None)
        def advance(order, priority, actions):
            letter = (priority, actions)
            j = order.index(letter) + 1
            recurring = order[:j]
            ok = max(p for p, _ in recurring) % 2 == 0
            for column in zip(*(a for _, a in recurring)):
                if any("i" in w for w in column) and not any("r" in w for w in column):
                    ok = False
            return (letter,) + order[:j-1] + order[j:], 2*j - int(not ok)

        return alphabet, advance


    def qualitative(rows):
        return solve_rows(rows, *monitor(rows))


    def test_language_gaps():
        """Test the candidate cutoff over infinite families of trees, not just individual trees.

        A deterministic one-counter automaton follows direction 0 and ignores
        all other branches. Each state has two letters and a unique transition
        for each letter. To find a witness, the solver chooses the letters.
        A bounded initial search for witnesses would not be sound.
        """
        rng = Random(8257)
        examples = []
        # One terminal b after a^j costs j. The all-a branch fails parity.
        free = ((((0, 1, ("i",)),), ((1, 0, (".",)),)),
                (((1, 0, (".",)),), ((1, 0, (".",)),)))
        examples.append((free, [True]*4))
        # a^3 forces rejection. Finite costs are 0, 1 and 2.
        finite = tuple((((q+1, 1, ("i",)),), ((4, 0, (".",)),)) for q in range(3))
        finite += tuple((((q, q % 2, (".",)),), ((q, q % 2, (".",)),)) for q in (3, 4))
        examples.append((finite, [True, True, False, False]))
        for _ in range(60):
            k = rng.randint(1, 3)
            labels = [(rng.randrange(4), (rng.choice("ir."),)) for _ in range(3)]
            rows = tuple(tuple(((rng.randrange(k),) + rng.choice(labels),)
                               for _ in range(2)) for _ in range(k))
            examples.append((rows, None))
        for rows, expected in examples:
            initial, advance = monitor(rows)
            previous = True
            for n in range(4):
                # Q minus L_n. Prior to the first excess, priority one rejects
                # endless delay. After the excess test the original envelope objective.
                def qualitative_gap(mem, p, action):
                    old, order = mem
                    if old is None:
                        nxt, emit = advance(order, p, action)
                        return (None, nxt), emit
                    x = 0 if action[0] == "r" else old + (action[0] == "i")
                    return (None if x > n else x, order), 1

                gap, size = solve_rows(rows, (0, initial), qualitative_gap)
                # A positional winner on this finite graph has no reachable
                # reset-free increasing cycle. Its ordinary size is a bound.
                upper = max(n+1, size)

                # Independent test for L_upper minus L_n, using just one actual
                # count and a flag. This test does not use recurrence memory.
                def two_caps(mem, p, action):
                    old, over = mem
                    x = 0 if action[0] == "r" else old + (action[0] == "i")
                    if x > upper:
                        return None
                    return (x, over or x > n), p if over else 1

                actual, _ = solve_rows(rows, (0, False), two_caps)
                assert gap == actual and (previous or not gap)
                if expected is not None:
                    assert gap == expected[n]
                previous = gap
                stats["infinite_family_gap_tests"] += 1
                stats["nonempty_level_gaps"] += int(gap)


    def random_rows(rng, size, labels):
        def atom():
            return (rng.randrange(size),) + rng.choice(labels)
        return tuple(tuple(tuple(atom() for _ in range(rng.randint(1, 2)))
                           for _ in range(rng.randint(1, 2))) for _ in range(size))


    def compare_envelope(rows):
        # At most one increment of any coordinate per edge in this suite.
        # A positional winner in the LAR product cannot revisit an increment's
        # ordinary source between resets. The number of reachable ordinary
        # product positions is therefore a safe bound for a winning strategy.
        win, bound = qualitative(rows)
        levels = sorted({0, 1, 2, bound})
        tests = [capped(rows, n) for n in levels]
        assert tests == sorted(tests) and win == tests[levels.index(bound)]
        assert not any(tests) or win
        stats["regular_presentations"] += 1
        stats["qualitative_wins"] += int(win)
        stats["positive_minimum"] += int(win and not tests[0])


    def test_envelope():
        # Exhaust all two-position deterministic presentations over six labels.
        lab = [(p, (op,)) for p in (0, 1) for op in ("i", "r", ".")]
        atoms = [(q, p, a) for q in range(2) for p, a in lab]
        for first, second in product(atoms, repeat=2):
            compare_envelope((((first,),), ((second,),)))
        rng = Random(5399)
        for k in (1, 2):
            for _ in range(100):
                labels = [(rng.randrange(4), tuple(rng.choice("ir.") for _ in range(k)))
                          for _ in range(3)]
                compare_envelope(random_rows(rng, rng.randint(1, 4), labels))
        # At the common vertex Defender must remember which coordinate was raised.
        idle = (".", ".")
        x, y = ("i", "."), (".", "i")
        fork = ((((1, 0, x),), ((1, 0, y),)),
                (((2, 0, x), (2, 0, y)),), (((2, 0, idle),),))
        assert not capped(fork, 1) and capped(fork, 2)
        compare_envelope(fork)
        # A family of regular witnesses: i^j r^omega or i^j r repeated.
        # The odd sink checks that the domain can be proper.
        for j, loop in product(range(13), (False, True)):
            chain = [(((v+1, 0, ("i",)),),) for v in range(j)]
            chain.append((((0 if loop else j, 0, ("r",)),),))
            assert qualitative(chain)[0]
            assert capped(chain, j)
            if j:
                assert not capped(chain, j-1)
            chain[-1] = (((j, 1, (".",)),),)
            assert not qualitative(chain)[0] and not capped(chain, j+1)
            stats["exact_regular_witnesses"] += 1


    # -------- Explicit threshold-free accounting translation --------

    def account(rows, dual):
        """One checked coordinate. Construct unguarded all-values B rows.
        After each selected occurrence Runner chooses the accounting mode.
        """
        accept, reject = ("accept",), ("reject",)
        table = {accept: (((accept, 0, (".",)),),),
                 reject: (((reject, 1, (".",)),),)}

        def options(target, on, word, done):
            if not word:
                yield ((target, on), 0, (done or ".",))
                return
            op, rest = word[0], word[1:]
            if op == "c":
                if not dual and not on:
                    yield (reject, 0, (done or ".",))
                    return
                if dual and on:
                    yield (accept, 0, (done or ".",))
            if op == "i" and on:
                yield from options(target, False, rest, done)
                done += "i"
            if op == "r":
                on = True
                done += "r"
            yield from options(target, on, rest, done)

        for q, row in enumerate(rows):
            for on in (False, True):
                new = []
                for offer in (product(*row) if dual else row):
                    arm = []
                    for target, p, (word,) in offer:
                        mid = ("choice", target, on, word)
                        table[mid] = tuple((atom,) for atom in options(target, on, word, ""))
                        arm.append((mid, p + int(dual), (".",)))
                    new.append(tuple(arm))
                table[q, on] = tuple(new)
        keys = [(0, True)] + [key for key in table if key != (0, True)]
        index = {key: i for i, key in enumerate(keys)}
        return tuple(tuple(tuple((index[t], p, a) for t, p, a in arm)
                           for arm in table[key]) for key in keys)


    def test_duality():
        rng = Random(6330)
        words = ("i", "r", ".", "ic", "c", "irc", "ri", "iicr", "icic", "ci", "cr")
        cases = [((((0, p, (w,)),),),) for w in words for p in range(2)]
        for _ in range(86):
            labels = [(rng.randrange(4), (rng.choice(words),)) for _ in range(5)]
            cases.append(random_rows(rng, rng.randint(1, 3), labels))
        for rows in cases:
            for dual in (False, True):
                compiled = account(rows, dual)
                prev = False
                for n in range(4):
                    actual = capped(compiled, n)
                    want = not capped(rows, n, "S") if dual else capped(rows, n, "check")
                    assert actual == want and (actual or not prev), (rows, n, dual)
                    prev = actual
                    stats["S_sublevel_tests" if dual else "checked_B_tests"] += 1


    # -------- Trace languages with opposite polarities --------
    # A program is a tuple of instructions. ("+",r,p) increments register r.
    # ("?",r,p,q) goes to p on zero, and decrements and goes to q otherwise.
    # None means halt. Test traces have two registers.

    HALT = (("+", 0, 1), ("?", 0, 2, 1), None)
    FOREVER = (("+", 0, 1), ("?", 0, 2, 1), ("+", 1, 0))
    ZERO = (None,)
    END = ("!",)
    YES, NO, CLOCK = ("yes",), ("no",), ("time",)


    def step(program, config):
        q, counts = config
        ins = program[q]
        if ins is None:
            return None
        r = ins[1]
        v = list(counts)
        if ins[0] == "+":
            v[r] += 1
            return ins[2], tuple(v)
        if not v[r]:
            return ins[2], tuple(v)
        v[r] -= 1
        return ins[3], tuple(v)


    def records(program, length):
        answer = [(0, (0, 0))]
        for _ in range(length):
            nxt = step(program, answer[-1])
            if nxt is None:
                break
            answer.append(nxt)
        return answer


    def encode(program, trace):
        tokens = []
        for i, (q, counts) in enumerate(trace):
            op = program[q]
            if i == len(trace)-1:
                tag = "last"
            elif op is None:
                tag = "illegal"
            elif op[0] == "+":
                tag = "+"
            else:
                tag = "-" if counts[op[1]] else "z"
            tokens.append(("d", q, tag))
            for r, c in enumerate(counts):
                tokens.append(("sep", r))
                tokens.extend([("unit", r)]*c)
        return tuple(tokens + [END])


    def syntax(program, tokens):
        """Scanner uses emptiness only. Return final location or None.
        If the first terminator is absent, the caller uses a no-terminator lasso.
        """
        it = iter(tokens)
        letter = next(it, None)
        expected, first = 0, True
        while letter is not None and letter[0] == "d":
            _, q, tag = letter
            if q != expected:
                return None
            nonempty = []
            letter = next(it, None)
            for r in range(2):
                if letter != ("sep", r):
                    return None
                letter = next(it, None)
                nonempty.append(letter == ("unit", r))
                while letter == ("unit", r):
                    letter = next(it, None)
            if first and any(nonempty):
                return None
            first = False
            if tag == "last":
                return q if letter == END else None
            op = program[q]
            if not op:
                return None
            if op[0] == "+":
                if tag != "+":
                    return None
                expected = op[2]
            elif nonempty[op[1]]:
                if tag != "-":
                    return None
                expected = op[3]
            else:
                if tag != "z":
                    return None
                expected = op[2]
        return None


    def literal_padding(b, s, weak, n):
        """Explore the two outgoing choices, stop/report and tick both.
        On overflow the play loses, so an infinite sequence of ticks cannot win.
        This routine never tests the two counters against each other.
        """
        while b <= n:
            if s + int(weak) > n:
                return True
            b += 1
            s += 1
        return False


    def test_padding():
        for x, y, weak in product(range(13), range(13), (False, True)):
            for n in range(14):
                assert literal_padding(x, y, weak, n) == (x <= n and x < y+int(weak))
                stats["padding_tests"] += 1
                # Variant with an inclusive lower threshold.
                extra = int(not weak)
                feasible = any(x+k+extra <= n <= y+k for k in range(n+2))
                assert feasible == (x+extra <= n and x+extra <= y)
                stats["inclusive_padding_tests"] += 1


    def trace_transition(program, state, letter):
        """Generate a disjunction of conjunctions of (state, B inc, S inc).
        This finite rule has no cap or counter arguments. The padding state and
        sinks are evaluated separately. Syntax is intersected outside this rule.
        """
        if state == CLOCK:
            if letter == END:
                return (((YES, 0, 0),),)
            inc = int(letter[0] == "d" and letter[2] != "last")
            return (((CLOCK, inc, 0),),)
        if state[0] == "scan":
            weak = state[1]
            if letter == END:
                return ((((YES if weak else NO), 0, 0),),)
            arms = [(state, 0, 0)]
            if letter[0] == "d" and letter[2] != "last":
                _, q, tag = letter
                touched = program[q][1]
                for reg, reverse in product(range(2), (False, True)):
                    delta = {"+": 1, "-": -1, "z": 0}[tag] if reg == touched else 0
                    arms.append((("pick", weak, reg, reverse, delta, 0), 0, 0))
            return (tuple(arms),) if weak else tuple((arm,) for arm in arms)
        _, weak, reg, reverse, delta, block = state
        if letter[0] in ("d", "!"):
            if block:
                return (((("pad", weak), 0, 0),),)
            return (((("pick", weak, reg, reverse, delta, 1), 0, 0),),)
        inc = int(letter == ("unit", reg) or
                  (letter == ("sep", reg) and delta == (1 if block == 0 else -1)))
        put_b = (block == int(reverse))
        return (((state, inc if put_b else 0, 0 if put_b else inc),),)


    def mixed_at(program, tokens, n, exact, events):
        """Evaluate the alternating transition rules on the displayed prefix.
        After the terminator every remaining input letter is ignored. An absent
        terminator denotes an infinite suffix with no terminator.
        """
        final = syntax(program, tokens)
        if final is None:
            return not exact
        if exact and final not in events:
            return False

        # Compute the reachable layered game, then evaluate it backwards.
        # A pad node's outcome is independent of where the suffix begins.
        t0, c0 = (CLOCK, 0, 0), (("scan", exact), 0, 0)
        frontier = {t0, c0}
        layers = []
        for letter in tokens:
            layer, next_layer = {}, set()
            for key in frontier:
                state, b, s = key
                if b > n or state == NO or state == YES or state[0] == "pad":
                    continue
                row = trace_transition(program, state, letter)
                layer[key] = tuple(tuple((dest, b+db, min(n+1, s+ds))
                                         for dest, db, ds in offer) for offer in row)
                for offer in layer[key]:
                    next_layer.update(offer)
            layers.append(layer)
            frontier = next_layer

        def answer(key, table):
            state, b, s = key
            if b > n or state == NO:
                return False
            if state == YES:
                return True
            if state[0] == "pad":
                return literal_padding(b, s, state[1], n)
            return table[key]

        values = {}
        for layer in reversed(layers):
            values = {key: any(all(answer(child, values) for child in offer)
                               for offer in row)
                      for key, row in layer.items()}
        time, compare = values[t0], values[c0]
        return time and compare if exact else time or compare


    def oracle(program, trace, events):
        """Numerical oracle on configurations, disjoint from the token scanner."""
        costs = [len(trace)-1]
        valid = True
        for source, target in zip(trace, trace[1:]):
            expected = step(program, source)
            if expected is None or expected[0] != target[0]:
                return None, 0
            for raw, want, got in zip(source[1], expected[1], target[1]):
                if want != got:
                    valid = False
                    # For a decrement the adjustment adds 1 to both sides of the
                    # comparison of the desired new value with the actual one.
                    costs.append(min(want, got) + int(want < raw))
        return (len(trace)-1 if valid and trace[-1][0] in events else None), min(costs)


    def possible_traces(program, max_edges):
        def extend(seq, left):
            yield seq
            nxt = step(program, seq[-1])
            if left and nxt is not None:
                for vals in product(range(3), repeat=2):
                    yield from extend(seq + [(nxt[0], vals)], left-1)
        yield from extend([(0, (0, 0))], max_edges)


    def test_traces():
        events = frozenset((0, 2))
        for program in (ZERO, HALT, FOREVER):
            for trace in possible_traces(program, 3):
                tokens = encode(program, trace)
                assert syntax(program, tokens) == trace[-1][0]
                goal, cheapest = oracle(program, trace, events)
                if program == HALT:
                    assert cheapest <= 3
                for n in range(5):
                    actual = mixed_at(program, tokens, n, True, events)
                    regular = mixed_at(program, tokens, n, False, events)
                    assert actual == (goal is not None and goal <= n)
                    assert regular == (cheapest <= n)
                    stats["trace_level_tests"] += 2
                stats["well_formed_traces"] += 1
                stats["incorrect_updates"] += int(trace != records(program, len(trace)-1))
        for length in range(19):
            trace = records(FOREVER, length)
            tokens = encode(FOREVER, trace)
            for n in sorted({0, max(0, length-1), length, length+1}):
                assert mixed_at(FOREVER, tokens, n, False, events) == (n >= length)
                assert mixed_at(FOREVER, tokens, n, True, events) == (
                    n >= length and trace[-1][0] in events)
                stats["long_prefix_tests"] += 2
        # A false positive length at the first step keeps a halting program
        # syntactically in its loop as long as desired. The first error costs one.
        for m in (2, 5, 11, 25):
            fake = [(0, (0, 0))] + [(1, (8, 0))]*m
            word = encode(HALT, fake)
            assert syntax(HALT, word) == 1
            assert not mixed_at(HALT, word, 0, False, events)
            assert mixed_at(HALT, word, 1, False, events)
            assert not mixed_at(HALT, word, m+1, True, frozenset((1,)))
            stats["padded_false_traces"] += 1
        good = encode(HALT, records(HALT, 3))
        assert mixed_at(HALT, good, 3, True, events)
        assert not mixed_at(HALT, good, 2, False, events)
        assert mixed_at(HALT, good, 3, False, events)
        for bad in [(), (END,), good[:-1], good[1:], good[:1]+good[2:],
                    (("d", 0, "-"),)+good[1:],
                    (("d", 2, "last"), ("sep", 0), ("sep", 1), END),
                    encode(HALT, [(0, (2, 0))]), encode(HALT, [(0, (0, 0)), (2, (1, 0))])]:
            for n in (0, 1, 6):
                assert syntax(HALT, bad) is None
                assert not mixed_at(HALT, bad, n, True, events)
                assert mixed_at(HALT, bad, n, False, events)
                stats["malformed_level_tests"] += 2


    # -------- Two pairs. Enumerate both guessed lengths via actual reports. --------

    def finish(b, s, n):
        return b <= n and s+1 > n


    def transduce(mode, prime, units):
        """Run a finite unary transducer, emitting into a fresh pair."""
        state = 0
        out = 0
        for _ in range(units):
            if mode == "mul":
                out += prime
            elif mode == "div":
                state = (state+1) % prime
                out += int(state == 0)
            elif mode == "copy":
                state = (state+1) % prime
                out += 1
            elif mode == "one":
                state = min(2, state+1)
            else:
                raise AssertionError(mode)
        if ((mode == "div" and state) or (mode == "copy" and not state)
                or (mode == "one" and state != 1)):
            return None
        return out


    @lru_cache(None)
    def transfer(n, x, mode, prime):
        # Longer guesses already overflow one B report. Try one excess as well.
        outputs = set()
        a_b, a_s, c_b, c_s = x, x, 0, 0
        for _ in range(n+2):
            if finish(a_b, a_s, n):
                for u in range(n+2):
                    if finish(c_b+u, c_s+u, n):
                        out = transduce(mode, prime, u)
                        if out is not None and out <= n:   # all B values count
                            outputs.add(out)
            a_b += 1
            a_s += 1
            c_b += 1
            c_s += 1
        return frozenset(outputs)


    def test_transfers():
        for n in range(33):
            for x in range(n+3):
                for p in (2, 3, 5):
                    for mode, want in (("mul", x*p), ("div", None if x % p else x//p),
                                       ("copy", x if x % p else None),
                                       ("one", 0 if x == 1 else None)):
                        got = transfer(n, x, mode, p)
                        feasible = x <= n and want is not None and want <= n
                        assert got == ({want} if feasible else set())
                        stats["unary_transfers"] += 1
        # A register program that accepts exactly even exponents j on input 2^j.
        # Guess the divide and the no-divide branches without a register test.
        for n, length in product(range(33), range(1, 36)):
            reach = [(length, 0)] if length % 3 else []
            accepted = False
            while reach:
                x, bit = reach.pop()
                for y in transfer(n, x, "div", 2):
                    reach.append((y, bit ^ 1))
                for y in transfer(n, x, "copy", 2):
                    if not bit and transfer(n, y, "one", 2):
                        accepted = True
            assert accepted == (length <= n and length in (1, 4, 16))
            stats["prime_encoding_tests"] += 1
        transfer.cache_clear()


    # -------- Finite-rank test for the even-mark case --------

    def pay(values, op):
        a, b = values
        return {"I1": (a+1, 0), "R1": (0, 0), "I2": (a, b+1),
                "R2": (a, 0), ".": (a, b)}[op]


    def rank_product(rows, n, exits=None):
        """Outer reset marked 2 is distinguished. Other marks can recur.
        With exits supplied the distinguished destinations must belong to that
        previously certified Defender region. Failure is a terminal victory for Runner.
        """
        positions = list(product(range(len(rows)), range(3), range(n+1), range(n+1)))
        index = {pos: i for i, pos in enumerate(positions)}
        edges = [[] for _ in positions]
        owner = [0]*len(positions)
        colors = [0]*len(positions)

        def add(whose, priority, to):
            vertex = len(edges)
            owner.append(whose)
            colors.append(priority)
            edges.append(to)
            return vertex

        eve = add(0, 0, [])
        adam = add(1, 1, [])
        edges[eve] = [eve]
        edges[adam] = [adam]
        for pos in positions:
            q, memory, a, b = pos
            for action, replies in rows[q]:
                ticks = {"I1": (), "R1": (), "I2": ("I1",), "R2": ("I1",),
                         ".": ("I1", "I2")}[action]
                for subset in range(1 << len(ticks)):
                    v = (a, b)
                    legal = True
                    for j, tick in enumerate(ticks):
                        if (subset >> j) & 1:
                            v = pay(v, tick)
                            legal &= max(v) <= n
                    v = pay(v, action)
                    if not legal or max(v) > n:
                        edges[index[pos]].append(adam)
                        continue
                    choice = add(1, 0, [])
                    edges[index[pos]].append(choice)
                    for target, priority in replies:
                        mark = max(priority, memory)
                        dest = (target, 0 if action == "R1" else mark, *v)
                        follow = index[dest]
                        if exits is not None and action == "R1" and mark == 2:
                            follow = adam if dest in exits else eve
                        edges[choice].append(add(0, priority, [follow]))
        winning = regions(owner, colors, edges)[1]
        return {p for p, idx in index.items() if idx in winning}


    def test_reset_intervals():
        """A distinguished mark can come from any step since the last reset.

        For each forced prefix, the last reset leads to an odd idle loop.
        With no certified exits Defender wins iff the prefix has no mark 2.
        Compare the actual game with a direct scan of disjoint intervals.
        """
        start = (0, 0, 0, 0)
        # With a peak on an inner reset and priority 1 on the outer reset,
        # using only the latter priority gives a spurious budget-zero win.
        rows = ((("R2", ((1, 2),)),), ((".", ((2, 0),)),),
                (("R1", ((3, 1),)),), ((".", ((3, 1),)),))
        zero = rank_product(rows, 1, set())
        assert start not in zero and (3, 0, 0, 0) in zero
        assert start in rank_product(rows, 1, zero)
        assert start in rank_product(rows, 1)
        stats["interior_peak_witness"] += 1

        # Two intervals, including a reset with a peak on the closing edge.
        # At cap zero any optional tick loses immediately. The compulsory
        # operations are idle or reset, so the only legal path is forced.
        for priorities in product(range(3), repeat=4):
            ops = (".", "R1", "R2", "R1")
            path = tuple(((op, ((i+1, p),)),)
                         for i, (op, p) in enumerate(zip(ops, priorities)))
            rows = path + (((".", ((4, 1),)),),)
            expected = sum(max(pair) == 2 for pair in (priorities[:2], priorities[2:]))
            previous = set()
            for budget in range(3):
                previous = rank_product(rows, 0, previous)
                assert (start in previous) == (budget >= expected), (priorities, budget)
                stats["reset_interval_budget_tests"] += 1


    def test_ranks():
        rng = Random(113)
        actions = ("I1", "I2", "R1", "R2", ".")
        # Explicit chain of two distinguished resets followed by an odd loop.
        samples = [((("R1", ((1, 2),)),), (("R1", ((2, 2),)),),
                    ((".", ((2, 1),)),))]
        for _ in range(18):
            k = rng.randint(2, 4)
            samples.append(tuple(tuple((rng.choice(actions),
                                        tuple((rng.randrange(k), rng.randrange(3))
                                              for _ in range(rng.randint(1, 2))))
                                       for _ in range(rng.randint(1, 2))) for _ in range(k)))
        for rows, n in product(samples, (1, 2)):
            direct = rank_product(rows, n)
            prev, ranks = set(), {}
            for budget in range(len(direct)+2):
                new = rank_product(rows, n, prev)
                assert prev <= new <= direct
                for pos in new-prev:
                    ranks[pos] = budget
                if new == prev:
                    break
                prev = new
            assert prev == direct
            for (q, memory, a, b), height in ranks.items():
                if a < n:
                    assert ranks[q, memory, a+1, 0] <= height
                    stats["rank_shift_tests"] += 1
            if rows == samples[0]:
                assert ranks[0, 0, 0, 0] == 2
            stats["finite_rank_games"] += 1


    # -------- Enumerate all 2-by-2 matrices of subsets of {0,I,R} --------
    # The three one-step profiles have priority equal to their label. For
    # products of positive length this identifies the joined priority as well.

    def mult(f, g):
        return frozenset((p, q, max(a, b)) for p, r, a in f
                         for t, q, b in g if t == r)


    def sharp(f):
        d = frozenset(edge for edge in f if edge[0] == edge[1] and edge[2] != 1)
        return mult(mult(f, d), f)


    def limited_profiles(f, count, n):
        paths = {(p, p, 0, 0) for p in (0, 1)}
        for _ in range(count):
            new = set()
            for source, state, label, value in paths:
                for s, target, op in f:
                    if s == state:
                        after = (value, value+1, 0)[op]
                        if after <= n:
                            new.add((source, target, max(label, op), after))
            paths = new
        return {(p, q, l) for p, q, l, _ in paths}


    def test_matrices():
        atoms = tuple(product(range(2), range(2), range(3)))
        for mask in range(1 << len(atoms)):
            f = frozenset(a for j, a in enumerate(atoms) if mask & (1 << j))
            stats["matrices"] += 1
            if mult(f, f) != f:
                continue
            h = sharp(f)
            assert h <= f and mult(f, h) == mult(h, f) == mult(h, h) == h
            stats["idempotents"] += 1
            stats["strict_sharpenings"] += int(h != f)
            for n in range(3):
                r = 2*(n+1)+2
                assert limited_profiles(f, r, n) <= h
                assert h <= limited_profiles(f, r, 3)
                stats["repeated_block_pairs"] += 1
            assert h <= limited_profiles(f, 3, 3)

        # A second finite test has nontrivial J-classes. Close a set of generators
        # under the product and sharpening. Here label 0 is also the neutral entry.
        ident = frozenset(((0, 0, 0), (1, 1, 0)))
        gens = (frozenset(((0, 1, 0), (1, 0, 0))),
                frozenset(((0, 0, 1), (1, 1, 0))),
                frozenset(((0, 0, 2), (1, 1, 0))),
                frozenset(((0, 1, 0), (1, 1, 0))))
        M = {ident, *gens}
        while True:
            larger = M | {mult(x, y) for x in M for y in M}
            larger |= {sharp(x) for x in M if mult(x, x) == x}
            if larger == M:
                break
            M = larger
        table = {(x, y): mult(x, y) for x in M for y in M}
        ideal = {x: frozenset(table[table[a, x], b] for a in M for b in M)
                 for x in M}
        stable = {}
        for e in M:
            if table[e, e] == e:
                h = sharp(e)
                if e != h:
                    assert ideal[h] < ideal[e]
                assert stable.setdefault(ideal[e], h == e) == (h == e)
        stats["submonoid_size"] = len(M)
        stats["ideal_classes"] = len(set(ideal.values()))

        def prod_seq(seq):
            p = ident
            for member in seq:
                p = table[p, member]
            return p

        # Chains in a common J-class, extended only when the product stays in it.
        rng = Random(321)
        for first in sorted(M, key=lambda f: sorted(f)):
            seq, val = [first], first
            for _ in range(15):
                options = sorted((x for x in M if ideal[x] == ideal[first]
                                  and ideal[table[val, x]] == ideal[first]),
                                 key=lambda f: sorted(f))
                if not options:
                    break
                seq.append(rng.choice(options))
                val = table[val, seq[-1]]
            history = {}
            for j in range(1, len(seq)):
                color = (prod_seq(seq[:j]), prod_seq(seq[j:]))
                if color in history:
                    i, expected = history[color]
                    piece = prod_seq(seq[i:j])
                    assert table[piece, piece] == piece
                    assert expected is None or piece == expected
                    history[color] = (j, piece)
                    stats["repeated_cut_checks"] += 1
                else:
                    history[color] = (j, None)
        assert stats["repeated_cut_checks"] and stats["strict_sharpenings"]

    def test_threshold_pairs():
        """One B budget and one S demand, after the accounting translation.

        In each arena b spends, s earns, ? reports S and - is idle. Every
        spend is charged. The full product uses no exit payments.
        """
        inf = float("inf")
        rng = Random(2477)

        def check(owner, color, moves, example=False):
            h = len(moves)
            ids = range(h)

            def expanded(b, d):
                triples = list(product(ids, range(b+1), range(d+1)))
                keys = {v: i for i, v in enumerate(triples)}
                sink = len(keys)
                adj = []
                for q, budget, need in triples:
                    row = []
                    for a, j in moves[q]:
                        if (a == "b" and not budget) or (a == "?" and need):
                            row.append(sink)
                        else:
                            row.append(keys[j, budget - (a == "b"),
                                            max(0, need - (a == "s"))])
                    adj.append(row)
                win = regions([owner[x[0]] for x in triples]+[0],
                              [color[x[0]] for x in triples]+[1], adj+[[sink]])[0]
                return {q for q in ids if keys[q, b, d] in win}

            def cut_game(exit_test):
                def target(a, q):
                    res = exit_test(a, q)
                    return q if res is None else (h if res else h+1)
                adj = [[target(a, q) for a, q in row] for row in moves]
                return regions(owner+[0, 0], color+[0, 1],
                               adj+[[h], [h+1]])[0] & set(ids)

            def step(old):
                U = cut_game(lambda a, q: (old[q] > -inf) if a == "b" else None)
                payments = {x for x in old if abs(x) != inf} | {0}
                cur = [-inf if q not in U else inf for q in ids]
                prior = U
                # At demand zero all reports succeed. After the largest
                # payment there are at most h further strict decreases.
                for y in range(1, max(payments)+h+2):
                    def evaluate(a, q):
                        if a == "s":
                            return q in prior
                        if a == "?":
                            return False
                        if a == "b":
                            return old[q] >= y
                        return None
                    new = cut_game(evaluate)
                    assert new <= prior
                    for q in prior-new:
                        cur[q] = y-1
                        assert any(0 <= cur[q]-x < h for x in payments)
                        stats["finite_payments"] += 1
                    if new == prior and y > max(payments):
                        break
                    prior = new
                else:
                    raise AssertionError("No constant tail above the payments")
                return cur

            def certificate(seq, start, period):
                # All coordinates of these examples are finite in the
                # candidate range. Coordinate h is the copied report payment.
                xs = [v+[0] for v in seq]
                delta = [y-x for x, y in zip(xs[start], xs[start+period])]
                for i in range(start, start+period):
                    forms = sorted((v+t, a) for v, a in zip(xs[i], delta)
                                   for t in range(h))
                    for (u, a), (v, c) in zip(forms, forms[1:]):
                        if a > c or (u == v and a != c):
                            return False
                    if not set(zip(xs[i+1], delta)) <= set(forms):
                        return False
                return True

            seq = []
            for b in range(18 if example else 4):
                v = step(seq[-1] if seq else [-inf]*h)
                seq.append(v)
                for d in range(7):
                    assert expanded(b, d) == {q for q in ids if v[q] >= d}
                    stats["budget_demand_games"] += 1
            if example:
                assert all(row[0] == b//2 for b, row in enumerate(seq))
                # The constant report forms still intersect the growing
                # forms at budget 4, although the differences repeat.
                assert not certificate(seq, 4, 2)
                assert certificate(seq, 10, 2) and not certificate(seq, 10, 1)
                for i in range(4, len(seq)-2):
                    assert [x+a for x, a in zip(seq[i], [1, 1, 1, 0])] == seq[i+2]
            stats["budget_arenas"] += 1
            return seq

        check([0]*4, [1, 1, 1, 0],
              [[("?", 3), ("b", 1)], [("b", 2)], [("s", 0)], [("?", 3)]], True)
        # Every finite demand is possible, although earning forever loses.
        assert check([0, 0], [1, 0], [[("s", 0), ("?", 1)], [("-", 1)]])[0][0] == inf
        # S can pass immediately, but a compulsory future spend still matters.
        assert check([0]*3, [0]*3, [[("?", 1)], [("b", 2)], [("-", 2)]])[0][0] == -inf
        # An h-vertex chain can collect exactly h-1 units before the test.
        for h in range(1, 7):
            chain = [[("s", j+1)] for j in range(h-1)]+[[("?", h-1)]]
            assert check([0]*h, [0]*h, chain)[0][0] == h-1
        for _ in range(75):
            h = rng.randrange(2, 6)
            check([rng.randrange(2) for _ in range(h)],
                  [rng.randrange(4) for _ in range(h)],
                  [[(rng.choice("bs?-"), rng.randrange(h)) for _ in range(2)]
                   for _ in range(h)])

    def test_joint_resets():
        """Compare full saturation with a parity game on possible reset exits.

        Letters b and s increment, ! and ? report B and S, r clears both.
        The colour of a move is that of its source. Budget excess is legal
        until reported. A reset can discard it without a report.
        """
        rng = Random(637)
        def compare(owner, colors, moves, b, d):
            h = len(moves)
            ids = range(h)
            marks = sorted(set(colors))
            exits = sorted({(v, i) for row in moves for a, v in row if a == "r"
                            for i in marks})
            def solve(cut):
                # The running maximum is needed only in a single segment.
                states = list(product(ids, range(b+2), range(d+1),
                                      [0] if not cut else sorted(set(marks+[0]))))
                idx = {s: i for i, s in enumerate(states)}
                win, lose = len(idx), len(idx)+1
                adj = []
                for q, u, w, p in states:
                    row = []
                    for a, v in moves[q]:
                        c = max(p, colors[q]) if cut else 0
                        if a == "r":
                            if cut:
                                row.append((v, c))
                            else:
                                row.append(idx[v, 0, 0, 0])
                        elif (a == "!" and u > b) or (a == "?" and w < d):
                            row.append(lose)
                        else:
                            row.append(idx[v, min(b+1, u+(a == "b")),
                                           min(d, w+(a == "s")), c])
                    adj.append(row)
                o = [owner[s[0]] for s in states]+[0, 0]
                p = [colors[s[0]] for s in states]+[0, 1]
                def query(allowed):
                    graph = [[(win if v in allowed else lose) if isinstance(v, tuple)
                              else v for v in row] for row in adj]
                    good = regions(o, p, graph+[[win], [lose]])[0]
                    return {q for q in ids if idx[q, 0, 0, 0] in good}
                return query

            direct = solve(False)(set())
            segment = solve(True)
            # The announcer chooses an allowed set. The opponent can then
            # take any reset exit in it. An empty offer wins immediately.
            out = [[] for _ in ids]
            o, p = [0]*h, [0]*h
            def add(player, col, dest):
                o.append(player)
                p.append(col)
                out.append(dest)
                return len(out)-1
            yes = add(0, 0, [h])
            no = add(0, 1, [h+1])
            mark = {(q, c): add(0, c, [q]) for q, c in exits}
            for size in range(len(exits)+1):
                for offer in combinations(exits, size):
                    good = segment(set(offer))
                    stats["reset_exit_tests"] += 1
                    if good:
                        j = add(1, 0, [mark[e] for e in offer] or [yes])
                        for q in good:
                            out[q].append(j)
            for q in ids:
                if not out[q]:
                    out[q].append(no)
            indirect = regions(o, p, out)[0] & set(ids)
            assert direct == indirect
            stats["reset_pairs"] += 1
            stats["reset_wins"] += len(direct)
            stats["reset_losses"] += h-len(direct)
            return direct

        # The maximum within a segment can defeat the repeated boundary.
        assert compare([0, 0], [0, 1], [[("-", 1)], [("r", 0)]], 0, 0) == set()
        assert compare([0, 0], [1, 2], [[("-", 1)], [("r", 0)]], 0, 0) == {0, 1}
        # An unreported excess may be cleared. The S demand starts anew.
        assert 0 in compare([0, 0, 0], [0]*3,
                            [[("b", 1)], [("r", 2)], [("!", 0)]], 0, 1)
        assert 0 not in compare([0]*4, [0]*4,
                                [[("s", 1)], [("?", 2)], [("r", 3)], [("?", 0)]], 0, 1)
        for _ in range(36):
            h = rng.randrange(2, 5)
            o = [rng.randrange(2) for _ in range(h)]
            c = [rng.randrange(3) for _ in range(h)]
            edges = [[(rng.choice("bs?!-"), rng.randrange(h)) for _ in range(2)]
                     for _ in range(h)]
            for j in range(rng.randrange(1, 3)):
                edges[j][0] = ("r", rng.randrange(h))
            for b, d in product(range(3), repeat=2):
                compare(o, c, edges, b, d)

    test_joint_resets()
    test_threshold_pairs()
    test_parity_solver()
    test_envelope()
    test_language_gaps()
    test_duality()
    test_padding()
    test_traces()
    test_transfers()
    test_ranks()
    test_matrices()
    test_reset_intervals()
    return {"status": "PASS", "counts": dict(stats)}


def ordered_histories():
    """Small independent oracles for the quantitative bounds in Sections 9 and 10."""
    stats = Counter()
    # Check every lexicographic replacement, including cases where the
    # unrepaired vector would overflow the very next compulsory increment.
    for k in range(1, 4):
        for cap in range(3):
            vectors = list(product(range(cap + 1), repeat=k))
            for i, larger in enumerate(vectors):
                for v in vectors[:i+1]:
                    fixed = list(v)
                    if v != larger:
                        j = next(j for j in range(k) if v[j] != larger[j])
                        fixed[j] += 1
                        fixed[j+1:] = [0] * (k - j - 1)
                    assert all(x <= y for x, y in zip(fixed, larger))
                    stats["suffix_repairs"] += 1
                    if any(x == cap > y for x, y in zip(v, larger)):
                        stats["unrepaired_overflows"] += 1
    assert stats["unrepaired_overflows"]

    def image(states, letter):
        return frozenset().union(*(letter[q] for q in states))

    def advance(tree, letter, accepting):
        # Addresses are relative to the root. Losing an older sibling
        # changes the address even if the node itself survives.
        def step(node, excluded, old, new):
            label, children = node
            kept = image(label, letter) - excluded
            if not kept:
                return None, set(), set()
            same = {new} if old == new else set()
            stable, green = same.copy(), set()
            younger, used = [], set()
            for i, child in enumerate(children):
                nxt, stays, hits = step(child, excluded | used, old + (i,),
                                         new + (len(younger),))
                if nxt is not None:
                    younger.append(nxt)
                    used.update(nxt[0])
                    stable.update(stays)
                    green.update(hits)
            fresh = (kept & accepting) - used
            if fresh:
                younger.append((fresh, ()))
                used.update(fresh)
            if used == kept:
                return (kept, ()), same, same
            return (kept, tuple(younger)), stable, green
        return step(tree, set(), (), ()) if tree else (None, set(), set())

    def verify_intervals(node, chains):
        # Reconstruct labels from shape and private counts alone.
        pos = [0] * len(chains)

        def visit(t):
            label, children = t
            recovered = set()
            for child in children:
                recovered.update(visit(child))
            private = label - recovered
            assert private
            for i, chain in enumerate(chains):
                n = len(private.intersection(chain))
                recovered.update(chain[pos[i]:pos[i]+n])
                pos[i] += n
            assert label == recovered
            return recovered

        if node:
            visit(node)

    def tree_decision(initial, chains, accepting, prefix, cycle):
        tree = (initial, ())
        for letter in prefix:
            tree = advance(tree, letter, accepting)[0]
            verify_intervals(tree, chains)
        seen, events = {}, []
        while tree not in seen:
            seen[tree] = len(events)
            for letter in cycle:
                tree, stays, hits = advance(tree, letter, accepting)
                verify_intervals(tree, chains)
                events.append((stays, hits))
                stats["ordered_updates"] += 1
        tail = events[seen[tree]:]
        return bool(set.intersection(*(a for a, _ in tail)) &
                    set.union(*(b for _, b in tail)))

    def cycle_decision(initial, accepting, prefix, cycle):
        # Direct reachability on (state, position in period). No tree update.
        for letter in prefix:
            initial = image(initial, letter)

        def edges(v):
            q, i = v
            return {(t, (i+1) % len(cycle)) for t in cycle[i][q]}

        def reach(frontier):
            seen = set()
            while frontier:
                x = frontier.pop()
                if x not in seen:
                    seen.add(x)
                    frontier.update(edges(x) - seen)
            return seen

        return any(q in accepting and (q, i) in reach(edges((q, i)))
                   for q, i in reach({(q, 0) for q in initial}))

    def check(chains, accepting, prefix, cycle):
        initial = frozenset({0})
        answer = cycle_decision(initial, accepting, prefix, cycle)
        assert tree_decision(initial, chains, accepting, prefix, cycle) == answer
        stats["accepted_periodic" if answer else "rejected_periodic"] += 1

    # All one-letter transitions on one two-state chain and a singleton,
    # followed by seeded words with unrelated prefixes and longer periods.
    rng = Random(23791)
    for chains in [((0, 1), (2,)), ((0, 1, 2), (3, 4), (5, 6))]:
        initials = [frozenset().union(*parts) for parts in product(
            *([chain[:i] for i in range(len(chain)+1)] for chain in chains))]
        size = sum(map(len, chains))
        if size == 3:
            for letter in product(initials, repeat=size):
                for part in chains:
                    check(chains, frozenset(part), (), (letter,))
        for _ in range(400):
            word = [tuple(rng.choice(initials) for _ in range(size))
                    for _ in range(rng.randint(2, 8))]
            cut = rng.randrange(len(word))
            check(chains, frozenset(rng.choice(chains)), word[:cut], word[cut:])
    assert stats["accepted_periodic"] and stats["rejected_periodic"]

    # Test the small event permutation with a public maximum between visits
    # to each position. Events 0 and 1 denote increment and reset, 2 is a dummy.
    def permutation_period(period):
        order, peaks = [0, 1, 2], [0, 0, 0]
        seen, outputs = {}, []
        while (tuple(order), tuple(peaks)) not in seen:
            seen[tuple(order), tuple(peaks)] = len(outputs)
            for mask, priority in period:
                for event in [2] + [i for i in (0, 1) if mask & (1 << i)]:
                    if event == 2:
                        peaks = [max(x, priority) for x in peaks]
                    j = order.index(event)
                    prefix = order[:j+1]
                    valid = (0 not in prefix or 1 in prefix) and peaks[j] % 2 == 0
                    outputs.append((j, peaks[j], valid))
                    order.insert(0, order.pop(j))
                    peaks[j] = 0
        return max(outputs[seen[tuple(order), tuple(peaks)]:])[2]

    for period in product(product(range(4), range(4)), repeat=3):
        events = {bit for mask, _ in period for bit in (1, 2) if mask & bit}
        direct = (1 not in events or 2 in events) and max(p for _, p in period) % 2 == 0
        assert permutation_period(period) == direct
        stats["public_event_periods"] += 1

    def conditional(prefix, period):
        # Event 0 is the dummy, 1..3 mark right priorities, then two
        # increment/reset pairs. A bad public parity waives only right parity.
        order = list(range(8))
        peaks = [0]*8

        def block(letters):
            outputs = []
            for pub, right, a, b in letters:
                events = [0, right+1]
                if a:
                    events.append(3+a)
                if b:
                    events.append(5+b)
                for event in events:
                    if not event:
                        peaks[:] = [max(pub, x) for x in peaks]
                    j = order.index(event)
                    U = set(order[:j+1])
                    good = (4 not in U or 5 in U) and (6 not in U or 7 in U)
                    priorities = [x-1 for x in U if 1 <= x <= 3]
                    even = bool(priorities) and max(priorities) % 2 == 0
                    good = good and (peaks[j] % 2 == 1 or even)
                    # Odd output is larger within a pair. At the decisive
                    # pair every recurring hit has the same truth value.
                    outputs.append(2*(4*j+peaks[j])+int(not good))
                    order.insert(0, order.pop(j))
                    peaks[j] = 0
            return max(outputs)

        if prefix:
            block(prefix)
        seen, maxima = {}, []
        while (tuple(order), tuple(peaks)) not in seen:
            seen[tuple(order), tuple(peaks)] = len(maxima)
            maxima.append(block(period))
        start = seen[tuple(order), tuple(peaks)]
        p, r, first, second = zip(*period)
        direct = (max(p) % 2 == 1 or max(r) % 2 == 0)
        direct = direct and all(1 not in a or 2 in a for a in (first, second))
        assert (max(maxima[start:]) % 2 == 0) == direct
        stats["conditional_accept" if direct else "conditional_reject"] += 1

    alphabet = list(product(range(4), range(3), range(3), range(3)))
    for pair in product(alphabet, repeat=2):
        conditional((), pair)
    gen = Random(613)
    for _ in range(1500):
        conditional(gen.choices(alphabet, k=gen.randrange(1, 6)),
                    gen.choices(alphabet, k=gen.randrange(3, 10)))
    assert stats["conditional_accept"] and stats["conditional_reject"]
    return {"status": "PASS", "counts": dict(stats)}


def stage_intervals():
    """Check the unstable-list interval argument against a graph cycle test."""
    counts = Counter()
    # A round has no arrival, an arrival, or an arrival and emission.
    # The source vertices below are the round-start configurations.
    for vertices in product(range(3), repeat=6):
        for events in product(range(3), repeat=5):
            reach = [1 << i for i in range(3)]
            for i, event in enumerate(events):
                if event != 2:
                    reach[vertices[i]] |= 1 << vertices[i+1]
            for k in range(3):
                for j in range(3):
                    if reach[j] & (1 << k):
                        reach[j] |= reach[k]
            if any(event == 1 and reach[vertices[i+1]] & (1 << vertices[i])
                   for i, event in enumerate(events)):
                counts["unfair_cycle"] += 1
                continue
            counts["fair_graph"] += 1
            used, start = set(), 0
            for i, event in enumerate(events):
                if event:
                    block = set(vertices[start:i+1])
                    assert used.isdisjoint(block)
                    if used:
                        counts["adjacent_blocks"] += 1
                    used.update(block)
                    start = i + 1
                    if event == 2:
                        # After a clearing the final vertex may recur immediately.
                        if vertices[start] in used:
                            counts["clearing_endpoint_reused"] += 1
                        used.clear()
                assert used.isdisjoint(vertices[start:i+2])
    assert min(counts.values()) > 0 and len(counts) == 4
    return {"status": "PASS", "counts": dict(counts)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true",
                        help="add ten rank and index seeds and the three-counter "
                             "cap-two projection enumeration")
    args = parser.parse_args()
    results = {
        "boundedness": boundedness(args.extended),
        "domination": domination(args.extended),
        "stabilization": stabilization(),
        "ordered_histories": ordered_histories(),
        "stage_intervals": stage_intervals(),
        "status": "PASS",
    }
    print(json.dumps(results, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
