#!/usr/bin/env python3
"""Finite regression tests for multi-counter distance-parity tree automata.

Run with Python 3.8 or newer, standard library only. The first suite solves
capped parity games, checks the returned strategies by cycle analysis, and
tests local steps of the proof. The complementary suite uses separate tuple
encodings, a second game solver for diagnostic examples, and sparse matrices.
Neither suite implements the general decision algorithm or proves the
ordinal induction. Run with --extended to include ten more seeded samples.
"""
import argparse
import collections
import itertools as it
import json
import random
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations_with_replacement, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true",
                        help="Repeat the rank and index checks with seeds 4803 through 4812")
    args = parser.parse_args()
    stats.clear()
    rng.seed(4802)
    test_trees()
    test_permutation()
    test_ranks()
    test_routing()
    test_phase_changes()
    test_indices()
    test_matrices()
    test_checks()
    result = {"status": "PASS", "seed": 4802, "counts": dict(stats)}
    if args.extended:
        stats.clear()
        for seed in range(4803, 4813):
            rng.seed(seed)
            test_ranks()
            test_indices()
        result["additional_runs"] = {"seed_range_inclusive": [4803, 4812],
                                     "counts": dict(stats)}
    result["complementary"] = complementary_checks()
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
