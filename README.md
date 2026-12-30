# Uniform Decidability of Boundedness, Domination, and Eventual Constancy for Multi-Counter Distance–Parity Tree Automata

[Qian Peng](mailto:qianpeng@student.unimelb.edu.au) (corresponding author) and Peiwei Wu · December 29, 2026

[Manuscript source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff) · [Published paper and companion](https://zenodo.org/records/25776028)

## Results

On full infinite binary trees, let $f$ and $g$ be the costs of two one-way alternating parity automata. The input specifies any finite number of independent counters. They can increment, idle and reset. Numerical values do not guard transitions. A strategy may depend on the entire tree, and its bound must hold on every play.

- **Uniform boundedness.** Sections 2–8 decide whether one bound suffices on all trees and compute a witness on success. The simultaneous response construction works on arbitrary trees.
- **Domination.** Section 9 decides whether for every $m$ there is an $n$ such that $g(t)\le m$ implies $f(t)\le n$ for every tree $t$. On success one can compute the least such $n$ for each $m$. On failure one can compute a single $m$ and, for each $n$, a regular counterexample. Mutual domination gives equivalence. The case $g=0$ gives uniform boundedness.
- **Eventual constancy.** Section 10 decides stabilization of the sublevels on any given regular input language. It computes the least cutoff and a limit automaton on success. On failure every proposed cutoff has a regular witness of finite cost above it.

These decisions include checked B costs and dual S sublevels. The arguments give elementary time bounds for explicit one-way descriptions. For fixed automata with $k$ right counters, domination implies a bound $2^{O((m+1)^k\log(m+2))}$ on the least left cap. A polynomial suffices for a nondeterministic B or alternating B-Büchi automaton on the right. Even for deterministic pairs, the degree cannot be fixed independently of the automata.

## One strategy at a shared threshold

Section 11 requires the same strategy to keep every B report at most $n$ and every S report strictly above $n$.

| Model | Task and hypothesis | Result |
| --- | --- | --- |
| Alternating, one pair | Stabilization, increasing | $\Sigma^0_2$-complete |
| Nondeterministic, two pairs | Stabilization, increasing | $\Sigma^0_2$-complete |
| Nondeterministic, one pair | Uniform universality | $\Sigma^0_1$-complete even on increasing families with union all trees |
| Nondeterministic, one pair | Stabilization, no monotonicity promise | $\Sigma^0_2$-complete even when each tree misses at most one level |
| Nondeterministic, one pair | Stabilization, increasing | Undecidable even with a fixed proper regular union |

The one-pair reductions use no resets and at most one non-destructive report per counter per play. The two-pair construction uses repeated reports and resets. For an increasing family with a promised, given regular union, stabilization is semidecidable by testing equality with that union. The exact classification for an increasing nondeterministic one-pair family with no given union is left undecided here.

## Formalization

The [archived Lean 4 companion](MulticounterDistanceParity-lean4-e2e-v120.tar.gz) proves all twenty numbered statements in the totalized model of Section 2 with the original estimates. It comprises 205 modules and 1,088 theorem roots. The independent kernel check recorded there covers 16,573 declarations including dependencies. For Theorems 18–20 both membership and hardness concern numerical codes of finite transition tables. This includes the separate undecidability result with a fixed proper regular union. The proofs use an alternative trace encoding, bounded graph searches and `Classical.choice` for fixed finite enumerations. For each source predicate the map from input indices to table codes is proved primitive recursive.

The twenty numbered statements are unchanged here. The sharper estimates, elementary complexity analysis, one-pair stabilization argument without monotonicity, other unnumbered variants, general code extraction and the independent tests in `verify.py` are outside the formalization.

Extract `MulticounterDistanceParity-lean4-e2e-v120.tar.gz` into a subdirectory `companion` and run:

~~~sh
python3 -I -B -W error companion/verify_artifact.py main.tex
python3 -I -B -W error companion/coverage.py main.tex
~~~

This compares all 20 numbered statements verbatim against the preserved Lean 4 sources, exports, and logs from [the v1.1.2 verification deposit](https://zenodo.org/records/25776028) (and also validates v1.1.1 and v1.1.2 editions directly).

## Reproduction

The finite checks use the Python standard library with assertions enabled. From this source directory run

~~~sh
shasum -a 256 -c SHA256SUMS.txt
python3 -B -W error verify.py
~~~

The three suites exercise finite parity games and routing, trace comparison and delayed decisions, and stabilization and shared-threshold constructions. Appendix B explains their scope. The general decision procedures and the reductions are mathematical proofs.

To typeset the manuscript with a populated Tectonic cache, run `tectonic --only-cached -Z deterministic-mode main.tex` from the same directory.

## Related work

The [parity-index paper](https://doi.org/10.5281/zenodo.25757170) supplies the adjacent-index, ordinal-region and summary methods adapted here. Independent counters require handling compulsory interruptions and resets with arbitrary interval maxima. The decision part of the word game specializes [Colcombet’s habilitation, Proposition 7.42](https://frec.labri.fr/uploads/Site/FREC-D6.pdf#page=143). Sections 6–7 give a direct proof with an explicit bound.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, formulated the algorithmic framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
