# Uniform Decidability of Boundedness, Domination, and Eventual Constancy for Multi-Counter Distance–Parity Tree Automata

[Qian Peng](mailto:qianpeng@student.unimelb.edu.au) (corresponding author) and Peiwei Wu · December 29, 2026 · v1.1.1

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff)

[Published manuscript (v1.1.0)](https://doi.org/10.5281/zenodo.25760380) · [All published versions](https://doi.org/10.5281/zenodo.25757614)

This local candidate adds a Stage-1 Lean 4 companion to the published manuscript. The mathematical statements and proofs are unchanged.

## Results

The automata run on full infinite binary trees. Independent counters increment, idle or reset without guarding transitions. A strategy may depend on the entire input tree, and the bound must hold on every play of the strategy.

- **Uniform boundedness.** Sections 2–8 decide whether one cap works on all trees and compute a witness on success. The simultaneous response theorem applies to arbitrary trees. Its proof uses ordinal ranks.
- **Domination and equivalence.** Section 9 decides the boundedness preorder $f \preceq g$ for two alternating automata. For each right cap, a positive answer supplies a left cap. On failure the algorithm returns a right sublevel on which the left value is unbounded and a regular counterexample for any proposed left cap. Mutual domination gives equivalence. Uniform universality is the special case $g=0$. Pointwise numerical comparison is undecidable.
- **Eventual constancy.** Section 10 decides stabilization relative to any regular input language, returning the least cutoff and an automaton for the limit on success. A failed cutoff has a regular witness of finite cost above that cutoff. The regular overapproximation used here can contain nonregular trees of infinite cost.

These results cover all-values B, checked B and dual S sublevels. Complementing the S sublevels gives the corresponding stabilization result for strict S superlevels. The positive algorithms give computable bounds without an elementary running-time estimate.

## One strategy at a shared threshold

Section 11 requires one strategy to make every B report at most $n$ and every S report strictly greater than that same $n$. All hardness reductions give increasing families.

| Model | Task | Classification |
| --- | --- | --- |
| Alternating, one B and one S | Stabilization | $\Sigma^0_2$-complete |
| Nondeterministic, two B and two S | Stabilization | $\Sigma^0_2$-complete |
| Nondeterministic, one B and one S | Uniform universality | $\Sigma^0_1$-complete |
| Nondeterministic, one B and one S | Stabilization | Undecidable even with a fixed proper regular union, in $\Sigma^0_2$ |

The one-pair reductions use no resets and at most one report per counter per play under non-destructive reporting. The two-pair construction uses repeated reports and resets. The exact classification of stabilization for one nondeterministic pair remains open here.

## Stage-1 Lean 4 companion

In the totalized model the development proves 7 of 20 numbered results, namely Lemmas 2, 4, 9, 10, 11 and 17 and Corollary 13. Lemma 17 includes both leastness and agreement on regular trees. Theorems 1, 3, 8, 14, 16 and 18–20, Lemmas 5 and 15, Corollaries 6 and 12 and Proposition 7 remain partial. The 27 groups of open obligations are listed in `SCOPE.md` and `verification.json` inside the archive. The uniform decision algorithm remains open in Lean.

The separate archive **`MulticounterDistanceParity-lean4-stage1-v111.tar.gz`** has SHA-256 `7d4e53061109c75845ceccb94ffe2565acaf8e5cd5bb710086c22f9e3af3ed3e`. Place it beside `main.tex` and `verify.py`. From that directory, use Python 3.12 or later for filtered extraction, with XZ available for the offline check. The files are at the archive root. Extract into a new directory.

```sh
printf '%s  %s\n' '7d4e53061109c75845ceccb94ffe2565acaf8e5cd5bb710086c22f9e3af3ed3e' 'MulticounterDistanceParity-lean4-stage1-v111.tar.gz' | shasum -a 256 -c -
mkdir stage1
python3 -m tarfile --filter data -e MulticounterDistanceParity-lean4-stage1-v111.tar.gz stage1
python3 -I -B -W error stage1/verify_artifact.py main.tex
python3 -I -B -W error stage1/coverage.py main.tex
```

The first script checks the archived evidence against both recorded builds. It accepts either the v1.1.0 manuscript or this candidate and can also run without a manuscript argument. The second prints the statement map for the supplied source. Neither command reruns a proof kernel.

## Reproduction

Run from the directory containing the paper with Python 3.8 or later, assertions enabled, and Tectonic. The verifier uses only the Python standard library. The build below fixes the PDF timestamp. Check the distributed hashes before rebuilding, as different toolchains can change the PDF.

```sh
shasum -a 256 -c SHA256SUMS.txt
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py --extended
SOURCE_DATE_EPOCH=1798502400 tectonic -X compile main.tex
```

Both runs print one JSON report with separate results for three suites.

- `boundedness` checks capped parity games, normalization, simultaneous replies, rank and routing conditions, path products and accounting. The default seed is 4802. The extended run repeats the rank and adjacent-index tests with seeds 4803 through 4812.
- `domination` compares finite graph tests on 90,000 two-vertex trace graphs. Separately it solves 75 alternating public-history instances and checks delayed routing and extracted bounds on qualitative wins. It also tests projection, shortening and fair continuation. The extended run adds the three-counter cap-two projection.
- `stabilization` compares qualitative and capped games on 345 regular presentations, tests 248 language differences and checks both threshold translations. It exercises the shared-padding, trace and transfer constructions. A forced interior priority peak and 243 interval-budget checks detect reset marks that forget earlier priorities or omit the closing edge.

Appendix B gives details. These checks cover finite instances. The general synthesis algorithms, ordinal induction and computability lower bounds are proved in the paper.

## Related work

The [companion parity-index paper](https://doi.org/10.5281/zenodo.25757170) supplies the adjacent-index, ordinal-region and summary methods adapted here. The present paper treats simultaneous responses for independent counters, including compulsory interruptions and resets with arbitrary interval maxima. The word-game decision statement specializes [Colcombet’s habilitation, §7.9, Proposition 7.42](https://www.irif.fr/~colcombe/Publications/habilitation-colcombet_v1.1.pdf#page=141).
