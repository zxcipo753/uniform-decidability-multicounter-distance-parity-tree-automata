# Uniform Decidability of Boundedness, Domination, and Eventual Constancy for Multi-Counter Distance–Parity Tree Automata

[Qian Peng](mailto:qianpeng@student.unimelb.edu.au) (corresponding author) and Peiwei Wu · December 29, 2026 · v1.1.2

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff)

[All published versions](https://doi.org/10.5281/zenodo.25757614) · [Previous manuscript (v1.1.1)](https://doi.org/10.5281/zenodo.25764058)

The Lean 4 companion now covers all twenty numbered results. The mathematical statements and proofs in the paper are unchanged.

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

## Lean 4 companion

The archive `MulticounterDistanceParity-lean4-e2e-v112.tar.gz` contains 205 Lean modules and 1,088 theorem roots. The proofs use the totalized model of Section 2. For Theorems 18–20 the development proves both membership and hardness on numerical codes of finite transition tables, including the separate undecidability result for a fixed proper regular union. It uses a different trace encoding, bounded searches over finite graphs and classical choice for fixed finite enumerations. The maps from input indices to table codes are proved primitive recursive. General code extraction, unnumbered logical variants and the finite tests in `verify.py` are outside these proofs.

Keep the archive beside the paper files. `SHA256SUMS.txt` covers exactly five files, `CITATION.cff`, `README.md`, `main.pdf`, `main.tex` and `verify.py`. It excludes `.zenodo.json` and the separate archive. The archive has its own internal `SHA256SUMS`. Use Python 3.12 or newer with the standard `lzma` module for the following commands. Extract into a new empty directory.

```sh
shasum -a 256 -c SHA256SUMS.txt
mkdir companion
python3 -I -B -m tarfile --filter data -e MulticounterDistanceParity-lean4-e2e-v112.tar.gz companion
python3 -I -B -W error companion/verify_artifact.py main.tex
python3 -I -B -W error companion/coverage.py main.tex
```

Both scripts accept the v1.1.1 and v1.1.2 sources. They verify the paper manifest and the repository metadata when present. The public deposit may omit `.zenodo.json`. Without a path they look for the paper beside the extracted directory or in its sibling `upstream` directory. The first command on the extracted evidence checks both archived build reports and the export. The second prints the full statement map. Neither reruns a proof kernel. See `companion/SCOPE.md` for the mathematical comparison.

## Reproduction

Run from the directory containing the paper with Python 3.8 or later, assertions enabled, and Tectonic. The verifier uses only the Python standard library. The build below uses a populated Tectonic cache and fixes the PDF timestamp. Check the distributed hashes before rebuilding, as different toolchains can change the PDF.

```sh
shasum -a 256 -c SHA256SUMS.txt
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py --extended
tectonic --only-cached -Z deterministic-mode main.tex
```

Both runs print one JSON report with separate results for three suites. If invoked with `-O`, the script restarts under the same interpreter in isolated mode with assertions enabled before running the tests.

- `boundedness` checks capped parity games, normalization, simultaneous replies, rank and routing conditions, path products and accounting. The default seed is 4802. The extended run repeats the rank and adjacent-index tests with seeds 4803 through 4812.
- `domination` compares finite graph tests on 90,000 two-vertex trace graphs. Separately it solves 75 alternating public-history instances and checks delayed routing and extracted bounds on qualitative wins. It also tests projection, shortening and fair continuation. The extended run adds the three-counter cap-two projection.
- `stabilization` compares qualitative and capped games on 345 regular presentations, tests 248 language differences and checks both threshold translations. It exercises the shared-padding, trace and transfer constructions. A forced interior priority peak and 243 interval-budget checks detect reset marks that forget earlier priorities or omit the closing edge.

Appendix B gives details. These checks cover finite instances. The general synthesis algorithms, ordinal induction and computability lower bounds are proved in the paper.

## Related work

The [companion parity-index paper](https://doi.org/10.5281/zenodo.25757170) supplies the adjacent-index, ordinal-region and summary methods adapted here. The present paper treats simultaneous responses for independent counters, including compulsory interruptions and resets with arbitrary interval maxima. The word-game decision statement specializes [Colcombet’s habilitation, §7.9, Proposition 7.42](https://www.irif.fr/~colcombe/Publications/habilitation-colcombet_v1.1.pdf#page=141).

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, formulated the algorithmic framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.
