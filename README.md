# Deciding Domination for Alternating Distance–Parity Tree Automata with Independent Counters

[Qian Peng](mailto:qianpeng@student.unimelb.edu.au) (corresponding author) and Peiwei Wu · First released December 29, 2026 · Release v1.2.3 (synchronized packaging revision, January 1, 2027 UTC)

[Manuscript source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff) · [License](LICENSE) · [Public repository](https://github.com/zxcipo753/uniform-decidability-multicounter-distance-parity-tree-automata) · [Publication record](https://doi.org/10.5281/zenodo.25757614) · [Lean 4 proofs and verification records](https://zenodo.org/records/25776028)

## Results

On full infinite binary trees, let $f$ and $g$ be the costs of two one-way alternating parity automata. The input specifies any finite number of independent counters. They can increment, idle and reset. Numerical values do not guard transitions. A strategy may depend on the entire tree, and its bound must hold on every play.

- **Domination.** Theorem 14 (Section 8) decides the boundedness preorder. For every right cap $m$, is there a left cap $n$ such that $g(t)\le m$ implies $f(t)\le n$ on every tree $t$? On success one can compute the least such $n$ for each $m$. On failure one can compute a single $m$ and, for each $n$, a regular counterexample. Mutual domination gives equivalence.
- **Uniform boundedness.** The case $g=0$ asks whether one bound works on all trees. Sections 2–7 decide this case and compute a witness on success. The simultaneous response construction works on arbitrary trees.
- **Eventual constancy.** Section 10 decides stabilization of the sublevels on any given regular input language. It computes the least cutoff and a limit automaton on success. On failure every proposed cutoff has a regular witness of finite cost above it.

Section 9 bounds the least correction. Section 11 analyzes the decision procedures. For explicit one-way descriptions, all three decisions take at most triply exponential time, including checked B and dual S sublevels. For fixed automata with $a$ left and $k$ right counters, domination implies that the least left cap is at most $2^{O((m+1)^k)}$. For a nondeterministic B automaton on the right, $O((m+1)^{ak})$ suffices, with optimal degree for $a=1$ and $k\ge 1$. An alternating B-Büchi right side also gives a polynomial bound.

## One strategy at a shared threshold

Section 12 requires the same strategy to keep every B report at most $n$ and every S report strictly above $n$.

| Model | Task and hypothesis | Result |
| --- | --- | --- |
| Alternating, one pair | Stabilization, increasing | $\Sigma^0_2$-complete |
| Nondeterministic, two pairs | Stabilization, increasing | $\Sigma^0_2$-complete |
| Nondeterministic, one pair | Uniform universality | $\Sigma^0_1$-complete even on increasing families with union all trees |
| Nondeterministic, one pair | Stabilization, no monotonicity promise | $\Sigma^0_2$-complete even when each tree misses at most one level |
| Nondeterministic, one pair | Stabilization, increasing | $\Sigma^0_1$-complete with joint resets, even without resets and with a fixed proper regular union |

Increasingness in the last row is a promise. Each reset, if present, clears both counters at once. Section 12.4 allows arbitrarily many non-destructive reports in its upper bound. For any given regular restriction, the pairs $(b,d)$ admitting some tree with one run meeting B at most $b$ and S at least $d$ on every branch form an effectively Presburger-definable set. For a candidate cutoff $N$, the restriction is the complement of level $N$ and the test uses $(b,d)=(m,m+1)$. No description of the union is required. This test concerns existence on a regular restriction. It does not construct an automaton for the unrestricted union.

The one-pair hardness constructions need no resets and at most one report per coordinate per play. The two-pair construction uses repeated reports and resets. For an increasing nondeterministic one-pair family **with independent resets**, the exact complexity without a supplied union remains open. The problem is undecidable and lies in $\Sigma^0_2$.

## Formalization

[Zenodo record 25776028](https://zenodo.org/records/25776028) contains the Lean 4 sources, exported proof terms, statement map and verification records for the [archived manuscript](https://zenodo.org/records/25776028/files/main.tex). The whole-file checksum in the records identifies that manuscript. The 20 numbered statements here match the archived ones byte for byte, including the labels and displays. This comparison checks the statements only.

The archive maps the 20 results to declarations in the totalized model with the original bounds. For ordered reports, the formal proof uses uniform cost comparisons and separate exact level tests for minimization. Theorems 18–20 concern numerical codes for finite transition tables. The proofs use a different trace encoding, bounded graph searches and `Classical.choice` for fixed finite enumerations. The map from indices to table codes is primitive recursive for each fixed source predicate. The unnumbered refinements, including the sharper width and growth estimates, the quadratic bound within a stable class, time analysis, the two-threshold Presburger argument and both unnumbered one-pair stabilization results, lie outside this coverage. The same holds for general code extraction and the Python tests.

<details>
<summary>Verify the archived evidence and compare the numbered statements</summary>

### Checking the archived evidence

From [Zenodo record 25776028](https://zenodo.org/records/25776028), download the Lean 4 archive and [main.tex](https://zenodo.org/records/25776028/files/main.tex) into a new directory, separate from the working copy. Save the archive as `proofs.tar.gz`. Check the downloads against the record. The archive's SHA-256 is `9dcb1a307efb2101ac5588bd3255bb9b84390d742afe5e58081ec2e575878488`. From that directory, using Python 3.12 or later with `lzma`, run

~~~sh
mkdir companion
python3 -I -B -m tarfile --filter data -e proofs.tar.gz companion
python3 -I -B -W error companion/verify_artifact.py main.tex
python3 -I -B -W error companion/coverage.py main.tex
~~~

These scripts check the archived sources, statement inventory, exported terms and recorded logs. They do not rerun the kernel. The extracted `SCOPE.md` describes the hypotheses and proof of each result.

### Comparing the numbered statements

Save the following as a standalone Python script and pass it the archived TeX path followed by the revised TeX path. The first assertion identifies the source in the linked deposit. Run with assertions enabled.

~~~python
from hashlib import sha256
from pathlib import Path
import re
import sys

archived, revised = (Path(p).read_bytes() for p in sys.argv[1:])
assert sha256(archived).hexdigest() == "f924eb11b3227b4e86641cf023ca820f56650b6ad130077eda01aa83fb196fb9"
pattern = rb'\\begin\{(theorem|lemma|proposition|corollary)\}.*?\\end\{\1\}'

def blocks(data):
    return [m[0] for m in re.finditer(pattern, data, re.S)]

original = blocks(archived)
assert len(original) == 20 and original == blocks(revised)
print("All 20 numbered statements match byte for byte.")
~~~

</details>

## Finite checks

From the working copy, run the standard-library tests with assertions enabled.

~~~sh
python3 -B -W error verify.py
~~~

The five suites cover boundedness, domination, stabilization and shared thresholds, ordered right histories, and intervals in the word game. The event-permutation tests include conditional right parity and two independent increment–reset implications. For the reset-free threshold test the script compares spending and earning steps with a full product on the remaining budget and demand. A periodic example tests both premature and valid extrapolation. The joint-reset tests compare exit sets labelled by segment maxima with full saturation. The optional `--extended` flag adds larger finite checks. Appendix B explains the limits of the finite evidence.

## Related work

The [archived parity-index paper](https://doi.org/10.5281/zenodo.25776852) gives the adjacent indices and ordinal regions in the proof of Theorem 4 and the unconditional word game in Lemma 5. Sections 6.1–6.2 give the $2c$ realization estimate and the colouring of cuts. Section 6.6 bounds each unstable list separately.

Here Lemma 11 proves the quadratic cut estimate $\gamma(r)=1+r(r+1)/2$ directly in terms of $d(J)=|\{x\in J:x^2\in J\}|$, and Section 7.4 uses an interval-configuration argument that counts the strategy size $Q_0$ only once. For the matrix monoid $\mathcal M$ and a winning strategy with $Q_0$ reachable configurations at round boundaries, the resulting word-game cap is at most $2(3^{|\mathcal M|}Q_0-1)$.

In the present paper compulsory increments can interrupt a simulation and lower resets can continue during the induction. Theorem 14 needs a conditional word test, a fair continuation after every public prefix and a delayed update of the right strategy. The decision part of the word game specializes [Colcombet’s habilitation, Proposition 7.42](https://www.irif.fr/~colcombe/Publications/habilitation-colcombet_v1.1.pdf#page=141).

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, formulated the algorithmic framework and proof strategy, reviewed and revised the manuscript and the Lean 4 formalization scope, and take responsibility for the content of the paper. AI assistants (Antigravity and Codex) contributed to proof exploration, Lean 4 formalization, verification scripting, and manuscript drafting.

## Release history (UTC) & license

- **v1.0.0** (2026-12-29 14:15 UTC, [Zenodo 25757615](https://doi.org/10.5281/zenodo.25757615)): Initial release under the boundedness title (nondeterministic right-hand comparison).
- **v1.1.0** (2026-12-29 15:37 UTC, [25760380](https://doi.org/10.5281/zenodo.25760380)): Unrestricted two-sided alternating comparison (all 20 numbered statements, including Theorem 14).
- **v1.1.2 / v1.2.0** (2026-12-30, [25776028](https://doi.org/10.5281/zenodo.25776028), [25777255](https://doi.org/10.5281/zenodo.25777255)): Lean 4 verification archive for the 20 numbered statements.
- **v1.2.2** (2027-01-01 UTC, [25857627](https://doi.org/10.5281/zenodo.25857627)): Domination title and two-parameter Presburger description. The historical GitHub tag (`main.tex` `60ad22ff...`) retained a nested `abstract` wrapper and `unicode-math`, while the Zenodo/release upload (`1c475f72...`) removed the duplicate abstract with a mismatched `SHA256SUMS.txt` PDF digest.
- **v1.2.3** (2027-01-01 UTC): Synchronized single-commit packaging release removing the duplicate `abstract` environment while retaining `unicode-math` for clean Unicode math extraction, fixing the Zenodo archive links in Appendix B, adding the standalone CC BY 4.0 `LICENSE` file, and publishing one unified `SHA256SUMS.txt` across GitHub and Zenodo. All 20 numbered theorem/lemma/proposition/corollary statements and the Lean 4 companion archive (`MulticounterDistanceParity-lean4-e2e-v120.tar.gz`, SHA-256 `ecc7e6aa0ffa3554000ac88e23f12f55a240772bfa6001a84d8f54e7c8f609fe`) are preserved unchanged.

The manuscript, verification scripts, and companion archive are distributed under [CC BY 4.0](LICENSE) ([license text](https://creativecommons.org/licenses/by/4.0/)).
