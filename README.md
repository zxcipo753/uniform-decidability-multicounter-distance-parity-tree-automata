# Uniform Decidability of Boundedness for Multi-Counter Distance–Parity Tree Automata

Qian Peng and Peiwei Wu · December 29, 2026

[Read the preprint](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py)

The paper gives a uniform decision procedure for one-way alternating and nondeterministic parity automata on full infinite binary trees. A single finite bound must work on every input. The accepting strategy may depend on the entire tree and must respect the bound on all its plays. The counters start at zero and independently increment, idle or reset. Their values never guard transitions.

Sections 2–5 construct bounded-width replies for the refuting player. Sections 6–8 eliminate the numerical bound in a game on words and give a computable witness on positive instances. Section 9 treats check-only costs, the dual S upper-bound convention and comparison with a nondeterministic B automaton. The paper leaves open whether the threshold languages eventually stabilize at a proper subset of all trees in the general case. It gives no elementary running-time bound.

## Reproduction

Run these commands from the directory containing the paper. The script needs Python 3.8 or later with assertions enabled and uses only the standard library. Tectonic builds the PDF from the single source file.

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -B verify.py
python3 -B verify.py --extended
tectonic main.tex
```

The checksum list refers to the distributed files. Check it before rebuilding, since a new PDF may contain a different creation timestamp.

The default run uses seed 4802. It checks finite parity games and their positional strategies, counter normalization, local rank and routing conditions, matrix products, and accounting at checks. A second solver tests diagnostic regular trees. The optional extended run repeats the rank and adjacent-index suites with seeds 4803 through 4812. Both modes print JSON and exit successfully when all assertions pass.

Appendix B describes the scope of the tests. The script does not implement the full decision procedure or establish the transfinite arguments.

## Citation

Use the preferred citation in [CITATION.cff](CITATION.cff). Qian Peng is the [corresponding author](mailto:qianpeng@student.unimelb.edu.au).
