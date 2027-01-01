# Deciding Domination for Alternating Distance–Parity Tree Automata with Independent Counters

Standalone Lean 4 formalization prepared for Palomar submission.

- **Preprint (Zenodo Concept DOI)**: https://doi.org/10.5281/zenodo.25757614
- **Latest Manuscript Deposit**: https://doi.org/10.5281/zenodo.25857627 (v1.2.2, 29 December 2026)
- **Authors**: Qian Peng ([ORCID: 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)), Peiwei Wu
- **Correspondence**: `qianpeng@student.unimelb.edu.au`
- **Repository**: https://github.com/zxcipo753/uniform-decidability-multicounter-distance-parity-tree-automata

## Mathematical Scope Summary

ParityChallenge separates two distinct families over multi-counter distance-parity automata on full infinite binary trees `List Bool -> S`: uniform decidability of uniform boundedness (Theorems 1 in three forms, returning a common `Option Nat` cap) and exact Sigma^0_2 / Sigma^0_1 undecidability classifications for shared mixed-threshold stabilization and uniform universality (Theorems 18-20). Principal domination (`compare_levels`) and minimal relative stabilization (`first_cutoff`) stay in `ParitySolution`.

## Structure

- `Parity/` and `Parity.lean`: Lean 4 proof development in this repository (`Lean 4.35.0`, pinned `mathlib4`).
- `ParityChallenge.lean`: standalone theorem/definition interface importing Mathlib only and declaring `ParityChallenge` targets (`sorry`-stubbed for `lake comparator`).
- `ParitySolution.lean`: solution module re-exporting `Parity`.
- `comparator.json`: machine comparator manifest (`propext`, `Quot.sound`, `Classical.choice` only).
- `formalization.yaml`: structured metadata, scope boundaries, and known gaps (Palomar schema v0.4 profile preserving author ORCID fields and `background` source relations).

## Exported Challenge Targets (6)

- `Parity.positive_decision`: Uniform boundedness decision procedure for positive alternating distance-parity tree automata.
- `Parity.nondeterministic_decision`: Uniform boundedness decision procedure for nondeterministic distance-parity tree automata.
- `Parity.uniform_boundedness`: Uniform boundedness decision procedure over totalized offer/reply alternating tables with `Nonempty R`.
- `Parity.alternating_stabilization`: Sigma^0_2-completeness of stabilization under shared mixed thresholds for alternating automata with one B/S pair.
- `Parity.nondeterministic_universality`: Sigma^0_1-completeness of one-pair uniform universality and undecidability of fixed-cylinder stabilization.
- `Parity.nondeterministic_stabilization`: Sigma^0_2-completeness of stabilization under shared mixed thresholds for nondeterministic automata (2 B and 2 S counters).

## Alignment & Exclusions

Comparator covers Theorems 1, 18, 19, and 20 only. Numbered results 2-17, `compare_levels`, `first_cutoff`, and the nine unnumbered `Fact`s added in v1.2.2 lie outside Comparator coverage (proved results stay in `Parity/` / `ParitySolution.lean`).

## License

This Lean 4 repository branch is licensed under the [MIT License](LICENSE). The companion manuscript remains under CC BY 4.0 at Zenodo.
