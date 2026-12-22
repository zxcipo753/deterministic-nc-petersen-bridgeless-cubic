# Deterministic NC Perfect Matching and Well-Spread Perfect Matchings in Bridgeless Cubic Multigraphs

[![Lean 4 + nanoda_bin](https://img.shields.io/badge/Lean%204.35.0-4%2F4%20Kernels%20%2B%20nanoda__bin%20(42%2C460%20decls)-brightgreen)](lean/VERIFICATION_SUMMARY.md)

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Verification program](verify.py) · [Lean 4 formalization](lean/)

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
December 22, 2026 · Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

## Result

A logspace-uniform deterministic NC algorithm constructs a perfect matching in a bridgeless loopless cubic multigraph. Parallel edges have distinct labels. One specified edge may be required or forbidden.

The algorithm can simultaneously meet every three-edge cut exactly once. Such a matching is called **well-spread** (WSPM). Its incidence vector preserves the value of every three-edge cut under the uniform fractional matching that assigns one third to each edge. The complementary 2-factor meets every such cut twice.

The theorem concerns a promise search problem. It makes no claim about optimizing arbitrary edge weights, cubic graphs with bridges, or general nonbipartite matching.

## Reading the proof

- Section 1 describes the reductions and their inverses. Figure 1 shows how two different ladder interiors agree at four labelled ports.
- Section 2 proves that any maximal packing of certified reductions makes progress. Every chosen witness contains a mark. When the same set of marks recurs, strict nesting of the witness unions forces a substitution along any sufficiently long chain. The expanding pieces and the greedy cycle sequence occur only in this proof.
- Section 3 constructs the packing by prefix counts and deterministic bit fixing. Section 3.1 lifts prescribed matchings through a laminar family of quotients and proves the equations for all crossing cuts.

## Reproduction

With Tectonic and Python 3.8 or later installed, run the following commands in this directory. The verifier uses only the Python standard library. Tectonic may fetch TeX packages on its first run.

```sh
tectonic main.tex
python3 -I -B -W error verify.py
```

The program prints one line of counts per suite and ends with `PASS all 8 suites`. A failed check or an empty required category raises an exception and gives a nonzero exit status.

| Suite | Finite checks |
| --- | --- |
| `residue_tests` | Integrates 5,423 open cells for 68 rational threshold vectors. Checks marginal probabilities, pairwise independence and a quadratic score. |
| `packing_runs` | Executes activation and simultaneous prefix fixing on 20 explicit families with overlapping and repeated footprints. Checks conditional means, progress and maximality. |
| `walk_prefix_tests` | Compares the weighted walk recurrence with 2,080 complete encodings for a deleted edge of the four-vertex complete graph. Tests 309 prefixes, including repeated labels and inactive slots. |
| `mis_tests` | Checks independent sets, domination, the estimator and edge removal on all 1,100 labelled simple graphs of orders zero through five and five further examples. |
| `signature_runs` | Checks the figure, empty deletion lists, disconnected models, and 1,261 matching lifts through 32 substitutions. |
| `tiny_cubic` | Enumerates 20,126 labelled cubic inputs, allowing parallel edges at orders two, four and six and using simple graphs at order eight. Checks 14,932 alternating deletions on the detailed cases. |
| `named_runs` | Tests the Petersen graph, a flower snark, nested and spliced examples, crossing cuts, forbidden edges and simultaneous deletion on a circular ladder. |
| `k6` | Checks support, tight odd cuts and uncrossing on 5,733 nonempty faces of the perfect matching polytope of the complete graph on six vertices. |

The detailed tests cover all connected bridgeless inputs through order six. At order eight they cover the connected bridgeless graphs whose zero-based generation index is divisible by 71. They compare two cut enumerations, require every edge in turn, and compare the walk certificates with a bridge search. The other connected bridgeless eight-vertex inputs are checked by enumerating matchings and testing that well-spread matchings cover all edge labels.

The finite checks use exhaustive matching search in small quotients. The cycle-reduction examples use a greedy packing, and separate tests exercise the proposal rule on explicit families. The program does not build the circuit family or certify the asymptotic proof.

## Lean 4 formalization

The [`lean/`](lean/) directory contains the companion Lean 4 formalization `PetersenNC` (`leanprover/lean4:v4.35.0`, Mathlib `56a00585`; 16 Lean files, 22,652 lines, source SHA-256 `68808d7d30359d212fe3fc4416340c990ef6df9406298d8849946daa26a5792e`).

- **Quadruple-kernel replay (`full-4k-replay`, `build_ran: true`)**: Cold `lake --wfail build PetersenNC` (`0` errors, `0` warnings), `leanchecker --from-export` PASS, `leanchecker-paranoid --from-export` PASS, and independent Rust kernel `nanoda_bin` checking **`42,460` declarations with zero errors** over **`40,624` top-level `leanexport` records** (`31,205` theorems, `8,510` defs, `873` inductives, `29` Mathlib/core opaque entries, `4` quotients, `3` standard axioms).
- **Spec-Gate & hygiene**: `71` closed theorems in `PetersenNC.SpecGate` (pure specification import firewall importing only `Defs`, `SpecDefs`, and Mathlib) paired with exact native `rfl` readbacks and `verified_bundle` (`143/143` targets strictly `⊆ [propext, Classical.choice, Quot.sound]`, `0 sorry / 0 admit / 0 custom axiom / 0 native_decide / 0 partial / 0 opaque` in project code). All `15` computable solvers pass `Lean.isNoncomputable = false` and asserted `#eval` smoke tests (including positive K4 cycle certificate and K4 joint-certificate block counts `(2, 2080)`).
- **Exact scope**: For each labelled edge of a connected bridgeless loopless cubic multigraph, Lean 4 proves the existence of a well-spread perfect matching containing that edge and another avoiding it, together with three-edge-cut uncrossing, laminar cut equations for integer edge vectors, laminar matching lifts, shore signatures and label- and port-preserving shore substitution, certified even-cycle deletion and conditional suppression lifts, non-vacuous mark-forcing for all even cycle lengths `>= 4` (with nonempty shore and small-cut guards), expander decomposition and fault-tolerant diameter, continuous pairwise-independent residue sampling, weighted walk prefix DP, and conditional maximal independent set progress. The manuscript supplies the logspace-uniform deterministic NC Boolean circuit construction, polynomial-size and polylogarithmic-depth resource bounds, multi-component assembly, and the global deterministic selection, packing progress, and reconstruction proofs.

To run the static hygiene, pin, import-firewall, and `rfl` readback audit locally without Lean installed:

```sh
python3 lean/check_lean.py --static-only
```

See [`lean/VERIFICATION_SUMMARY.md`](lean/VERIFICATION_SUMMARY.md), [`lean/COVERAGE_FINAL.md`](lean/COVERAGE_FINAL.md), and [`lean/4k_replay_report.json`](lean/4k_replay_report.json) for full machine-checkable logs and hashes. The compressed NDJSON export closure (`petersen_nc_export.ndjson.gz`, 55 MiB, SHA-256 `8878f78c3fd51871550cca1a58f2b3c612567719ef3f05343c1560af76658f88`) is attached to the GitHub Release `v1.1.0`.

## Citation and license

[Citation metadata](CITATION.cff) and [deposit metadata](.zenodo.json) accompany the manuscript. The files are distributed under the [MIT license](LICENSE).
