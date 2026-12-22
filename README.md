# Deterministic NC Perfect Matching and Weighted-Spanning Perfect Matchings in Bridgeless Cubic Multigraphs

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Verification program](verify.py)

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
December 22, 2026 · Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

## Result

A logspace-uniform deterministic NC algorithm constructs a perfect matching in a bridgeless loopless cubic multigraph. Parallel edges have distinct labels. One specified edge may be required or forbidden.

The algorithm can simultaneously meet every three-edge cut exactly once. Such a matching is called **well-spread** (WSPM). Its incidence vector preserves the value of every three-edge cut under the uniform fractional matching that assigns one third to each edge. The complementary 2-factor meets every such cut twice.

The theorem concerns a promise search problem. It makes no claim about optimizing arbitrary edge weights, cubic graphs with bridges, or general nonbipartite matching.

## Reading the proof

- Section 1 describes the reductions and their inverses. Figure 1 shows how two different ladder interiors agree at four labelled ports.
- Section 2 proves that any maximal packing of certified reductions makes progress. The expanding pieces and the greedy cycle sequence occur only in this proof.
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

## Citation and license

[Citation metadata](CITATION.cff) and [deposit metadata](.zenodo.json) accompany the manuscript. The files are distributed under the [MIT license](LICENSE).
