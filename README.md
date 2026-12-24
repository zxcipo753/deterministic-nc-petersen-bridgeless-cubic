# Deterministic NC Perfect Matching and Well-Spread Perfect Matchings in Bridgeless Cubic Multigraphs

Qian Peng and Peiwei Wu  
December 22, 2026 · Expanded December 25, 2026  
[Paper](main.pdf) · [Source](main.tex) · [Finite checks](verify.py) · [Formal statements](lean/PetersenNC/SpecGate.lean)

## What the algorithm constructs

For a bridgeless loopless cubic multigraph with distinct edge labels, the algorithm returns a perfect matching meeting every three-edge cut once. One label can be required or forbidden. The circuits are deterministic, logspace-uniform, of polynomial size and polylogarithmic depth. No expansion promise or matching oracle is used.

* Theorem 6 allows two forbidden labels.
* Theorem 7 retains the single-label option and meets every four-edge bond in zero or two edges. A bond is an inclusion-minimal nonempty cut. An eight-vertex example precludes combining the two guarantees in general.
* Corollary 9 constructs an even subgraph meeting every three- and four-edge bond in any loopless multigraph, with one edge optionally omitted.
* Theorem 10 reduces general perfect matching to avoidance of a matching of unrestricted size, even with the small-cut condition on the host in Section 5. The decision and search reductions are separate.

Sections 1 and 2 give the reductions and the progress argument. The expanding pieces and the sequence of shortest even cycles are only used in the proof. Section 3 selects reductions by exact prefix counts and assembles well-spread matchings along a tree of three-edge cuts. Section 4 handles crossing four-edge bonds using cyclic orders and tables of matching choices.

## Building the paper

Run the following command in this directory with Tectonic installed. The first run may download TeX packages. Both figures are drawn from the source, and the bibliography is included.

```sh
tectonic main.tex
```

## Checking finite instances

Use Python 3.8 or newer with its standard library.

```sh
python3 -I -B -W error verify.py
```

The program enumerates small graphs and compares local operations with exact matching and connectivity tests. It checks all labelled loopless cubic multigraphs through order six and all labelled simple cubic graphs of order eight. The detailed reduction checks at order eight use a fixed sample. On the remaining connected bridgeless cases the program checks edge coverage by well-spread matchings. The small graphs are generated directly from the degree constraints.

The two-label and four-edge tests run through order six and on selected larger examples. They use serial tree traversal, exhaustive local matching search and explicit enumeration of cyclic choices. Other checks compare walk counts with padded encodings, integrate finite residue arrangements with rational arithmetic, test the packing procedure on explicit lists, and check uncrossing identities on small faces. The program does not generate circuits, test the asymptotic progress estimate or implement Corollary 9 or Theorem 10. No computational search is needed for the proofs.

## Lean 4

The [coverage guide](lean/COVERAGE_FINAL.md) identifies hypotheses, specializations and the boundary between formal and paper proofs. For a connected input, Lean proves existence of a well-spread perfect matching containing a specified label and of one avoiding it. It also proves local results used in the analysis. The global circuit construction and the extensions beyond the single-label result are proved on paper.

For a source-only inspection run

```sh
python3 -B lean/check_lean.py --static-only
```

This command does not run Lean. See the [replay notes](lean/VERIFICATION_SUMMARY.md) for the pinned dependencies, the existing machine-readable report and instructions for rebuilding the formal project.
