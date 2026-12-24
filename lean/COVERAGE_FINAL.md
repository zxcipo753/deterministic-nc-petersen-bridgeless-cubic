# Formal statements and their use in the paper

Start with [SpecGate](PetersenNC/SpecGate.lean), which imports the specification layer. [MainTheorem](PetersenNC/MainTheorem.lean) proves the statements, gives reflexive readbacks and collects the proofs in `verified_bundle`. The specifications have no free parameters. Many contain universal quantifiers and explicit hypotheses. The manuscript develops additional algorithms beyond the scope of these files.

## Theorem 1

For a connected labelled loopless cubic multigraph satisfying `IsPetersenClass` and each edge label, `theorem1UnconditionalWSPMPrescribedAndForbidden` proves existence of a well-spread perfect matching containing that label and of another avoiding it. The two matchings need not coincide. The paper gives the algorithm, the combination across components and the complexity bounds.

## Reading the specifications

| Part in SpecGate | Formal content | What the paper supplies |
| --- | --- | --- |
| 1. Basic | Cut parity, inequalities, graph predicates and matching parity on small cuts | Input encoding, connectivity algorithms and their costs |
| 2. SmallSolver | Tutte sufficiency, one label required or forbidden, two- and three-port existence and lifting | Alternating-forest implementation and its use on small instances |
| 3. ShoreSignature | Counting signatures, port visibility, substitution and matching lift for explicitly numbered compatible shores, ladder example | Listing the shores and choosing and storing models in parallel |
| 4. CertifiedCycle | Rerouting under certified deletion, disjoint supports with the stated footprint conditions, chain properties and conditional lift | Producing the chains, path indexing, combining different reductions and reconstructing all rounds |
| 5. ProgressWitness | Expansion, marking and counting inequalities, fault diameter, witness or certificate, nesting under cycle hypotheses | Deriving the needed hypotheses in a residual piece after an arbitrary maximal packing |
| 6. ShortestCycleAttach | Density, attachment distances, cyclic gaps, short paths and the one-exterior-edge argument | Identifying the clean vertices available at each use of the shortest-cycle test |
| 7. MarkForcing | Shortest-cycle cases with explicit small-cut and nonemptiness hypotheses, laminar mark counts, interface and layer bounds, conditional progress and depth inequalities | Verifying all premises jointly, choosing the witness family, restricting the search to 38 ports and the shorter walk bound |
| 8. Derandomizer | Continuous residue moments, rational comparisons and cell constancy, attainment for supplied weights and an average | Enumerating a representative of every positive-area cell and implementing the search by circuits |
| 9. ParallelPacking | Exclusion identities, load, thinning and branch lemmas, weighted walk sum with step and edge restrictions, a concrete joint count | Direction-dependent port prefixes, padded joint encodings, simultaneous row choices and termination of maximal packing |
| 10. DeterministicMIS | Good degrees, probability window, estimator, expectation and conditional decay | Choosing the marks, removing isolates, iteration and maximality |
| 11. LaminarWSPM | Uncrossing, crossing descent, equations for integer vectors, quotient lifting, single-label existence and a crossing example | Real-vector extension, tree construction, parallel evaluation and multiple connected components |

In particular, the progress statements are conditional ingredients of Lemma 2, and the count and probability identities are ingredients of Lemma 5. No export states that there exists a logspace-uniform family of circuits of the indicated size and depth. Theorem 6, the bridge-tree application, Theorem 7, Lemma 8, Corollary 9, the sharpness examples in Section 4 and Theorem 10 are outside the formal specification.
