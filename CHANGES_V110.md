# Changes in v1.1.0

Theorem 1, the algorithm, its complexity bounds and the verification program are unchanged.

## P1 · Problem statement

The manuscript, PDF metadata, README, citation entries and local deposit metadata now use **Well-Spread Perfect Matchings**. The abstract explains that rounding preserves the three-edge cut sums of the fixed vector $x_e=1/3$. The introduction distinguishes this guarantee from the weighted optimization in Boyd–Iwata–Takazawa, Corollary 4.3.

## P2 · Prior work

- The introduction cites Gawrychowski–Wasylkiewicz (ESA 2024) for the sequential $O(n\log n)$ algorithm for ordinary perfect matching.
- Section 1.2 recovers the matching pattern of Eppstein–Vazirani, §2, by adding one leaf terminal per port. The additional partitions track connectivity before and after one internal edge failure.
- Sections 2.2 and 3.1 explain how the two uncrossing arguments relate to Peng–Wu, Lemma 3.1. Section 3.1 credits Svensson–Tarnawski, Lemma II.2, for the laminar cut-span principle.
- Lemma 5 identifies the column-fixing method from Peng–Wu, Lemma 7.1, and explains how prefix counts handle repeated walk visits.

## P2 · Proof of the progress lemma

- Section 2.4 restricts the mark assertion to **chosen** witnesses and starts with an inclusion-minimal clean witness among those choices.
- Section 2.5 distinguishes witness unions from their mark sets. Both inner shores miss the outer cycle, while the outer witness meets it. This proves strict nesting even when the mark sets coincide.

## Companion Lean 4 formalization (`PetersenNC`)

- Added [`lean/`](lean/) (`16` Lean files, `22,652` lines; Lean `4.35.0`, Mathlib `56a00585`) with `71` closed pure-specification gates, `71` exact native `rfl` readbacks, `verified_bundle` (`143/143` targets strictly `⊆ [propext, Classical.choice, Quot.sound]`), and `15` computable solvers passing `Lean.isNoncomputable = false` and asserted `#eval` checks.
- Verified end-to-end via an atomic four-kernel replay (`mode: full-4k-replay`, `build_ran: true`): cold `lake --wfail build PetersenNC` (`0` warnings), `leanchecker --from-export` PASS, `leanchecker-paranoid --from-export` PASS, and independent Rust kernel `nanoda_bin` checking `42,460` declarations with zero errors over `40,624` top-level `leanexport` records (including `29` Mathlib/core opaque entries).
- Documented the exact verified scope boundary in the manuscript, `README.md`, and `lean/VERIFICATION_SUMMARY.md`: Lean 4 formalizes connected-graph WSPM existence (prescribed/forbidden edge), laminar 3-edge-cut uncrossing and integer cut equations, laminar lifting, shore signatures and label-/port-preserving shore substitution, certified deletion and conditional suppression lifts, mark-forcing for all even lengths `>= 4` with nonempty small-cut guards, expander decomposition/diameter, residue sampling, walk prefix DP, and conditional MIS progress; the manuscript supplies the logspace-uniform deterministic NC circuit construction, resource bounds, multi-component assembly, and global packing/selection/reconstruction proofs.

## Manuscript and verification

The byline (`Qian Peng` and `Peiwei Wu`) and original first-posting date (`December 22, 2026`) in `main.tex` are preserved. Metadata files record version `1.1.0` (`2026-12-23`).

Tectonic reported zero errors, warnings, overfull boxes and underfull boxes. All eight suites in `verify.py` passed with exit code 0.
