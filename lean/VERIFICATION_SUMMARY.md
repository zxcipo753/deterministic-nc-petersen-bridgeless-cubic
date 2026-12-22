# PetersenNC — Quadruple-Kernel Lean 4 Verification Summary

## Build & Replay Identity
- **Project**: `PetersenNC` (`deterministic-nc-petersen-bridgeless-cubic`, `v1.1.0`)
- **Lean toolchain**: `leanprover/lean4:v4.35.0` (`githash eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)
- **Mathlib pin**: `56a005855ea17e0b0958f73ec801ae140b0a1679` (locked in `lakefile.toml` and `lake-manifest.json`)
- **Source footprint**: `16` Lean files (`PetersenNC.lean` + `15` modules under `PetersenNC/`), `22,652` lines
- **Source SHA-256**: `68808d7d30359d212fe3fc4416340c990ef6df9406298d8849946daa26a5792e`
- **Replay mode**: `full-4k-replay` (`build_ran: true`, total elapsed `917.0s`, zero `--skip-build`)

## Four-Kernel Verification Results
| Stage | Tool | Result |
| :--- | :--- | :--- |
| **Static audit** | `check_lean.py` | `0 sorry`, `0 admit`, `0` custom `axiom`, `0 native_decide`, `0 partial`, `0 opaque` in project code, `0` linter disables; pure SpecGate import firewall (`Defs`, `SpecDefs`, `SpecGate` import only Mathlib and each other) |
| **K1 (Elaborator + Kernel)** | `lake --wfail build PetersenNC` | Exit `0` (`0` errors, `0` warnings) from fresh project build |
| **Axiom & Spec-Gate Audit** | `#print axioms` + native `rfl` | All `143/143` exported targets (`71` closed `SpecGate` theorems + `71` exact `*_rfl` readbacks + `verified_bundle`) strictly `⊆ [propext, Classical.choice, Quot.sound]` |
| **Computability & `#eval`** | `Lean.isNoncomputable` + `#eval` | `15/15` executable solvers strictly computable (`isNoncomputable == false`); `10/10` concrete `#eval` smoke tests pass asserted outputs (including K4 positive cycle certificate `true` and exact K4 joint-certificate block counts `(2, 2080)`) |
| **Export Closure** | `leanexport` | `352,270,236` bytes, `6,639,922` lines, **`40,624` top-level export records** (`31,205` theorems, `8,510` defs, `873` inductives, `29` Mathlib/core opaque entries, `4` quotients, `3` standard axioms); raw NDJSON SHA-256 `12feeac128c3a1ddf7222e84eab2f5db2481212e785e11cf1baa5ce87e13ec1a`; gzipped `petersen_nc_export.ndjson.gz` (`55 MiB`, GitHub Release asset) SHA-256 `8878f78c3fd51871550cca1a58f2b3c612567719ef3f05343c1560af76658f88` |
| **K2 (Reference Checker)** | `leanchecker --from-export` | `Lean default kernel accepts the solution` |
| **K3 (Paranoid Checker)** | `leanchecker-paranoid --from-export` | `Lean default kernel accepts the solution` |
| **K4 (Independent Rust Kernel)** | `nanoda_bin` | **`Checked 42460 declarations with no errors`** (note: `nanoda_bin` counts inductive constructors/recursors in addition to the `40,624` top-level `leanexport` records) |

## Verified Scope Boundary
For each labelled edge of a connected bridgeless loopless cubic multigraph, the Lean 4 development proves the existence of a well-spread perfect matching containing that edge and another avoiding it (`theorem1UnconditionalWSPMPrescribedAndForbidden`). It formalizes three-edge-cut uncrossing, laminar cut equations for integer edge vectors, and matching lifts through a laminar family of three-edge cuts. It also verifies shore signatures and label- and port-preserving shore substitution (`shoreSubstitutionPetersenAndLift`), certified even-cycle deletion and suppression lifting, the mark-forcing lemmas for lengths 4, 6, 8, and $\ge 10$ with nonempty small-cut guards (`markForcingLen4And6`, `markForcingLen8`, `markForcingLenGe10`, `everyMinimalCleanWitnessHasMark`), expander decomposition and fault-tolerant diameter, continuous pairwise-independent residue sampling, weighted walk prefix DP, and conditional maximal independent set round progress.

The Lean 4 formalization does **not** formalize the deterministic logspace-uniform $\mathsf{NC}$ Boolean circuit family, polynomial-size or polylogarithmic-depth resource bounds, multi-component assembly, or the global deterministic selection, maximal-packing assembly, and end-to-end reconstruction proofs; those remain arguments of the accompanying manuscript.
