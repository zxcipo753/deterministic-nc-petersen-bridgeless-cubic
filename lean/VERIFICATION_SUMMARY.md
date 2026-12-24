# PetersenNC proof checking

The [coverage guide](COVERAGE_FINAL.md) describes the mathematical scope of the development. The archived [replay record](4k_replay_report.json) applies to the original Lean sources. Paper-only extensions do not change this record.

## Identity and checks

The toolchain is Lean 4.35.0 with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The SHA-256 digest computed by `source_digest` over the Lean sources, toolchain and Lake configuration is `68808d7d30359d212fe3fc4416340c990ef6df9406298d8849946daa26a5792e`.

The record includes the build result and the actual output of `#print axioms`. Each registered target depends on a subset of `propext`, `Classical.choice` and `Quot.sound`. The source inspection checks the specification imports and readbacks. Reflexivity checks equality of formal expressions. The connection to the paper requires a separate mathematical comparison.

The stored record reports a successful Lake build and export, acceptance by the two Lean checker configurations and a successful replay by the Rust checker nanoda. The Lean configurations share the default kernel. The raw export digest is `12feeac128c3a1ddf7222e84eab2f5db2481212e785e11cf1baa5ce87e13ec1a`. The export is regenerated from source during full replay and is not required for a normal build.

The script checks computability flags for the named routines. Its ten evaluation lines are examples. Seven output patterns are asserted, including the ladder equality flag and the two joint walk counts on the four-vertex complete graph. Evaluation supplies no proof of a circuit bound.

## Reproduction

Run in this directory. A static inspection uses only Python and performs no proof checking.

```sh
python3 -B check_lean.py --static-only
```

To build the proofs, install the pinned Lean toolchain, make the locked dependencies available, and run

```sh
lake --wfail build PetersenNC
```

For a full export and replay, the driver expects a compatible Linux environment with `leanexport`, `leanchecker`, `leanchecker-paranoid` and `nanoda_bin` available. Choose fresh output names to preserve the stored record.

```sh
python3 -B check_lean.py --json-out replay.json --archive export.ndjson.gz
```
