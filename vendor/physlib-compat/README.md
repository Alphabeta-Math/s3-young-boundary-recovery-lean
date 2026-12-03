# Minimal Physlib compatibility port

This directory adapts selected finite-channel definitions and proof methods from [leanprover-community/physlib](https://github.com/leanprover-community/physlib), revision **1b49d81f276190985bdbfa272af364e2db43965d**:

- [QuantumInfo/Channels/MatrixMap.lean](https://github.com/leanprover-community/physlib/blob/1b49d81f276190985bdbfa272af364e2db43965d/QuantumInfo/Channels/MatrixMap.lean): the `MatrixMap` abbreviation and `of_kraus` construction.
- [QuantumInfo/Channels/Unbundled.lean](https://github.com/leanprover-community/physlib/blob/1b49d81f276190985bdbfa272af364e2db43965d/QuantumInfo/Channels/Unbundled.lean): `IsTracePreserving`, `IsCompletelyPositive`, `IsTracePreserving.of_kraus_isTracePreserving`, `congruence_CP`, `of_kraus_CP` / `of_kraus_isCompletelyPositive`, and the positive-congruence/finite-sum proof method.

Original copyright and Alex Meiburg attribution are retained. The original Apache-2.0 license is included. This does not relicense the separate owner diagram library.

The upstream snapshot uses Lean4.36.0 and mathlibfc4f59, while this project uses Lean4.36.0-rc2 and mathlib048fffa. We therefore port the small needed result rather than claim an import of the whole upstream package. Changes: specialize coefficients to Complex; use the namespace `S3PhysicslibCompat`; write reference amplification by matrix blocks; explicitly prove its action on simple tensors and its Kraus-tensor-identity formula; retain the source's trace-cyclicity and congruence-plus-sum methods. A transparency option also used upstream is needed for matrix elaboration in this toolchain. No mathematical axiom is added.

The implementation in [`Proofs/PhyslibCompat/Kraus.lean`](../../Proofs/PhyslibCompat/Kraus.lean) is a normal module of the existing proof library. `S3PhysicslibCompat/Kraus.lean` here is a compatibility re-export, not a second copy of the declarations. The implementation proves the CP and TP contracts and preservation of positive trace-one density operators. Compiler and axiom evidence is under `evidence/physlib-compat-*`. Successful supplier-port compilation is distinct from native registration of the article's endpoints. The native article proofs must actually use or faithfully adapt this connection before it counts as their dependency.

The Born probability rule is a physical assumption of the adopted quantum-mechanical model. Physlib's channel theorems validate mathematical operations within that model; they do not prove an empirical law from pure algebra. The paper's physical-assumptions clarification states this explicitly.

To reproduce the local port check after preparing the pinned Mathlib dependencies:

```sh
lake build Proofs.PhyslibCompat.Kraus
lake env lean evidence/physlib-compat-import-audit.lean
```

Earlier unsuccessful compatibility-probe logs are retained as history. Compiler recovery placeholders in those failed logs are not accepted proofs. The successful source/import receipts and exact hashes identify the checked version.
