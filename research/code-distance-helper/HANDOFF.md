# QuantumCodeDistance_properties: proved generic helper and exact wrapper

## Status

`Generic.lean` is an unconditional, successfully compiled Lean proof of the full distance-properties conjunction for **any** physical operator weight `Module.End Complex HP -> Nat`. Both physical and logical spaces are arbitrary finite-dimensional complex inner-product spaces and V is the actual arbitrary linear isometry. No correctness hypothesis, tensor-support surrogate, new axiom or endpoint weakening is added.

`ExactWrapper.lean.in` instantiates that stronger theorem at the **actual reviewed weight expression** from `LocalOperatorSupport`, preserving every original endpoint parameter and the complete `show ...` conjunction. `CompleteSupportSource.lean.in` combines the generic proof, required imports and this wrapper as queue-ready support text. These files require a real global `LocalOperatorSupport` supplier and are not claimed to compile in its absence.

`Development.lean` successfully compiles that exact wrapper and the original `QuantumCodeDistance` type and value with the full registered `LocalOperatorSupport` type explicitly bound as an implicit development parameter. The pending distance helper is **proved**, not assumed, in that probe. Its printed declaration exposes the supplier parameter. This is honest expression-connection evidence conditional on the support supplier, not a closed native supplier connection.

Root requested return at this stage so it can release this research worker slot and coordinate final native compilation when the actual LocalOperatorSupport supplier is available. Only the native controller may grant endpoint credit. No native state, plan, translations, queues, Proofs, English or controller files were modified.

## Mathematical reduction actually proved

The generic declarations are under `QuantumCodeDistanceHelper`:

- `compression_iff`: `P E P = c P` iff `V† E V = c I`, using the actual adjoint and `V†V=I`.
- `end_scalar_of_dim_one`: every logical endomorphism is scalar when logical dimension is one. This proves all physical operators detectable in that boundary case and supports the specified distance `n+1`.
- `exists_nonscalar`: when logical dimension is at least two, choose a finite algebraic basis b and its first coordinate functional. The map `A(x)=b.coord(0)(x) • b(0)` sends `b(0)` to itself and `b(1)` to zero, so it is nonscalar.
- `exists_nondetectable`: transport that actual A through V as `E=V A V†`. Its compression is exactly A, proving nondetectability without assuming it or assuming any special physical tensor factors.
- `minimum_properties`: the natural-number set of weights of nondetectable operators is nonempty. `Nat.sInf_mem` supplies an operator attaining its minimum; `Nat.sInf_le` gives all lower bounds.
- `projector_unitary`: for every actual logical linear isometric equivalence U, the projector for `V.comp U.toLinearIsometry` equals the projector for V. Detectability and distance therefore agree at the same fixed physical weight.
- `properties`: assembles the exact conjunction, including zero/addition/scalar closure and below-distance detection. The `hK >= 1` assumption is used to split the logical dimension into one or at least two.

The nonscalar logical map is an **algebraic coordinate rank-one idempotent**, rather than an orthogonal rank-one projector. An orthonormal basis is unnecessary: the proof needs only its nonscalarity and the identity `V†(V A V†)V=A`. Thus this elaboration choice retains the essential English reduction without changing any hypotheses, the physical P, the genuine Hilbert adjoint, or the target endpoint.

## Exact reviewed wrapper

The wrapper is generated directly from `translations/QuantumCodeDistance.json`: its type is the original parameter/let prefix plus the exact full conjunction, and its proof uses the original actual support-weight expression. The original endpoint definition is included without replacing its body in the development probe. `build_probe.py` reproduces these files from the two reviewed translation JSON files plus the unconditional generic proof.

The wrapper does not use or need any asserted laws of the support weight: the generic theorem is stronger. Nevertheless the final wrapper binds **the registered actual support weight**, not a new arbitrary-weight hypothesis on the original endpoint. All original register-inner-product and finite-factor assumptions remain in its interface even when the stronger generic proof does not need them.

To close the native connection, import the actual compiled LocalOperatorSupport declaration under its registered name, add the contents of `CompleteSupportSource.lean.in` as ordinary support, and recompile the unchanged reviewed QuantumCodeDistance value. If native supplies imports separately, deduplicate the import lines as routine source packaging; do not replace the supplier with a section variable or fake an upstream olean. The declaration exported for the original call is exactly `QuantumCodeDistance_properties`.

## Compilation and axiom evidence

Both final compiler invocations exited zero:

```sh
bash /home/lazyinspirit/Projects/workflow-engines/tools/lean-workflow/compile-with-slot.sh /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock timeout --kill-after=8s 180s /home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lake env lean -j1 research/code-distance-helper/Generic.lean
bash /home/lazyinspirit/Projects/workflow-engines/tools/lean-workflow/compile-with-slot.sh /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock timeout --kill-after=8s 180s /home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lake env lean -j1 research/code-distance-helper/Development.lean
```

All Lean invocations in this task used that shared compiler slot, exact compiler and timeout. Logs are `Generic-success.log` and `Development-success.log`; the latter has only unused-binder warnings associated with preserving the exact reviewed interfaces. `AXIOM_AUDIT.txt` records the audits: all printed declarations depend only on `propext`, `Classical.choice`, `Quot.sound`. `compile-receipt.json` records successful exit codes, source hashes and the precise conditional connection status. There is no `sorry`, `admit`, `native_decide` or new axiom in the retained proof source.

Imports use the existing compiled mathlib revision `048fffa1dbcd080d3058fab41d8c188168595c22`, Apache-2.0. Core APIs actually used include the genuine `LinearMap.adjoint`, `LinearIsometry.adjoint_comp_self'`, `LinearIsometryEquiv.adjoint_toLinearMap_eq_symm`, finite algebraic bases and coordinates, and `Nat.sInf_mem`/`Nat.sInf_le`. Additional existing PiTensorProduct imports support the exact wrapper interface. No physicslib, Mackey theorem or unverified external distance theorem is used. No upstream rebuild, cache update or dependency update was run.

## Failed elaboration routes

The first draft tried to simplify long composed linear-map identities using composition associativity alone; simp did not expose all `V†V` cancellations or scalar compositions. The final proof instead evaluates the map equalities pointwise and uses a separately proved `adjoint_apply` identity.

The dimension-one characterization is a root-namespace theorem, not `FiniteDimensional.finrank_eq_one_iff_of_ne_zero'`. The isometric-equivalence linear adjoint API is `adjoint_toLinearMap_eq_symm`; the continuous-map variant is the wrong API for this endpoint. Those API mistakes were corrected, with no mathematical changes.

The first minimum-bound draft had the desired `sInf` inequality but did not unfold the `distance` conditional. The corrected proof rewrites the non-dimension-one branch explicitly. Initial compiler-error runs were unsuccessful development attempts; Lean's error recovery printed provisional `sorryAx` dependencies in those failed runs. They are not successful evidence and no `sorry` was entered in the source. The retained final logs and audits are clean and contain only the standard three axioms.

No new plan IDs, supervisory mathematical amendments, endpoint changes or extra hypotheses are requested.
