import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.LocalCheckExtractionAndResourceCount
import Proofs.CompletePhysicalQuantumInstrument
import Proofs.FiniteProjectiveMeasurement
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.TriangularFluxAncillaExtraction
import Proofs.VertexGaugePotentialActionAndEndpointOrbits

set_option maxHeartbeats 2000000

/- Full reviewed endpoint integration, 2026-12-05.
Reused the exact checked source suppliers from the continuing coordinator:
FirstExact.lean SHA256 9521919a7fd237d2d4f40bab63287f5a0ed86bd13231c58449f871de3cdc7fcc;
NativeSubgroup.lean SHA256 731b910c68697fe681f1968500ec3832b49c6251575b7f3a03f490eb07065aa5;
CombinedSupport.lean SHA256 56828e9e41b1e4977225b460165c8a61e78a43b8919d040ce8456065dda2a460;
NativeFineComplete.lean SHA256 ec5ea65f8be4caa9fd3f8b3c3e00a0b7dc3a06071e286013a52502d90c2aac95.
Their receipts and successful logs were inspected and the source hashes checked.
The full literal endpoint is assembled with no changed statement or hypotheses.
The mandatory shared-slot check of Integrated.lean (import connection) exited 0,
and its recursive audit reported exactly propext, Classical.choice, Quot.sound.
The present file embeds those source suppliers once, so no temporary helper
module needs installation by the controller. Prior HANDOFF comments embedded
below describe earlier partial stages, not the status of this assembled proof.
English method: trusted-verifier.tex lines 39-66 and 86-102, unnumbered proofs.
The only departure is small symbolic coordinate/instance transports and split
conjunct exports to bound elaboration. All local normalization, basis, subgroup
closure, unitarity and projector hypotheses are proved by the reused suppliers.
Rejected operators are not commuted. No extra binary-circuit 43-gate budget,
no noisy-verifier protection and no circuit fault-distance assertion is added.
No numbered Alphabeta proof steps were supplied. No affecting literature defect
is alleged; the unrelated foundation repeatability claim is not used.
Mathlib pin 048fffa1dbcd080d3058fab41d8c188168595c22 (Apache-2.0), Lean
leanprover/lean4:v4.36.0-rc2. Internal same-project artifacts use existing owner
authorization, with no blanket project license asserted. No direct Xiao or
Physlib theorem use is claimed. No new prerequisite, import rebuild or axiom.
-/
/- CURRENT HANDOFF: the reviewed article endpoint is not yet connected.
proof is empty and four concrete helper tasks are returned, repairing the
engine feedback that a substantial chain requires four tasks. No new plan
item, prerequisite, endpoint wording, or correctness premise is introduced.
The existing six coordinator dependencies are retained exactly.

Checked progress in this turn: NativeRecord.enumeration/ordered_eq/complete
parameterize the EXACT supplied dependent alphabet, rather than requiring
equality to LCE63.Ancilla. The value-preserving enumeration is List.get of a
nodup covering list; Equiv.piCongrLeft includes the dependent transports and
piCongrLeft_symm_apply proves value preservation. The actual mapped list is
identified with List.ofFn and the chronological fold with the reverse product.
SequentialInstrument.complete is reused with every local normalization supplied.
NativeFine derives initial isometry, lifted preparation unitarity, circuit
unitarity from gates in the actual controls list, the zero-column preparation
identity, zero-readout sandwich and complete fine family. NativeSequence uses
these with NativeRecord for full fine-record normalization, carries the zero
sandwich through the literal chronological fold, and uses the SAME adapter
and CompleteInstrument13.bit_effect_sum for binary completeness. These are
ordinary local declarations, conditional generic connectors. They do not
assert that their inputs have been matched to the reviewed native endpoint.

Concrete remaining native obligations are split into the four returned tasks:
(1) instantiate NativeSequence.fine_complete at actual native C/O/Ancilla,
using the exported LocalCheckExtractionAndResourceCount theorem's exact native
gate unitarity, with pointwise definitions and instance adapters;
(2) use that same native supplier for basis existence and its allPass=jointCheck
and allPass=P; apply NativeSequence.fine_zero to EVERY valid basis and identify
both all-pass folds;
(3) identify actual outputChecks with registered self-adjoint idempotent
checks and instantiate NativeSequence.binary_complete;
(4) connect the reviewed arbitrary-subgroup/flag second conjunct to the
checked BLD/SubgroupLuders/FlagUncompute support coefficient by coefficient.
The old named BLD.proved and both its full record sums remain available.
Neither they nor the generic connectors are native article-endpoint credit.

Prior failure diagnostic, retained rather than retried monolithically:
the reviewed letI chooses classical DecidableEq (Fin 3) inside permutation
enumeration, while LCE63.alphabet freezes instDecidableEqFin 3. The resulting
Ancilla subtype families are propositionally, not definitionally, equal.
The previous whole-endpoint rewrite produced an ill-typed dependent motive
(at basis i s), and the previous expanded congruence export hit 2,000,000
heartbeats. See the previous evidence/agent-work/proof-main-05a78b2f-36b1-
4284-88cc-269cd674951c/Final.lean and preserved source snapshots. The present
connectors avoid that domain rewrite. Current local generic elaboration failures
in FineConnectorCheck.lean/MiniCheck-failed.lean/SequenceCheck-failed.lean
were ordinary universe, implicit matrix-index or higher-order inference errors;
they do not establish a mathematical defect. The context has zero engine-
recorded builds of this article theorem; no statement amendment is suspected.

English proof provenance: english/trusted-verifier.tex, local-extraction proof
(lines 39-66) and binary Luders paragraph (lines 86-101). No numbered Alphabeta
steps are provided. The method is preserved: actual coherent unitaries before
complete readout, normalized chronological composition, the common all-pass
sandwich, and subgroup projector compression with no leakage. The necessary
elaboration departure is small symbolic lemmas and value-preserving dependent
record transports. No rejected Kraus factors are commuted; no uniform record
probabilities, noisy-verifier guarantee or extra-circuit 43-gate budget follows.
The forward coherent U in U-adjoint P_b U E is preserved. source/status-and-
corrections.md and the English source were read. Its unrelated repeatability
side claim in source/quantum-foundation-reference-check.md is not used; no
literature defect affecting this endpoint is alleged.

externalLeanVerifications were inspected. Every source AND successful log hash
in verification.json, flag-verification.json, coherent-verification.json,
fine-verification.json and sequential-verification.json was compared against
the actual files. All match. These are same-pin source suppliers, embedded
once as ordinary support, not installed imports or new external proof IDs.
ProjectionBlock.lean SHA256:
ea355728d794b6203c64263d09a152345d52dc76e690d12e75ef642ee662a98e.
FlagCheck.lean aggregate SHA256:
5eef567a0185cfebdeb9103d970b5ff4aaaf2a14e50ef48d23fdb04195223476.
CoherentCheck.lean aggregate SHA256:
bbfd540e323f89724a5fe159242abfba130ec9c7e7f9b720044de1c1cb36154d.
Fine.lean SHA256:
329985bd17eceedd1b7f474463b04c75e7baf50065bc491c39cfd59499b218d0.
Sequential.lean SHA256:
e5e36975476f748e9429166b8d6a7a908025f7de57e6621bf6280f72c9144a82.
Their unitary/isometry/compression/finite-outcome premises are explicit and
must be supplied in native integration. SubgroupLuders already discharges
the actual subgroup closure/inverse/uniform-preparation obligations; reuse it.

Meaningful external proofs actually used, from pinned Mathlib revision
048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0, inspected locally:
Matrix.conjTranspose_mul; Matrix.conjTranspose_mul_self_eq_zero under
ComplexOrder; Matrix.mul_kronecker_mul; Matrix.conjTranspose_kronecker;
List.Nodup.getEquivOfForallMemList; Equiv.piCongrLeft and its symm_apply.
The latter two are the list/dependent-Pi connection, not physical premises.
External records give exact source URLs and actual uses. No direct Xiao or
Physlib theorem use is claimed here. All project imports are the existing
compiled six prerequisites, with the supplied Lean v4.36.0-rc2/Mathlib pin.
No upstream build, unavailable compiled import, different-version artifact,
remote write, publication, new axiom, or agent dispatch is used.

CombinedSupport.lean and combined-support.log contain the final ordinary-support
compile and recursive axiom audit. Checks use ONLY compile-with-slot.sh with
the prescribed lock, -j1 and a 180s timeout started AFTER slot acquisition.
This is support credit, not a completed article proof.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192


/- Generic local support for the exact binary Lüders implementation.
   All unitary, isometry, compression and projector hypotheses remain explicit;
   the actual subgroup circuit must prove them before using this helper. -/
namespace ProjectionBlock
noncomputable section
open scoped Matrix ComplexOrder
variable {D C : Type*} [Fintype D] [Fintype C]
  [DecidableEq D] [DecidableEq C]

lemma fixes_projected_input (U : Matrix D D ℂ) (E : Matrix D C ℂ)
    (A : Matrix C C ℂ)
    (hU : U.conjTranspose * U = 1) (hE : E.conjTranspose * E = 1)
    (hcomp : E.conjTranspose * U * E = A)
    (hstar : A.conjTranspose = A) (hid : A * A = A) :
    U * E * A = E * A := by
  have hcstar : E.conjTranspose * U.conjTranspose * E = A := by
    have h := congrArg Matrix.conjTranspose hcomp
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hstar, Matrix.mul_assoc] using h
  have h00 : (U * E * A).conjTranspose * (U * E * A) = A := by
    calc
      _ = A * (E.conjTranspose * (U.conjTranspose * U) * E) * A := by
        simp only [Matrix.conjTranspose_mul, hstar, Matrix.mul_assoc]
      _ = A := by rw [hU, Matrix.mul_one, hE, Matrix.mul_one, hid]
  have h01 : (U * E * A).conjTranspose * (E * A) = A := by
    calc
      _ = A * (E.conjTranspose * U.conjTranspose * E) * A := by
        simp only [Matrix.conjTranspose_mul, hstar, Matrix.mul_assoc]
      _ = A := by rw [hcstar, hid, hid]
  have h10 : (E * A).conjTranspose * (U * E * A) = A := by
    calc
      _ = A * (E.conjTranspose * U * E) * A := by
        simp only [Matrix.conjTranspose_mul, hstar, Matrix.mul_assoc]
      _ = A := by rw [hcomp, hid, hid]
  have h11 : (E * A).conjTranspose * (E * A) = A := by
    calc
      _ = A * (E.conjTranspose * E) * A := by
        simp only [Matrix.conjTranspose_mul, hstar, Matrix.mul_assoc]
      _ = A := by rw [hE, Matrix.mul_one, hid]
  have hz : (U * E * A - E * A).conjTranspose * (U * E * A - E * A) = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      h00, h01, h10, h11]
    abel
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hz)

lemma zero_block (U : Matrix D D ℂ) (E : Matrix D C ℂ)
    (A : Matrix C C ℂ)
    (hU : U.conjTranspose * U = 1) (hE : E.conjTranspose * E = 1)
    (hcomp : E.conjTranspose * U * E = A)
    (hstar : A.conjTranspose = A) (hid : A * A = A) :
    U.conjTranspose * (E * E.conjTranspose) * U * E = E * A := by
  have hfixed := fixes_projected_input U E A hU hE hcomp hstar hid
  have hadj : U.conjTranspose * E * A = E * A := by
    calc
      _ = U.conjTranspose * (E * A) := Matrix.mul_assoc _ _ _
      _ = U.conjTranspose * (U * E * A) := by rw [hfixed]
      _ = E * A := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  calc
    _ = U.conjTranspose * E * (E.conjTranspose * U * E) := by
      simp only [Matrix.mul_assoc]
    _ = E * A := by rw [hcomp, hadj]

lemma binary_blocks (U : Matrix D D ℂ) (E : Matrix D C ℂ)
    (A : Matrix C C ℂ)
    (hU : U.conjTranspose * U = 1) (hE : E.conjTranspose * E = 1)
    (hcomp : E.conjTranspose * U * E = A)
    (hstar : A.conjTranspose = A) (hid : A * A = A) (b : Fin 2) :
    U.conjTranspose * (if b = 0 then E * E.conjTranspose else 1 - E * E.conjTranspose) *
      U * E = E * (if b = 0 then A else 1 - A) := by
  have hz := zero_block U E A hU hE hcomp hstar hid
  by_cases hb : b = 0
  · simpa only [if_pos hb] using hz
  · simp only [if_neg hb, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      hU, Matrix.one_mul, hz]

end
end ProjectionBlock


/- Actual thirteen-edge subgroup support for the existing binary verifier.
   Reuses registered gauge-action, group-average, unitary-graph and uniform
   basis-extension proofs; no physical correctness premise is assumed. -/
namespace SubgroupLuders
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix ComplexOrder
abbrev G := VertexOrbits13.G
abbrev C := VertexOrbits13.C
abbrev V := VertexOrbits13.V

def members (L : Subgroup G) : Finset G := Finset.univ.filter (fun s => s ∈ L)
@[simp] lemma mem_members (L : Subgroup G) (s : G) : s ∈ members L ↔ s ∈ L := by
  simp [members]

def average (L : Subgroup G) (v : V) : Matrix C C ℂ := fun out inp =>
  (Fintype.card L : ℂ)⁻¹ * ∑ s : L, if out = VertexOrbits13.A v s.val inp then 1 else 0

lemma average_eq (L : Subgroup G) (v : V) :
    average L v = LocalChecks13.avg v (members L) := by
  have hc : Fintype.card L = (members L).card :=
    Fintype.card_of_subtype (members L) (by intro s; simp)
  ext out inp
  simp only [average, LocalChecks13.avg]
  rw [hc]
  congr 1
  exact (Finset.sum_subtype (p := fun s : G => s ∈ L) (members L)
    (by intro s; simp)
    (fun s => if out = VertexOrbits13.A v s inp then (1 : ℂ) else 0)).symm

lemma average_selfAdjoint (L : Subgroup G) (v : V) :
    (average L v).conjTranspose = average L v := by
  rw [average_eq]
  apply LocalChecks13.avg_selfAdjoint
  intro s hs
  simpa only [mem_members] using L.inv_mem ((mem_members L s).mp hs)

lemma average_idempotent (L : Subgroup G) (v : V) :
    average L v * average L v = average L v := by
  rw [average_eq]
  apply LocalChecks13.avg_idempotent
  · exact ⟨1, (mem_members L 1).mpr L.one_mem⟩
  · intro s t hs ht
    exact (mem_members L (s*t)).mpr (L.mul_mem ((mem_members L s).mp hs) ((mem_members L t).mp ht))
  · intro s hs
    exact (mem_members L s⁻¹).mpr (L.inv_mem ((mem_members L s).mp hs))

def zero (L : Subgroup G) : L := ⟨1,L.one_mem⟩
def amplitude (L : Subgroup G) : ℂ := ((Real.sqrt (Fintype.card L : ℝ))⁻¹ : ℝ)

lemma uniform_basis_exists (L : Subgroup G) :
    ∃ B : Matrix L L ℂ,
      (B.conjTranspose * B = 1 ∧ B * B.conjTranspose = 1) ∧
      ∀ s : L, B s (zero L) = amplitude L := by
  let w : EuclideanSpace ℂ L := WithLp.toLp 2 (fun _ => amplitude L)
  have hw : ‖w‖ = 1 := LCE63Basis.uniform_norm
  obtain ⟨B, hu, hz⟩ := LCE63Basis.matrix_with_column (zero L) w hw
  exact ⟨B,hu,hz⟩

def controlEquiv (L : Subgroup G) (v : V) : (C × L) ≃ (C × L) where
  toFun p := (VertexOrbits13.A v p.2.val p.1,p.2)
  invFun p := (VertexOrbits13.A v p.2.val⁻¹ p.1,p.2)
  left_inv p := by
    rcases p with ⟨cfg,s⟩
    apply Prod.ext
    · exact VertexOrbits13.action_inv v s.val cfg
    · rfl
  right_inv p := by
    rcases p with ⟨cfg,s⟩
    apply Prod.ext
    · simpa only [inv_inv] using VertexOrbits13.action_inv v s.val⁻¹ cfg
    · rfl

def controlled (L : Subgroup G) (v : V) : Matrix (C × L) (C × L) ℂ :=
  TriangleFlux.graph (controlEquiv L v)

lemma controlled_unitary (L : Subgroup G) (v : V) :
    (controlled L v).conjTranspose * controlled L v = 1 ∧
      controlled L v * (controlled L v).conjTranspose = 1 :=
  TriangleFlux.graph_unitary (controlEquiv L v)

end
end SubgroupLuders


namespace SubgroupLuders
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix Kronecker ComplexOrder

def initial (L : Subgroup G) : Matrix (C × L) C ℂ :=
  TriangleFlux.graph (fun c => (c,zero L))
def lift (L : Subgroup G) (B : Matrix L L ℂ) : Matrix (C × L) (C × L) ℂ :=
  Matrix.kronecker (1 : Matrix C C ℂ) B
def coherent (L : Subgroup G) (B : Matrix L L ℂ) (v : V) :
    Matrix (C × L) (C × L) ℂ :=
  (lift L B).conjTranspose * controlled L v * lift L B

def prepared (L : Subgroup G) : Matrix (C × L) C ℂ :=
  fun out inp => if out.1 = inp then amplitude L else 0

lemma initial_isometry (L : Subgroup G) :
    (initial L).conjTranspose * initial L = (1 : Matrix C C ℂ) := by
  ext out inp
  simp [initial, TriangleFlux.graph, Matrix.mul_apply, Matrix.conjTranspose_apply,
    ite_mul, mul_ite, Matrix.one_apply, eq_comm]

lemma lift_unitary (L : Subgroup G) (B : Matrix L L ℂ)
    (hB : B.conjTranspose * B = 1 ∧ B * B.conjTranspose = 1) :
    (lift L B).conjTranspose * lift L B = 1 ∧
      lift L B * (lift L B).conjTranspose = 1 := by
  simp only [lift, Matrix.kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hB.1, hB.2,
    Matrix.one_kronecker_one, and_self]

lemma coherent_unitary (L : Subgroup G) (B : Matrix L L ℂ)
    (hB : B.conjTranspose * B = 1 ∧ B * B.conjTranspose = 1) (v : V) :
    (coherent L B v).conjTranspose * coherent L B v = 1 ∧
      coherent L B v * (coherent L B v).conjTranspose = 1 := by
  have hw := lift_unitary L B hB
  have hf := controlled_unitary L v
  constructor
  · calc
      _ = (lift L B).conjTranspose * (controlled L v).conjTranspose *
          (lift L B * (lift L B).conjTranspose) * controlled L v * lift L B := by
        simp only [coherent, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hw.2, Matrix.mul_one, Matrix.mul_assoc (lift L B).conjTranspose (controlled L v).conjTranspose (controlled L v),
        hf.1, Matrix.mul_one, hw.1]
  · calc
      _ = (lift L B).conjTranspose * controlled L v *
          (lift L B * (lift L B).conjTranspose) *
          (controlled L v).conjTranspose * lift L B := by
        simp only [coherent, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hw.2, Matrix.mul_one, Matrix.mul_assoc (lift L B).conjTranspose (controlled L v) (controlled L v).conjTranspose,
        hf.2, Matrix.mul_one, hw.1]

lemma lift_initial (L : Subgroup G) (B : Matrix L L ℂ)
    (hcol : ∀ s : L, B s (zero L) = amplitude L) :
    lift L B * initial L = prepared L := by
  ext ⟨c,s⟩ d
  simp [lift, initial, prepared, Matrix.kronecker, Matrix.kroneckerMap_apply,
    TriangleFlux.graph, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, hcol, Matrix.one_apply]

lemma coherent_compression (L : Subgroup G) (B : Matrix L L ℂ)
    (hcol : ∀ s : L, B s (zero L) = amplitude L) (v : V) :
    (initial L).conjTranspose * coherent L B v * initial L = average L v := by
  have hp := lift_initial L B hcol
  have hs := LCE63.controlled_sandwich (fun _ : L => amplitude L)
    (fun s : L => VertexOrbits13.A v s.val)
  dsimp only at hs
  calc
    _ = (lift L B * initial L).conjTranspose *
        (controlled L v * (lift L B * initial L)) := by
      simp only [coherent, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (prepared L).conjTranspose * (controlled L v * prepared L) := by rw [hp]
    _ = average L v := by
      apply Matrix.ext
      intro c d
      have h := hs c d
      change ((prepared L).conjTranspose * (controlled L v * prepared L)) c d = _
      rw [show ((prepared L).conjTranspose * (controlled L v * prepared L)) c d =
        ∑ s : L, star (amplitude L) * amplitude L *
          (if c = VertexOrbits13.A v s.val d then 1 else 0) from h]
      simp only [amplitude, LCE63.uniform_weight, average, Finset.mul_sum]

lemma binary_no_leakage (L : Subgroup G) (B : Matrix L L ℂ)
    (hB : B.conjTranspose * B = 1 ∧ B * B.conjTranspose = 1)
    (hcol : ∀ s : L, B s (zero L) = amplitude L) (v : V) (b : Fin 2) :
    (coherent L B v).conjTranspose *
      (if b = 0 then initial L * (initial L).conjTranspose
       else 1 - initial L * (initial L).conjTranspose) *
      coherent L B v * initial L =
    initial L * (if b = 0 then average L v else 1 - average L v) :=
  ProjectionBlock.binary_blocks (coherent L B v) (initial L) (average L v)
    (coherent_unitary L B hB v).1 (initial_isometry L)
    (coherent_compression L B hcol v) (average_selfAdjoint L v)
    (average_idempotent L v) b

end
end SubgroupLuders


namespace FlagUncompute
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D C : Type*} [Fintype D] [Fintype C]

abbrev mm {X Y Z : Type*} [Fintype Y]
    (P : Matrix X Y ℂ) (Q : Matrix Y Z ℂ) : Matrix X Z ℂ := P * Q
local infixl:70 " ⬝ " => mm

 def read (b : Fin 2) : Matrix D (D × Fin 2) ℂ :=
  fun out inp => if inp = (out,b) then 1 else 0
 def lift (U : Matrix D D ℂ) : Matrix (D × Fin 2) (D × Fin 2) ℂ :=
  fun out inp => if out.2 = inp.2 then U out.1 inp.1 else 0
 def initial (E : Matrix D C ℂ) : Matrix (D × Fin 2) C ℂ :=
  fun out inp => if out.2 = 0 then E out.1 inp else 0
 def copy (p : D → Prop) : Matrix (D × Fin 2) (D × Fin 2) ℂ :=
  fun out inp => if out.1 = inp.1 ∧ out.2 =
    (if p inp.1 then inp.2 else if inp.2 = 0 then 1 else 0) then 1 else 0
 def projector (p : D → Prop) (b : Fin 2) : Matrix D D ℂ :=
  fun out inp => if out = inp ∧ (if p out then (0 : Fin 2) else 1) = b then 1 else 0

lemma read_mul (b : Fin 2) {A : Type*} (N : Matrix (D × Fin 2) A ℂ) :
    read (D := D) b ⬝ N = fun d x => N (d,b) x := by
  ext d x
  simp [mm, Matrix.mul_apply, read, ite_mul]

lemma lift_adjoint (U : Matrix D D ℂ) : (lift U).conjTranspose = lift U.conjTranspose := by
  ext ⟨d,b⟩ ⟨e,c⟩
  by_cases h : b = c <;> simp [lift, Matrix.conjTranspose_apply, h, eq_comm]

lemma lift_initial (U : Matrix D D ℂ) (E : Matrix D C ℂ) :
    lift U ⬝ initial E = initial (U ⬝ E) := by
  ext ⟨d,b⟩ c
  fin_cases b <;> simp [mm, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    lift, initial, ite_mul, mul_ite]

lemma read_lift (U : Matrix D D ℂ) (b : Fin 2) :
    read (D := D) b ⬝ lift U = U ⬝ read (D := D) b := by
  rw [read_mul]
  ext d ⟨e,c⟩
  by_cases h : b = c <;> simp [mm, Matrix.mul_apply, read, lift, eq_comm, ite_mul, mul_ite, ite_and, h]

lemma read_copy_initial (p : D → Prop) (b : Fin 2) (E : Matrix D C ℂ) :
    read (D := D) b ⬝ copy p ⬝ initial E = projector p b ⬝ E := by
  apply Matrix.ext
  intro d c
  fin_cases b <;> by_cases hp : p d <;>
    simp [mm, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      read, copy, initial, projector, ite_mul, mul_ite, ite_and, hp, eq_comm]

lemma flag_kraus (p : D → Prop) (U : Matrix D D ℂ)
    (E : Matrix D C ℂ) (b : Fin 2) :
    read (D := D) b ⬝ ((lift U).conjTranspose ⬝ copy p ⬝ lift U) ⬝ initial E =
      U.conjTranspose ⬝ projector p b ⬝ U ⬝ E := by
  rw [lift_adjoint]
  calc
    _ = (read (D := D) b ⬝ lift U.conjTranspose) ⬝ copy p ⬝ (lift U ⬝ initial E) := by
      simp only [Matrix.mul_assoc]
    _ = U.conjTranspose ⬝ (read (D := D) b ⬝ copy p ⬝ initial (U ⬝ E)) := by
      rw [read_lift, lift_initial]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [read_copy_initial]; simp only [Matrix.mul_assoc]

end
end FlagUncompute


/- Exact completeness for a computational ancilla readout after an isometric
   circuit block. The actual circuit and initialized ancilla must prove the two
   displayed isometry equations. No gadget correctness is assumed. -/
namespace FineReadout
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D A C : Type*} [Fintype D] [Fintype A] [Fintype C]

abbrev mm {X Y Z : Type*} [Fintype Y]
    (P : Matrix X Y ℂ) (Q : Matrix Y Z ℂ) : Matrix X Z ℂ := P * Q
local infixl:70 " ⬝ " => mm

def read (s : A) : Matrix D (D × A) ℂ :=
  fun out inp => if inp = (out,s) then 1 else 0

lemma complete_frame : (∑ s : A, (read (D := D) s).conjTranspose ⬝ read s) =
    (1 : Matrix (D × A) (D × A) ℂ) := by
  apply Matrix.ext
  rintro ⟨d,a⟩ ⟨e,b⟩
  simp [mm, read, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, Prod.ext_iff, ite_mul, mul_ite, ite_and, eq_comm]
  split_ifs <;> simp

lemma complete (U : Matrix (D × A) (D × A) ℂ) (E : Matrix (D × A) C ℂ)
    (hU : U.conjTranspose ⬝ U = 1) (hE : E.conjTranspose ⬝ E = 1) :
    (∑ s : A, (read (D := D) s ⬝ U ⬝ E).conjTranspose ⬝
      (read s ⬝ U ⬝ E)) = (1 : Matrix C C ℂ) := by
  calc
    _ = E.conjTranspose ⬝ U.conjTranspose ⬝
        (∑ s : A, (read (D := D) s).conjTranspose ⬝ read s) ⬝ U ⬝ E := by
      simp only [mm, Matrix.conjTranspose_mul, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.mul_assoc]
    _ = 1 := by
      rw [complete_frame]
      dsimp only [mm] at hU hE ⊢
      rw [Matrix.mul_one, Matrix.mul_assoc E.conjTranspose U.conjTranspose U,
        hU, Matrix.mul_one, hE]

end
end FineReadout


/- Symbolic completeness of chronological finite instruments with a different
   finite outcome type at each check. Each actual local Kraus normalization
   remains an explicit premise and must be proved by the physical circuit. -/
namespace SequentialInstrument
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D I T : Type*} [Fintype D] [Fintype I] [Fintype T]

lemma compose (A : I → Matrix D D ℂ) (B : T → Matrix D D ℂ)
    (hA : ∑ i, (A i).conjTranspose * A i = 1)
    (hB : ∑ t, (B t).conjTranspose * B t = 1) :
    (∑ r : I × T, (B r.2 * A r.1).conjTranspose * (B r.2 * A r.1)) = 1 := by
  calc
    _ = ∑ i, (A i).conjTranspose * (∑ t, (B t).conjTranspose * B t) * A i := by
      simp only [Fintype.sum_prod_type, Matrix.conjTranspose_mul,
        Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = 1 := by simpa only [hB, Matrix.mul_one, Matrix.one_mul] using hA

def ordered {n : Nat} {A : Fin n → Type*}
    (K : (i : Fin n) → A i → Matrix D D ℂ) (r : (i : Fin n) → A i) :
    Matrix D D ℂ := (List.ofFn (fun i => K i (r i))).reverse.prod

lemma ordered_cons {n : Nat} {A : Fin (n+1) → Type*}
    (K : (i : Fin (n+1)) → A i → Matrix D D ℂ)
    (head : A 0) (tail : (i : Fin n) → A i.succ) :
    ordered K (Fin.cons head tail) =
      ordered (fun i : Fin n => K i.succ) tail * K 0 head := by
  simp [ordered, List.ofFn_succ, List.reverse_cons, List.prod_append]

theorem complete (n : Nat) (A : Fin n → Type*) [∀ i, Fintype (A i)]
    (K : (i : Fin n) → A i → Matrix D D ℂ)
    (h : ∀ i, (∑ a : A i, (K i a).conjTranspose * K i a) = 1) :
    (∑ r : (i : Fin n) → A i, (ordered K r).conjTranspose * ordered K r) = 1 := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    let tailK := fun i : Fin n => K i.succ
    have ht : (∑ r : (i : Fin n) → A i.succ,
        (ordered tailK r).conjTranspose * ordered tailK r) = 1 :=
      ih (fun i => A i.succ) tailK (fun i => h i.succ)
    let e : (A 0 × ((i : Fin n) → A i.succ)) ≃ ((i : Fin (n+1)) → A i) :=
      Fin.consEquiv A
    have he (z : A 0 × ((i : Fin n) → A i.succ)) :
        ordered K (e z) = ordered tailK z.2 * K 0 z.1 :=
      ordered_cons K z.1 z.2
    calc
      _ = ∑ z : A 0 × ((i : Fin n) → A i.succ),
          (ordered K (e z)).conjTranspose * ordered K (e z) := by
        symm
        apply Fintype.sum_equiv e
        intro z
        rfl
      _ = 1 := by
        simp_rw [he]
        exact compose (K 0) (ordered tailK) (h 0) ht

lemma foldl_reverse_prod {M : Type*} [Monoid M] (l : List M) (a : M) :
    l.foldl (fun U X => X * U) a = l.reverse.prod * a := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one]
    rw [ih]
    exact (mul_assoc _ _ _).symm

end
end SequentialInstrument
namespace BLD
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
open LCE63
def zero : (i : O) → Ancilla i := fun i =>
  ⟨1, by cases i with
    | inl j => cases j with
      | inl p => exact Finset.mem_univ 1
      | inr v =>
        change (1 : G) ∈ (if v.2 = 2 then H else Finset.univ)
        split
        · simp [H]
        · exact Finset.mem_univ 1
    | inr x => simp [alphabet, H]⟩
abbrev Operator := Matrix C C Complex
def isUnitary : {n : Type} → [Fintype n] → [DecidableEq n] →
    Matrix n n Complex → Prop := fun U =>
  Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
abbrev Bases := (i : O) → Matrix (Ancilla i) (Ancilla i) Complex
def validBasis : Bases → Prop := fun basis =>
  (∀ i : O, isUnitary (basis i)) ∧
  (∀ (i : O) (s : Ancilla i), basis i s (zero i) = amplitude i s) ∧
  (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
  (∀ x : Fin 3, basis (Sum.inr x) = 1)
def initialEmbedding : (i : O) → Matrix (C × Ancilla i) C Complex :=
  fun i out inp => if out = (inp, zero i) then 1 else 0
def read : (i : O) → Ancilla i → Matrix C (C × Ancilla i) Complex :=
  fun i s out inp => if inp = (out, s) then 1 else 0
def liftBasis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
def coherent : Bases → (i : O) →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun basis i =>
  Matrix.conjTranspose (liftBasis i (basis i)) * circuit i * liftBasis i (basis i)
def fine : Bases → (i : O) → Ancilla i → Operator := fun basis i s =>
  read i s * coherent basis i * initialEmbedding i
abbrev FineRecord := (i : O) → Ancilla i
def counted : Bases → FineRecord → Operator := fun basis κ =>
  List.foldl (fun U i => fine basis i (κ i) * U) 1 order
abbrev BinaryRecord := O → Fin 2
def joint : BinaryRecord → Operator := fun κ =>
  List.foldl (fun U i =>
    (if κ i = 0 then outputChecks i else 1 - outputChecks i) * U) 1 order
def P : Operator := VM * Matrix.conjTranspose VM
def subgroupZero : (L : Subgroup G) → L := fun L => ⟨1, L.one_mem⟩
def subgroupAmplitude : (L : Subgroup G) → Complex := fun L =>
  Complex.ofReal ((Real.sqrt (Fintype.card L : Real))⁻¹)
def validSubgroupBasis : (L : Subgroup G) → Matrix L L Complex → Prop :=
  fun L B => isUnitary B ∧ ∀ s : L, B s (subgroupZero L) = subgroupAmplitude L
def subgroupInitialize : (L : Subgroup G) → Matrix (C × L) C Complex :=
  fun L out inp => if out = (inp, subgroupZero L) then 1 else 0
def subgroupLift : (L : Subgroup G) → Matrix L L Complex →
    Matrix (C × L) (C × L) Complex := fun L B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
def controlledGauge : (L : Subgroup G) → V → Matrix (C × L) (C × L) Complex :=
  fun L v out inp =>
    if out.2 = inp.2 ∧ out.1 = action v (Subtype.val inp.2) inp.1 then 1 else 0
def subgroupCoherent : (L : Subgroup G) → Matrix L L Complex → V →
    Matrix (C × L) (C × L) Complex := fun L B v =>
  Matrix.conjTranspose (subgroupLift L B) * controlledGauge L v * subgroupLift L B
def subgroupAverage : (L : Subgroup G) → V → Operator := fun L v out inp =>
  (Fintype.card L : Complex)⁻¹ * Finset.sum Finset.univ (fun s : L =>
    if out = action v (Subtype.val s) inp then 1 else 0)
def subgroupZeroProjector : (L : Subgroup G) → Matrix (C × L) (C × L) Complex :=
  fun L out inp => if out = inp ∧ inp.2 = subgroupZero L then 1 else 0
def liftFlag : (L : Subgroup G) → Matrix (C × L) (C × L) Complex →
    Matrix ((C × L) × Fin 2) ((C × L) × Fin 2) Complex :=
  fun L U out inp => if out.2 = inp.2 then U out.1 inp.1 else 0
def copyIndicator : (L : Subgroup G) →
    Matrix ((C × L) × Fin 2) ((C × L) × Fin 2) Complex :=
  fun L out inp =>
    if out.1 = inp.1 ∧ out.2 =
      (if inp.1.2 = subgroupZero L then inp.2 else if inp.2 = 0 then 1 else 0)
    then 1 else 0
def flagInitialize : (L : Subgroup G) → Matrix ((C × L) × Fin 2) C Complex :=
  fun L out inp => if out = ((inp, subgroupZero L), 0) then 1 else 0
def flagRead : (L : Subgroup G) → Fin 2 →
    Matrix (C × L) ((C × L) × Fin 2) Complex :=
  fun L b out inp => if inp = (out, b) then 1 else 0
def binaryOutcome : (L : Subgroup G) → Matrix L L Complex → V → Fin 2 →
    Matrix (C × L) C Complex := fun L B v b =>
  flagRead L b *
    (Matrix.conjTranspose (liftFlag L (subgroupCoherent L B v)) *
      copyIndicator L * liftFlag L (subgroupCoherent L B v)) * flagInitialize L

def conclusion : Prop :=
((∃ basis : Bases, validBasis basis) ∧
  ∀ basis : Bases, validBasis basis →
    counted basis zero = P ∧ joint (fun _ => 0) = P ∧
    (Finset.sum Finset.univ (fun κ : FineRecord =>
      Matrix.conjTranspose (counted basis κ) * counted basis κ) = (1 : Operator)) ∧
    (Finset.sum Finset.univ (fun κ : BinaryRecord =>
      Matrix.conjTranspose (joint κ) * joint κ) = (1 : Operator))) ∧
(∀ L : Subgroup G,
  (∃ B : Matrix L L Complex, validSubgroupBasis L B) ∧
  ∀ B : Matrix L L Complex, validSubgroupBasis L B →
  ∀ v : V,
    let U := subgroupCoherent L B v
    let A := subgroupAverage L v
    isUnitary U ∧
    (∀ b : Fin 2,
      Matrix.conjTranspose U *
        (if b = 0 then subgroupZeroProjector L else 1 - subgroupZeroProjector L) * U *
          subgroupInitialize L =
        subgroupInitialize L * (if b = 0 then A else 1 - A)) ∧
    (∀ b : Fin 2,
      binaryOutcome L B v b = subgroupInitialize L * (if b = 0 then A else 1 - A)))

/- The English proof is unnumbered (trusted-verifier.tex, lines 36–66 and
86–101). We retain its preparation/control/readout and compute-copy-uncompute
method. The symbolic dependent-record telescope is an elaboration decomposition;
no gate count or all-pass identity is used to infer normalization. -/
lemma basis_exists : ∃ basis : Bases, validBasis basis := by
  obtain ⟨basis, hu, hc, hf, hm⟩ := LCE63.basis_exists
  exact ⟨basis, hu, (fun i s => hc i (zero i) rfl s), hf, hm⟩

lemma initial_isometry (i : O) :
    (initialEmbedding i).conjTranspose * initialEmbedding i = 1 := by
  ext out inp
  simp [initialEmbedding, Matrix.mul_apply, Matrix.conjTranspose_apply,
    ite_mul, mul_ite, Matrix.one_apply, eq_comm]

lemma lift_eq (i : O) (B : Matrix (Ancilla i) (Ancilla i) ℂ) :
    liftBasis i B = Matrix.kronecker (1 : Matrix C C ℂ) B := by
  ext ⟨c,s⟩ ⟨d,t⟩
  simp [liftBasis, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma lift_unitary (i : O) (B : Matrix (Ancilla i) (Ancilla i) ℂ)
    (hB : isUnitary B) : isUnitary (liftBasis i B) := by
  simp only [isUnitary] at hB ⊢
  simp only [lift_eq, Matrix.kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hB.1, hB.2,
    Matrix.one_kronecker_one, and_self]

lemma mul_unitary {D : Type} [Fintype D] [DecidableEq D]
    (A B : Matrix D D ℂ) (ha : isUnitary A) (hb : isUnitary B) :
    isUnitary (A * B) := by
  constructor
  · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A.conjTranspose, ha.1, Matrix.one_mul, hb.1]
  · simp only [Matrix.conjTranspose_mul]
    rw [Matrix.mul_assoc A B, ← Matrix.mul_assoc B, hb.2,
      Matrix.one_mul, ha.2]

lemma adjoint_unitary {D : Type} [Fintype D] [DecidableEq D]
    (A : Matrix D D ℂ) (h : isUnitary A) : isUnitary A.conjTranspose := by
  simpa only [isUnitary, Matrix.conjTranspose_conjTranspose] using And.intro h.2 h.1

lemma fold_unitary (i : O) (l : List (E × Bool))
    (U : Matrix (C × Ancilla i) (C × Ancilla i) ℂ) (h : isUnitary U) :
    isUnitary (l.foldl (fun U t => gate i t * U) U) := by
  induction l generalizing U with
  | nil => exact h
  | cons t l ih => exact ih _ (mul_unitary _ _ (gates_unitary_all i t) h)

lemma coherent_unitary (basis : Bases) (h : validBasis basis) (i : O) :
    isUnitary (coherent basis i) := by
  have hl := lift_unitary i (basis i) (h.1 i)
  have hc : isUnitary (circuit i) := fold_unitary i (controls i) 1 (by constructor <;> simp)
  exact mul_unitary _ _ (mul_unitary _ _ (adjoint_unitary _ hl) hc) hl

lemma lift_initial (basis : Bases) (h : validBasis basis) (i : O) :
    liftBasis i (basis i) * initialEmbedding i = prepare i := by
  ext ⟨c,s⟩ d
  simp [liftBasis, initialEmbedding, prepare, Matrix.mul_apply,
    Fintype.sum_prod_type, ite_mul, mul_ite, h.2.1]

lemma read_zero (i : O) : read i (zero i) = (initialEmbedding i).conjTranspose := by
  ext c ⟨d,s⟩
  simp [read, initialEmbedding, Matrix.conjTranspose_apply]

lemma fine_zero (basis : Bases) (h : validBasis basis) (i : O) :
    fine basis i (zero i) = outputChecks i := by
  have hp := lift_initial basis h i
  have ha := accepted_of_flux_membership accepted_flux accepted_membership i
  calc
    _ = (liftBasis i (basis i) * initialEmbedding i).conjTranspose *
        (circuit i * (liftBasis i (basis i) * initialEmbedding i)) := by
      simp only [fine, coherent, read_zero, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = accepted i := by rw [hp]; rfl
    _ = outputChecks i := ha

lemma fine_complete (basis : Bases) (h : validBasis basis) (i : O) :
    (∑ s : Ancilla i, (fine basis i s).conjTranspose * fine basis i s) = 1 :=
by
  have hr : FineReadout.read (D := C) = read i := by
    funext s out inp
    simp only [FineReadout.read, read, LocalChecks13.ite_decider]
  have hh := FineReadout.complete (coherent basis i) (initialEmbedding i)
    (by simpa only [FineReadout.mm, LocalChecks13.one_decider] using
      (coherent_unitary basis h i).1)
    (by simpa only [FineReadout.mm, LocalChecks13.one_decider] using initial_isometry i)
  simp only [FineReadout.mm, hr] at hh
  simpa only [fine, LocalChecks13.mul_fintype, LocalChecks13.univ_fintype,
    LocalChecks13.one_decider] using hh

lemma counted_zero (basis : Bases) (h : validBasis basis) : counted basis zero = P := by
  have he : (fun i => fine basis i (zero i)) = outputChecks := funext (fine_zero basis h)
  change (order.foldl (fun U i => fine basis i (zero i) * U) 1) = P
  simp only [fine_zero basis h]
  exact jointCheck_eq

lemma joint_zero : joint (fun _ => 0) = P := by
  have he : (fun i : O => if (0 : Fin 2) = 0 then outputChecks i else 1 - outputChecks i) =
      outputChecks := by funext i; exact if_pos rfl
  change order.foldl (fun U i => (if (0 : Fin 2) = 0 then outputChecks i else 1-outputChecks i) * U) 1 = P
  rw [show (fun U i => (if (0 : Fin 2) = 0 then outputChecks i else 1-outputChecks i) * U) =
      (fun U i => outputChecks i * U) by simp only [ite_true]]
  exact jointCheck_eq
/- Every output index occurs exactly once. Reindexing retains the chronological
order; no commutativity is required of the rejected fine Kraus operators. -/
def orderEquiv : Fin order.length ≃ O :=
  List.Nodup.getEquivOfForallMemList order
    (by exact Finset.nodup_toList _) (by intro i; simp [order])

lemma ordered_eq {A : O → Type*}
    (K : (i : O) → A i → Operator) (κ : (i : O) → A i) :
    SequentialInstrument.ordered (fun j => K (orderEquiv j))
      (fun j => κ (orderEquiv j)) =
      order.foldl (fun U i => K i (κ i) * U) 1 := by
  rw [SequentialInstrument.ordered]
  have he : List.ofFn (fun j => K (orderEquiv j) (κ (orderEquiv j))) =
      order.map (fun i => K i (κ i)) := by
    change List.ofFn (fun j => K (order.get j) (κ (order.get j))) = _
    exact List.ofFn_getElem_eq_map order (fun i => K i (κ i))
  rw [he]
  rw [← List.foldl_map (f := fun i => K i (κ i)) (g := fun U X : Operator => X * U)]
  simpa only [Matrix.mul_one, CompleteInstrument13.prod_fintype_decider] using
    (SequentialInstrument.foldl_reverse_prod (order.map (fun i => K i (κ i)))
      (1 : Operator)).symm

lemma record_complete {A : O → Type*} [∀ i, Fintype (A i)]
    (K : (i : O) → A i → Operator)
    (h : ∀ i, ∑ a : A i, (K i a).conjTranspose * K i a = 1) :
    (∑ κ : (i : O) → A i,
      (order.foldl (fun U i => K i (κ i) * U) 1).conjTranspose *
        order.foldl (fun U i => K i (κ i) * U) 1) = 1 := by
  let e := Equiv.piCongrLeft A orderEquiv
  calc
    _ = ∑ r : (j : Fin order.length) → A (orderEquiv j),
        (SequentialInstrument.ordered (fun j => K (orderEquiv j)) r).conjTranspose *
          SequentialInstrument.ordered (fun j => K (orderEquiv j)) r := by
      apply Fintype.sum_equiv e.symm
      intro κ
      have hr : e.symm κ = (fun j => κ (orderEquiv j)) := by
        funext j
        exact Equiv.piCongrLeft_symm_apply A orderEquiv κ j
      rw [hr, ordered_eq]
    _ = 1 := by
      have ht := SequentialInstrument.complete (D := C) order.length
        (fun j => A (orderEquiv j)) (fun j => K (orderEquiv j))
        (fun j => by simpa only [LocalChecks13.one_decider] using h (orderEquiv j))
      simpa only [LocalChecks13.one_decider] using ht

lemma counted_complete (basis : Bases) (h : validBasis basis) :
    (∑ κ : FineRecord, (counted basis κ).conjTranspose * counted basis κ) = 1 :=
  record_complete (fine basis) (fine_complete basis h)

/- The binary product is reindexed along the reversed chronological order,
then the registered seq_effect_complete is applied. Its fixed checkOrder
is never identified with the endpoint's Finset.toList order. -/
def reverseOrderEquiv : Fin order.reverse.length ≃ O :=
  List.Nodup.getEquivOfForallMemList order.reverse
    (by apply List.nodup_reverse.mpr; exact Finset.nodup_toList _) (by intro i; simp [order])

lemma joint_seq (κ : BinaryRecord) :
    CompleteInstrument13.seq (fun j => outputChecks (reverseOrderEquiv j))
      (fun j => κ (reverseOrderEquiv j)) = joint κ := by
  unfold CompleteInstrument13.seq
  have he : List.ofFn (fun j => CompleteInstrument13.bit (outputChecks (reverseOrderEquiv j))
      (κ (reverseOrderEquiv j))) =
      order.reverse.map (fun i => CompleteInstrument13.bit (outputChecks i) (κ i)) := by
    exact List.ofFn_getElem_eq_map order.reverse
      (fun i => CompleteInstrument13.bit (outputChecks i) (κ i))
  rw [he, List.map_reverse]
  have hh := SequentialInstrument.foldl_reverse_prod
    (order.map (fun i => CompleteInstrument13.bit (outputChecks i) (κ i))) (1 : Operator)
  rw [List.foldl_map] at hh
  simpa only [Matrix.mul_one, CompleteInstrument13.bit, joint,
    CompleteInstrument13.prod_fintype_decider, LocalChecks13.one_decider] using hh.symm

lemma joint_complete : (∑ κ : BinaryRecord, (joint κ).conjTranspose * joint κ) = 1 := by
  let e := Equiv.piCongrLeft (fun _ : O => Fin 2) reverseOrderEquiv
  calc
    _ = ∑ r : Fin order.reverse.length → Fin 2,
        (CompleteInstrument13.seq (fun j => outputChecks (reverseOrderEquiv j)) r).conjTranspose *
          CompleteInstrument13.seq (fun j => outputChecks (reverseOrderEquiv j)) r := by
      apply Fintype.sum_equiv e.symm
      intro κ
      have hr : e.symm κ = (fun j => κ (reverseOrderEquiv j)) := by
        funext j
        exact Equiv.piCongrLeft_symm_apply (fun _ : O => Fin 2) reverseOrderEquiv κ j
      rw [hr, joint_seq]
    _ = 1 := by
      apply CompleteInstrument13.seq_effect_complete
      · intro j
        rw [checks_supplier]
        exact LocalChecks13.output_selfAdjoint _
      · intro j
        rw [checks_supplier]
        exact LocalChecks13.output_idempotent _
/- Value-preserving adapters from the literal coefficient definitions to the
checked local subgroup support. All incoming as well as outgoing edges occur. -/
lemma action_eq : LCE63.action = VertexOrbits13.A := by
  funext v s c e
  rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;> rfl

lemma subgroupLift_eq (L : Subgroup G) (B : Matrix L L ℂ) :
    subgroupLift L B = SubgroupLuders.lift L B := by
  ext ⟨c,s⟩ ⟨d,t⟩
  simp [subgroupLift, SubgroupLuders.lift, Matrix.kronecker,
    Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma controlledGauge_eq (L : Subgroup G) (v : V) :
    controlledGauge L v = SubgroupLuders.controlled L v := by
  ext ⟨c,s⟩ ⟨d,t⟩
  simp [controlledGauge, SubgroupLuders.controlled, TriangleFlux.graph,
    SubgroupLuders.controlEquiv, Prod.ext_iff, action_eq, and_comm]

lemma subgroupInitialize_eq (L : Subgroup G) :
    subgroupInitialize L = SubgroupLuders.initial L := rfl

lemma subgroupAverage_eq (L : Subgroup G) (v : V) :
    subgroupAverage L v = SubgroupLuders.average L v := by
  ext out inp
  simp only [subgroupAverage, SubgroupLuders.average, action_eq,
    LocalChecks13.univ_fintype]

lemma subgroupCoherent_eq (L : Subgroup G) (B : Matrix L L ℂ) (v : V) :
    subgroupCoherent L B v = SubgroupLuders.coherent L B v := by
  simp only [subgroupCoherent, subgroupLift_eq, controlledGauge_eq, SubgroupLuders.coherent]

lemma subgroupZeroProjector_eq (L : Subgroup G) :
    subgroupZeroProjector L = SubgroupLuders.initial L *
      (SubgroupLuders.initial L).conjTranspose := by
  ext ⟨c,s⟩ ⟨d,t⟩
  simp [subgroupZeroProjector, SubgroupLuders.initial, TriangleFlux.graph,
    subgroupZero, SubgroupLuders.zero, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Prod.ext_iff, ite_mul, mul_ite, ite_and, eq_comm]
  split_ifs <;> simp_all

lemma subgroup_basis_exists (L : Subgroup G) :
    ∃ B : Matrix L L ℂ, validSubgroupBasis L B :=
  SubgroupLuders.uniform_basis_exists L

lemma subgroup_unitary (L : Subgroup G) (B : Matrix L L ℂ)
    (h : validSubgroupBasis L B) (v : V) : isUnitary (subgroupCoherent L B v) := by
  rw [subgroupCoherent_eq]
  exact SubgroupLuders.coherent_unitary L B h.1 v

lemma subgroup_binary (L : Subgroup G) (B : Matrix L L ℂ)
    (h : validSubgroupBasis L B) (v : V) (b : Fin 2) :
    (subgroupCoherent L B v).conjTranspose *
      (if b = 0 then subgroupZeroProjector L else 1 - subgroupZeroProjector L) *
      subgroupCoherent L B v * subgroupInitialize L =
    subgroupInitialize L * (if b = 0 then subgroupAverage L v else 1 - subgroupAverage L v) := by
  simp only [subgroupCoherent_eq, subgroupZeroProjector_eq, subgroupInitialize_eq,
    subgroupAverage_eq]
  exact SubgroupLuders.binary_no_leakage L B h.1 h.2 v b

lemma flagInitialize_eq (L : Subgroup G) :
    flagInitialize L = FlagUncompute.initial (subgroupInitialize L) := by
  ext ⟨⟨c,s⟩,b⟩ d
  simp [flagInitialize, FlagUncompute.initial, subgroupInitialize, Prod.ext_iff, ite_and]
  split_ifs <;> simp_all

lemma flagProjector_eq (L : Subgroup G) (b : Fin 2) :
    FlagUncompute.projector (fun d : C × L => d.2 = subgroupZero L) b =
      if b = 0 then subgroupZeroProjector L else 1 - subgroupZeroProjector L := by
  ext out inp
  fin_cases b <;> by_cases he : out = inp
  all_goals first
    | subst out
      by_cases hz : inp.2 = subgroupZero L <;>
        simp [FlagUncompute.projector, subgroupZeroProjector, Matrix.one_apply, hz]
    | simp [FlagUncompute.projector, subgroupZeroProjector, Matrix.one_apply, he]

lemma flagRead_eq (L : Subgroup G) (b : Fin 2) :
    flagRead L b = FlagUncompute.read (D := C × L) b := by
  funext out inp
  simp only [flagRead, FlagUncompute.read, LocalChecks13.ite_decider]

lemma liftFlag_eq (L : Subgroup G) (U : Matrix (C × L) (C × L) ℂ) :
    liftFlag L U = FlagUncompute.lift U := by
  funext out inp
  simp only [liftFlag, FlagUncompute.lift, LocalChecks13.ite_decider]

lemma copyIndicator_eq (L : Subgroup G) :
    copyIndicator L = FlagUncompute.copy (fun d : C × L => d.2 = subgroupZero L) := by
  funext out inp
  simp only [copyIndicator, FlagUncompute.copy, LocalChecks13.ite_decider]

lemma flagCircuit_eq (L : Subgroup G) (U : Matrix (C × L) (C × L) ℂ) (b : Fin 2) :
    flagRead L b * ((liftFlag L U).conjTranspose * copyIndicator L * liftFlag L U) *
      flagInitialize L = U.conjTranspose *
        (if b = 0 then subgroupZeroProjector L else 1 - subgroupZeroProjector L) *
        U * subgroupInitialize L := by
  rw [flagRead_eq, liftFlag_eq, copyIndicator_eq, flagInitialize_eq]
  have hh := FlagUncompute.flag_kraus (fun d : C × L => d.2 = subgroupZero L)
    U (subgroupInitialize L) b
  rw [flagProjector_eq] at hh
  simpa only [FlagUncompute.mm, LocalChecks13.mul_fintype,
    LocalChecks13.one_decider] using hh

lemma binaryOutcome_eq (L : Subgroup G) (B : Matrix L L ℂ) (v : V) (b : Fin 2) :
    binaryOutcome L B v b =
    (subgroupCoherent L B v).conjTranspose *
      (if b = 0 then subgroupZeroProjector L else 1 - subgroupZeroProjector L) *
      subgroupCoherent L B v * subgroupInitialize L :=
  flagCircuit_eq L (subgroupCoherent L B v) b

lemma proved : conclusion := by
  constructor
  · exact ⟨basis_exists, fun basis h =>
      ⟨counted_zero basis h, joint_zero, counted_complete basis h, joint_complete⟩⟩
  · intro L
    refine ⟨subgroup_basis_exists L, ?_⟩
    intro B h v
    refine ⟨subgroup_unitary L B h v, subgroup_binary L B h v, ?_⟩
    intro b
    rw [binaryOutcome_eq]
    exact subgroup_binary L B h v b

end
end BLD

/- Internal local connection, generalizing the already checked BLD record
adapter to the ACTUAL supplied dependent alphabet. No finite configuration
universe is expanded and no equality with LCE63.Ancilla is required.
This is chronological completeness, conditional on each actual local effect
sum; it does not discharge the physical circuit or all-pass premises. -/
namespace NativeRecord
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D O : Type*} [Fintype D]

def enumeration (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l) :
    Fin l.length ≃ O := List.Nodup.getEquivOfForallMemList l hn hc

lemma ordered_eq (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l)
    {A : O → Type*} (K : (i : O) → A i → Matrix D D ℂ)
    (κ : (i : O) → A i) :
    SequentialInstrument.ordered (fun j => K (enumeration l hn hc j))
      (fun j => κ (enumeration l hn hc j)) =
      l.foldl (fun U i => K i (κ i) * U) 1 := by
  rw [SequentialInstrument.ordered]
  have he : List.ofFn (fun j => K (enumeration l hn hc j)
      (κ (enumeration l hn hc j))) = l.map (fun i => K i (κ i)) := by
    change List.ofFn (fun j => K (l.get j) (κ (l.get j))) = _
    exact List.ofFn_getElem_eq_map l (fun i => K i (κ i))
  rw [he]
  rw [← List.foldl_map (f := fun i => K i (κ i))
    (g := fun U X : Matrix D D ℂ => X * U)]
  simpa only [Matrix.mul_one, CompleteInstrument13.prod_fintype_decider] using
    (SequentialInstrument.foldl_reverse_prod (l.map (fun i => K i (κ i)))
      (1 : Matrix D D ℂ)).symm

lemma complete [Fintype O] (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l)
    {A : O → Type*} [∀ i, Fintype (A i)]
    (K : (i : O) → A i → Matrix D D ℂ)
    (h : ∀ i, ∑ a : A i, (K i a).conjTranspose * K i a = 1) :
    (∑ κ : (i : O) → A i,
      (l.foldl (fun U i => K i (κ i) * U) 1).conjTranspose *
        l.foldl (fun U i => K i (κ i) * U) 1) = 1 := by
  let e := Equiv.piCongrLeft A (enumeration l hn hc)
  calc
    _ = ∑ r : (j : Fin l.length) → A (enumeration l hn hc j),
        (SequentialInstrument.ordered (fun j => K (enumeration l hn hc j)) r).conjTranspose *
          SequentialInstrument.ordered (fun j => K (enumeration l hn hc j)) r := by
      apply Fintype.sum_equiv e.symm
      intro κ
      have hr : e.symm κ = (fun j => κ (enumeration l hn hc j)) := by
        funext j
        exact Equiv.piCongrLeft_symm_apply A (enumeration l hn hc) κ j
      rw [hr, ordered_eq]
    _ = 1 := by
      have ht := SequentialInstrument.complete (D := D) l.length
        (fun j => A (enumeration l hn hc j)) (fun j => K (enumeration l hn hc j))
        (fun j => by simpa only [LocalChecks13.one_decider] using h (enumeration l hn hc j))
      simpa only [LocalChecks13.one_decider] using ht

end
end NativeRecord

/- Ordinary local algebra for the native dependent-alphabet connector.
The definitions take their actual finite data and alphabet as parameters.
The unitary gates and uniform column remain physical obligations, and are
never assumptions appended to the article theorem. The accepted sandwich
uses the chronological circuit exactly; no rejected factors are commuted. -/
namespace NativeFine
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D A T : Type} [Fintype D] [Fintype A]

def initial (z : A) : Matrix (D × A) D ℂ :=
  fun out inp => if out = (inp,z) then 1 else 0

def lift (B : Matrix A A ℂ) : Matrix (D × A) (D × A) ℂ :=
  fun out inp => if out.1 = inp.1 then B out.2 inp.2 else 0

def prepared (u : A → ℂ) : Matrix (D × A) D ℂ :=
  fun out inp => if out.1 = inp then u out.2 else 0

def coherent (B : Matrix A A ℂ) (U : Matrix (D × A) (D × A) ℂ) :
    Matrix (D × A) (D × A) ℂ := (lift (D := D) B).conjTranspose * U * lift (D := D) B

def fine (z : A) (B : Matrix A A ℂ) (U : Matrix (D × A) (D × A) ℂ)
    (s : A) : Matrix D D ℂ :=
  FineReadout.read (D := D) s * coherent B U * initial (D := D) z

lemma initial_isometry (z : A) :
    (initial (D := D) z).conjTranspose * initial (D := D) z = 1 := by
  ext out inp
  simp [initial, Matrix.mul_apply, Matrix.conjTranspose_apply,
    ite_mul, mul_ite, Matrix.one_apply, eq_comm]

lemma lift_eq (B : Matrix A A ℂ) :
    lift (D := D) B = Matrix.kronecker (1 : Matrix D D ℂ) B := by
  ext ⟨c,s⟩ ⟨d,t⟩
  simp [lift, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma lift_unitary (B : Matrix A A ℂ) (hB : BLD.isUnitary B) :
    BLD.isUnitary (lift (D := D) B) := by
  simp only [BLD.isUnitary] at hB ⊢
  simp only [lift_eq, Matrix.kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    hB.1, hB.2, Matrix.one_kronecker_one, and_self]

lemma fold_unitary (gate : T → Matrix (D × A) (D × A) ℂ)
    (l : List T) (hg : ∀ t ∈ l, BLD.isUnitary (gate t))
    (U : Matrix (D × A) (D × A) ℂ) (hU : BLD.isUnitary U) :
    BLD.isUnitary (l.foldl (fun U t => gate t * U) U) := by
  induction l generalizing U with
  | nil => exact hU
  | cons t l ih =>
    apply ih (fun s hs => hg s (List.mem_cons_of_mem t hs))
    exact BLD.mul_unitary _ _ (hg t (List.mem_cons_self)) hU

lemma coherent_unitary (B : Matrix A A ℂ) (U : Matrix (D × A) (D × A) ℂ)
    (hB : BLD.isUnitary B) (hU : BLD.isUnitary U) :
    BLD.isUnitary (coherent B U) := by
  have hl := lift_unitary (D := D) B hB
  exact BLD.mul_unitary _ _
    (BLD.mul_unitary _ _ (BLD.adjoint_unitary _ hl) hU) hl

lemma lift_initial (z : A) (B : Matrix A A ℂ) (u : A → ℂ)
    (hcol : ∀ s, B s z = u s) :
    lift (D := D) B * initial (D := D) z = prepared (D := D) u := by
  ext ⟨c,s⟩ d
  simp [lift, initial, prepared, Matrix.mul_apply,
    Fintype.sum_prod_type, ite_mul, mul_ite, hcol]

lemma read_zero (z : A) :
    FineReadout.read (D := D) z = (initial (D := D) z).conjTranspose := by
  ext c ⟨d,s⟩
  simp [FineReadout.read, initial, Matrix.conjTranspose_apply]

lemma fine_zero (z : A) (B : Matrix A A ℂ) (U : Matrix (D × A) (D × A) ℂ)
    (u : A → ℂ) (hcol : ∀ s, B s z = u s) :
    fine z B U z = (prepared (D := D) u).conjTranspose * (U * prepared (D := D) u) := by
  have hp := lift_initial (D := D) z B u hcol
  calc
    _ = (lift (D := D) B * initial (D := D) z).conjTranspose *
        (U * (lift (D := D) B * initial (D := D) z)) := by
      simp only [fine, coherent, read_zero, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hp]

lemma complete (z : A) (B : Matrix A A ℂ) (U : Matrix (D × A) (D × A) ℂ)
    (hB : BLD.isUnitary B) (hU : BLD.isUnitary U) :
    (∑ s : A, (fine z B U s).conjTranspose * fine z B U s) = 1 := by
  exact FineReadout.complete (coherent B U) (initial (D := D) z)
    (coherent_unitary B U hB hU).1 (initial_isometry z)

end
end NativeFine

/- The same enumeration and chronological fold adapter is used for fine and
binary records. These conditional generic connectors are internal proof
code, not added hypotheses or independent plan items. Native integration
must supply the actual physical gates and projectors from registered proofs. -/
namespace NativeSequence
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D O T : Type} [Fintype D] [Fintype O]

lemma fine_complete {A : O → Type} [∀ i, Fintype (A i)]
    (zero : (i : O) → A i) (basis : (i : O) → Matrix (A i) (A i) ℂ)
    (gate : (i : O) → T → Matrix (D × A i) (D × A i) ℂ)
    (controls : O → List T)
    (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l)
    (hB : ∀ i, BLD.isUnitary (basis i))
    (hg : ∀ i t, t ∈ controls i → BLD.isUnitary (gate i t)) :
    let K := fun (i : O) (s : A i) => NativeFine.fine (zero i) (basis i)
      ((controls i).foldl (fun U t => gate i t * U) 1) s
    (∑ κ : (i : O) → A i,
      (l.foldl (fun U i => K i (κ i) * U) 1).conjTranspose *
        l.foldl (fun U i => K i (κ i) * U) 1) = (1 : Matrix D D ℂ) := by
  dsimp only
  apply NativeRecord.complete l hn hc
  intro i
  apply NativeFine.complete (zero i) (basis i) _ (hB i)
  apply NativeFine.fold_unitary (gate i) (controls i) (hg i) 1
  constructor <;> simp

lemma fine_zero {A : O → Type} [∀ i, Fintype (A i)]
    (zero : (i : O) → A i) (basis : (i : O) → Matrix (A i) (A i) ℂ)
    (U : (i : O) → Matrix (D × A i) (D × A i) ℂ)
    (u : (i : O) → A i → ℂ) (hcol : ∀ i s, basis i s (zero i) = u i s)
    (l : List O) :
    l.foldl (fun W i => NativeFine.fine (zero i) (basis i) (U i) (zero i) * W) 1 =
    l.foldl (fun W i =>
      (NativeFine.prepared (D := D) (u i)).conjTranspose *
        (U i * NativeFine.prepared (D := D) (u i)) * W) 1 := by
  have he : (fun W i => NativeFine.fine (zero i) (basis i) (U i) (zero i) * W) =
      (fun (W : Matrix D D ℂ) i =>
        (NativeFine.prepared (D := D) (u i)).conjTranspose *
          (U i * NativeFine.prepared (D := D) (u i)) * W) := by
    funext W i
    rw [NativeFine.fine_zero (zero i) (basis i) (U i) (u i) (hcol i)]
  rw [he]

lemma binary_complete (checks : O → Matrix D D ℂ)
    (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l)
    (hsa : ∀ i, (checks i).conjTranspose = checks i)
    (hid : ∀ i, checks i * checks i = checks i) :
    let K := fun i (b : Fin 2) => if b = 0 then checks i else 1 - checks i
    (∑ κ : O → Fin 2,
      (l.foldl (fun U i => K i (κ i) * U) 1).conjTranspose *
        l.foldl (fun U i => K i (κ i) * U) 1) = (1 : Matrix D D ℂ) := by
  dsimp only
  apply NativeRecord.complete (D := D) (A := fun _ : O => Fin 2) l hn hc
    (fun i (b : Fin 2) => if b = 0 then checks i else 1 - checks i)
  intro i
  simpa only [CompleteInstrument13.bit, LocalChecks13.one_decider] using
    CompleteInstrument13.bit_effect_sum (checks i) (hsa i) (hid i)

end
end NativeSequence


namespace NativeSequence
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D O T : Type} [Fintype D] [Fintype O]

/-- Opaque counted-family adapter: the full sequence proof is reused verbatim.
Only the pointwise chronological fold is converted before entering the full sum. -/
lemma fine_complete_counted {A : O → Type} [∀ i, Fintype (A i)]
    (zero : (i : O) → A i) (basis : (i : O) → Matrix (A i) (A i) Complex)
    (gate : (i : O) → T → Matrix (D × A i) (D × A i) Complex)
    (controls : O → List T) (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l)
    (W : ((i : O) → A i) → Matrix D D Complex)
    (hB : ∀ i, BLD.isUnitary (basis i))
    (hg : ∀ i t, t ∈ controls i → BLD.isUnitary (gate i t))
    (hW : ∀ κ, W κ = l.foldl (fun U i =>
      NativeFine.fine (zero i) (basis i)
        ((controls i).foldl (fun U t => gate i t * U) 1) (κ i) * U) 1) :
    (∑ κ : (i : O) → A i, (W κ).conjTranspose * W κ) = (1 : Matrix D D Complex) := by
  have h := fine_complete zero basis gate controls l hn hc hB hg
  simpa only [hW] using h
end
end NativeSequence


set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/- Provenance and elaboration decomposition:
 Same-project source supplier Proofs.LocalCheckExtractionAndResourceCount,
 SHA256 8cffc16d401f7b414c4dc267da4f211f5a5266fba56a6eb4d725218d12a6fef6;
 loaded olean SHA256 75ac0b2dc8a5efbd7c333941b916dbc517c1770a3fb97f69ef0c22e17260956a.
 Supplied CombinedSupport.lean SHA256
 56828e9e41b1e4977225b460165c8a61e78a43b8919d040ce8456065dda2a460.
 Lean v4.36.0-rc2; Mathlib 048fffa1dbcd080d3058fab41d8c188168595c22,
 Apache-2.0. No blanket license for project sources is asserted.
 The native supplier's alphabet is transported to the actual reviewed alphabet
 on the supplier side only. Per-check coordinate matches and pointwise counted
 folds precede the opaque full-sum connector. The final controlled congruence
 and subsingleton instance repair follows the native export's verified closing
 method. Physical configurations and entire record universes remain symbolic.
 No numbered Alphabeta steps are available; English source is the unnumbered
 local-extraction proof in trusted-verifier.tex lines 39-66.
 Native fine-family integration only. The entire reviewed dependent Ancilla family
 is retained. English: trusted-verifier.tex lines 39–66 (unnumbered).
 Reuses supplied NativeFine/NativeSequence and the compiled native gate theorem;
 no additional physical hypothesis, rejected-factor commutation or endpoint change. -/
theorem native_fine_complete :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
let B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
let avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
let membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
let outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let J : V → Finset G := fun v => if v.2 = 2 then H else Finset.univ
let alphabet : O → Finset G := fun i =>
  match i with
  | Sum.inl (Sum.inl _) => Finset.univ
  | Sum.inl (Sum.inr v) => J v
  | Sum.inr _ => H
let Ancilla : O → Type := fun i => {s : G // s ∈ alphabet i}
let amplitude : (i : O) → Ancilla i → Complex := fun i s =>
  match i with
  | Sum.inl (Sum.inr v) =>
    Complex.ofReal ((Real.sqrt (Finset.card (J v) : Real))⁻¹)
  | _ => if Subtype.val s = 1 then 1 else 0
let fluxEdges : F → List (E × Bool) := fun p =>
  let y := p.2
  if p.1 = 0 then
    [(Sum.inl (0, Fin.castSucc y), false),
     (Sum.inr (0, y), false),
     (Sum.inl (0, Fin.succ y), true)]
  else if p.1 = 1 then
    [(Sum.inl (1, Fin.castSucc y), false),
     (Sum.inr (1, y), false),
     (Sum.inl (1, Fin.succ y), true),
     (Sum.inr (0, y), true)]
  else
    [(Sum.inl (2, Fin.castSucc y), false),
     (Sum.inl (2, Fin.succ y), true),
     (Sum.inr (1, y), true)]
let vertexEdges : V → List (E × Bool) := fun v =>
  [(Sum.inl (Fin.castSucc v.1, v.2), false),
   (Sum.inl (Fin.succ v.1, v.2), true)] ++
  (if v.2 = 0 then [(Sum.inr (v.1, 0), true)]
   else if v.2 = 1 then
     [(Sum.inr (v.1, 0), false), (Sum.inr (v.1, 1), true)]
   else [(Sum.inr (v.1, 1), false)])
let controls : O → List (E × Bool) := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => fluxEdges p
  | Sum.inl (Sum.inr v) => vertexEdges v
  | Sum.inr x => [(Sum.inl (x, 2), false)]
let gate : (i : O) → E × Bool →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i t out inp =>
  match i with
  | Sum.inl (Sum.inl _) =>
    if out.1 = inp.1 ∧ Subtype.val out.2 = Subtype.val inp.2 *
        (if t.2 then (inp.1 t.1)⁻¹ else inp.1 t.1) then 1 else 0
  | Sum.inl (Sum.inr _) =>
    if out.2 = inp.2 ∧ out.1 = Function.update inp.1 t.1
        (if t.2 then Subtype.val inp.2 * inp.1 t.1
         else inp.1 t.1 * (Subtype.val inp.2)⁻¹) then 1 else 0
  | Sum.inr _ =>
    if out.1 = inp.1 ∧ Subtype.val out.2 =
        Subtype.val inp.2 * (if inp.1 t.1 ∈ H then 1 else a) then 1 else 0
let circuit : (i : O) → Matrix (C × Ancilla i) (C × Ancilla i) Complex :=
  fun i => List.foldl (fun U t => gate i t * U) 1 (controls i)
let zero : (i : O) → Ancilla i := fun i =>
  ⟨1, by cases i with
    | inl j => cases j with
      | inl p => exact Finset.mem_univ 1
      | inr v =>
        change (1 : G) ∈ (if v.2 = 2 then H else Finset.univ)
        split
        · simp [H]
        · exact Finset.mem_univ 1
    | inr x => simp [alphabet, H]⟩
let Operator := Matrix C C Complex
let isUnitary : {n : Type} → [Fintype n] → [DecidableEq n] →
    Matrix n n Complex → Prop := fun U =>
  Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
let Bases := (i : O) → Matrix (Ancilla i) (Ancilla i) Complex
let validBasis : Bases → Prop := fun basis =>
  (∀ i : O, isUnitary (basis i)) ∧
  (∀ (i : O) (s : Ancilla i), basis i s (zero i) = amplitude i s) ∧
  (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
  (∀ x : Fin 3, basis (Sum.inr x) = 1)
let initialEmbedding : (i : O) → Matrix (C × Ancilla i) C Complex :=
  fun i out inp => if out = (inp, zero i) then 1 else 0
let read : (i : O) → Ancilla i → Matrix C (C × Ancilla i) Complex :=
  fun i s out inp => if inp = (out, s) then 1 else 0
let liftBasis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
let coherent : Bases → (i : O) →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun basis i =>
  Matrix.conjTranspose (liftBasis i (basis i)) * circuit i * liftBasis i (basis i)
let fine : Bases → (i : O) → Ancilla i → Operator := fun basis i s =>
  read i s * coherent basis i * initialEmbedding i
let order : List O := Finset.toList Finset.univ
let FineRecord := (i : O) → Ancilla i
let counted : Bases → FineRecord → Operator := fun basis κ =>
  List.foldl (fun U i => fine basis i (κ i) * U) 1 order
∀ basis : Bases, validBasis basis →
 (Finset.sum Finset.univ (fun κ : FineRecord =>
   Matrix.conjTranspose (counted basis κ) * counted basis κ) = (1 : Operator)) := by
  intro G a H M V Q E C F I O z src tgt action word B avg membership outputChecks mixedTuples VM J alphabet Ancilla amplitude fluxEdges vertexEdges controls gate circuit zero Operator isUnitary Bases validBasis initialEmbedding read liftBasis coherent fine order FineRecord counted
  intro basis hb
  have hgate : ∀ i t, t ∈ controls i → BLD.isUnitary (gate i t) := by
    have hs := LocalCheckExtractionAndResourceCount
    extract_lets s_z s_src s_tgt s_action s_word s_B s_avg s_output s_VM
      s_alphabet s_Ancilla s_amp s_flux s_controls s_gate s_circuit s_prepare
      s_accepted s_allpass s_joint s_isU s_R s_coset s_binary s_cosetc s_Readout
      s_preReadouts s_preCorrections s_terminal s_parallel at hs
    have halpha : s_alphabet = alphabet := by
      funext i
      rcases i with ((p | v) | x) <;>
        simp only [s_alphabet, alphabet, LocalChecks13.univ_fintype]
    subst s_alphabet
    obtain ⟨b, hu, hc, hf, hm, hg, hrest⟩ := hs.1
    have hcontrols : s_controls = controls := by
      funext i
      rcases i with ((p | v) | x) <;>
        simp only [s_controls, controls, s_flux, fluxEdges, LocalChecks13.ite_decider]
    have hkernel : s_gate = gate := by
      funext i t out inp
      rcases i with ((p | v) | x) <;>
        simp only [s_gate, gate, LocalChecks13.ite_decider]
    intro i t ht
    simpa only [hkernel, s_isU, BLD.isUnitary, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider] using hg i t (by simpa only [hcontrols] using ht)
  have hbU : ∀ i, BLD.isUnitary (basis i) := by
    intro i
    simpa only [BLD.isUnitary, isUnitary, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider] using hb.1 i
  have hn : order.Nodup := Finset.nodup_toList _
  have hcov : ∀ i : O, i ∈ order := by
    intro i
    exact Finset.mem_toList.mpr (Finset.mem_univ i)
  have hinitial : ∀ i, initialEmbedding i = NativeFine.initial (D := C) (zero i) := by
    intro i
    ext out inp
    simp only [initialEmbedding, NativeFine.initial, LocalChecks13.ite_decider]
  have hread : ∀ i s, read i s = FineReadout.read (D := C) s := by
    intro i s
    ext out inp
    simp only [read, FineReadout.read, LocalChecks13.ite_decider]
  have hlift : ∀ i (B : Matrix (Ancilla i) (Ancilla i) Complex),
      liftBasis i B = NativeFine.lift (D := C) B := by
    intro i B
    ext out inp
    simp only [liftBasis, NativeFine.lift, LocalChecks13.ite_decider]
  have hcoherent : ∀ i, coherent basis i = NativeFine.coherent (basis i)
      ((controls i).foldl (fun U t => gate i t * U) 1) := by
    intro i
    simp only [coherent, NativeFine.coherent, circuit, hlift,
      LocalChecks13.mul_fintype, LocalChecks13.one_decider]
  have hfine : ∀ i s, fine basis i s =
      NativeFine.fine (zero i) (basis i)
        ((controls i).foldl (fun U t => gate i t * U) 1) s := by
    intro i s
    simp only [fine, hread, hcoherent, hinitial, NativeFine.fine,
      LocalChecks13.mul_fintype, LocalChecks13.one_decider]
  have h := NativeSequence.fine_complete_counted (D := C) (A := Ancilla)
    zero basis gate controls order hn hcov (counted basis)
    (fun i => by simpa only [BLD.isUnitary, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider] using hbU i)
    (fun i t ht => by simpa only [BLD.isUnitary, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider] using hgate i t ht)
    (fun κ => by
      simp only [counted, hfine, LocalChecks13.mul_fintype,
        LocalChecks13.one_decider]
      all_goals repeat' first
        | exact Subsingleton.elim _ _
        | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
        | rfl)
  simp only [LocalChecks13.mul_fintype, LocalChecks13.one_decider,
    LocalChecks13.univ_fintype] at h ⊢
  refine Eq.mp ?_ h
  repeat' first
    | exact Subsingleton.elim _ _
    | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
    | rfl

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
/- Exact-prefix integration. The all-pass and binary closed statements and
proofs below are copied from the checked native helper artifacts, using the
same checked CombinedSupport. No circuit proof is reconstructed here. -/
 theorem native_basis_and_allPass : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
let B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
let avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
let membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
let outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let J : V → Finset G := fun v => if v.2 = 2 then H else Finset.univ
let alphabet : O → Finset G := fun i =>
  match i with
  | Sum.inl (Sum.inl _) => Finset.univ
  | Sum.inl (Sum.inr v) => J v
  | Sum.inr _ => H
let Ancilla : O → Type := fun i => {s : G // s ∈ alphabet i}
let amplitude : (i : O) → Ancilla i → Complex := fun i s =>
  match i with
  | Sum.inl (Sum.inr v) =>
    Complex.ofReal ((Real.sqrt (Finset.card (J v) : Real))⁻¹)
  | _ => if Subtype.val s = 1 then 1 else 0
let fluxEdges : F → List (E × Bool) := fun p =>
  let y := p.2
  if p.1 = 0 then
    [(Sum.inl (0, Fin.castSucc y), false),
     (Sum.inr (0, y), false),
     (Sum.inl (0, Fin.succ y), true)]
  else if p.1 = 1 then
    [(Sum.inl (1, Fin.castSucc y), false),
     (Sum.inr (1, y), false),
     (Sum.inl (1, Fin.succ y), true),
     (Sum.inr (0, y), true)]
  else
    [(Sum.inl (2, Fin.castSucc y), false),
     (Sum.inl (2, Fin.succ y), true),
     (Sum.inr (1, y), true)]
let vertexEdges : V → List (E × Bool) := fun v =>
  [(Sum.inl (Fin.castSucc v.1, v.2), false),
   (Sum.inl (Fin.succ v.1, v.2), true)] ++
  (if v.2 = 0 then [(Sum.inr (v.1, 0), true)]
   else if v.2 = 1 then
     [(Sum.inr (v.1, 0), false), (Sum.inr (v.1, 1), true)]
   else [(Sum.inr (v.1, 1), false)])
let controls : O → List (E × Bool) := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => fluxEdges p
  | Sum.inl (Sum.inr v) => vertexEdges v
  | Sum.inr x => [(Sum.inl (x, 2), false)]
let gate : (i : O) → E × Bool →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i t out inp =>
  match i with
  | Sum.inl (Sum.inl _) =>
    if out.1 = inp.1 ∧ Subtype.val out.2 = Subtype.val inp.2 *
        (if t.2 then (inp.1 t.1)⁻¹ else inp.1 t.1) then 1 else 0
  | Sum.inl (Sum.inr _) =>
    if out.2 = inp.2 ∧ out.1 = Function.update inp.1 t.1
        (if t.2 then Subtype.val inp.2 * inp.1 t.1
         else inp.1 t.1 * (Subtype.val inp.2)⁻¹) then 1 else 0
  | Sum.inr _ =>
    if out.1 = inp.1 ∧ Subtype.val out.2 =
        Subtype.val inp.2 * (if inp.1 t.1 ∈ H then 1 else a) then 1 else 0
let circuit : (i : O) → Matrix (C × Ancilla i) (C × Ancilla i) Complex :=
  fun i => List.foldl (fun U t => gate i t * U) 1 (controls i)
let zero : (i : O) → Ancilla i := fun i =>
  ⟨1, by cases i with
    | inl j => cases j with
      | inl p => exact Finset.mem_univ 1
      | inr v =>
        change (1 : G) ∈ (if v.2 = 2 then H else Finset.univ)
        split
        · simp [H]
        · exact Finset.mem_univ 1
    | inr x => simp [alphabet, H]⟩
let Operator := Matrix C C Complex
let isUnitary : {n : Type} → [Fintype n] → [DecidableEq n] →
    Matrix n n Complex → Prop := fun U =>
  Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
let Bases := (i : O) → Matrix (Ancilla i) (Ancilla i) Complex
let validBasis : Bases → Prop := fun basis =>
  (∀ i : O, isUnitary (basis i)) ∧
  (∀ (i : O) (s : Ancilla i), basis i s (zero i) = amplitude i s) ∧
  (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
  (∀ x : Fin 3, basis (Sum.inr x) = 1)
let initialEmbedding : (i : O) → Matrix (C × Ancilla i) C Complex :=
  fun i out inp => if out = (inp, zero i) then 1 else 0
let read : (i : O) → Ancilla i → Matrix C (C × Ancilla i) Complex :=
  fun i s out inp => if inp = (out, s) then 1 else 0
let liftBasis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
let coherent : Bases → (i : O) →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun basis i =>
  Matrix.conjTranspose (liftBasis i (basis i)) * circuit i * liftBasis i (basis i)
let fine : Bases → (i : O) → Ancilla i → Operator := fun basis i s =>
  read i s * coherent basis i * initialEmbedding i
let order : List O := Finset.toList Finset.univ
let FineRecord := (i : O) → Ancilla i
let counted : Bases → FineRecord → Operator := fun basis κ =>
  List.foldl (fun U i => fine basis i (κ i) * U) 1 order
let BinaryRecord := O → Fin 2
let joint : BinaryRecord → Operator := fun κ =>
  List.foldl (fun U i =>
    (if κ i = 0 then outputChecks i else 1 - outputChecks i) * U) 1 order
let P : Operator := VM * Matrix.conjTranspose VM
((∃ basis : Bases, validBasis basis) ∧
  ∀ basis : Bases, validBasis basis → counted basis zero = P ∧ joint (fun _ => 0) = P)
) := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro G a H M V Q E C F I O z src tgt action word B avg membership outputChecks mixedTuples VM J alphabet Ancilla amplitude fluxEdges vertexEdges controls gate circuit zero Operator isUnitary Bases validBasis initialEmbedding read liftBasis coherent fine order FineRecord counted BinaryRecord joint P
  let prepare : (i : O) → Matrix (C × Ancilla i) C Complex :=
    fun i out inp => if out.1 = inp then amplitude i out.2 else 0
  let accepted : O → Matrix C C Complex := fun i =>
    (prepare i).conjTranspose * (circuit i * prepare i)
  let allPass : Matrix C C Complex :=
    List.foldl (fun U i => accepted i * U) 1 order
  let jointCheck : Matrix C C Complex :=
    List.foldl (fun U i => outputChecks i * U) 1 order
  have hs : ∃ basis : Bases,
      (∀ i : O, isUnitary (basis i)) ∧
      (∀ (i : O) (z : Ancilla i), Subtype.val z = 1 →
        ∀ s : Ancilla i, basis i s z = amplitude i s) ∧
      (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
      (∀ x : Fin 3, basis (Sum.inr x) = 1) ∧
      (∀ (i : O) (t : E × Bool), t ∈ controls i → isUnitary (gate i t)) ∧
      allPass = jointCheck ∧ allPass = VM * Matrix.conjTranspose VM := by
    exact LocalCheckExtractionAndResourceCount.1
  obtain ⟨basis, hu, hz, hf, hm, hgates, halljoint, hallP⟩ := hs
  have hex : ∃ basis : Bases, validBasis basis := by
    refine ⟨basis, hu, ?_, hf, hm⟩
    intro i s
    exact hz i (zero i) rfl s
  have hp : VM * Matrix.conjTranspose VM = P := by
    simp only [P, LocalChecks13.mul_fintype]
  have hjoint : joint (fun _ => 0) = jointCheck := by
    dsimp only [joint, jointCheck, Operator]
    simp only [ite_true, LocalChecks13.mul_fintype, LocalChecks13.one_decider]
  refine ⟨hex, ?_⟩
  intro basis hb
  have hread (i : O) (s : Ancilla i) :
      read i s = FineReadout.read (D := C) s := by
    funext out inp
    simp only [read, FineReadout.read, LocalChecks13.ite_decider]
  have hinitial (i : O) :
      initialEmbedding i = NativeFine.initial (D := C) (zero i) := by
    funext out inp
    simp only [initialEmbedding, NativeFine.initial, LocalChecks13.ite_decider]
  have hlift (i : O) :
      liftBasis i (basis i) = NativeFine.lift (D := C) (basis i) := by
    funext out inp
    simp only [liftBasis, NativeFine.lift, LocalChecks13.ite_decider]
  have hcoherent (i : O) :
      coherent basis i = NativeFine.coherent (basis i) (circuit i) := by
    simp only [coherent, NativeFine.coherent, hlift, LocalChecks13.mul_fintype]
  have hfine (i : O) (s : Ancilla i) :
      fine basis i s = NativeFine.fine (D := C) (zero i) (basis i) (circuit i) s := by
    simp only [fine, NativeFine.fine, hread, hcoherent, hinitial,
      LocalChecks13.mul_fintype]
  have hc := NativeSequence.fine_zero (D := C) zero basis circuit amplitude hb.2.1 order
  have hfold : (fun (W : Operator) i => fine basis i (zero i) * W) =
      (fun (W : Operator) i =>
        NativeFine.fine (D := C) (zero i) (basis i) (circuit i) (zero i) * W) := by
    funext W i
    rw [hfine]
  have hh := congrArg
    (fun f : Operator → O → Operator => List.foldl f (1 : Operator) order) hfold
  have hcount : counted basis zero =
      List.foldl (fun W i =>
        (NativeFine.prepared (D := C) (amplitude i)).conjTranspose *
          (circuit i * NativeFine.prepared (D := C) (amplitude i)) * W) 1 order := by
    dsimp only [counted, Operator]
    dsimp only [Operator] at hh hc
    simp only [LocalChecks13.mul_fintype, LocalChecks13.one_decider] at hh hc ⊢
    exact hh.trans hc
  have hprep (i : O) : NativeFine.prepared (D := C) (amplitude i) = prepare i := by
    funext out inp
    simp only [NativeFine.prepared, prepare, LocalChecks13.ite_decider]
  have hadapter :
      List.foldl (fun W i =>
        (NativeFine.prepared (D := C) (amplitude i)).conjTranspose *
          (circuit i * NativeFine.prepared (D := C) (amplitude i)) * W) 1 order = allPass := by
    simp only [allPass, accepted, hprep, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider]
  exact ⟨hcount.trans (hadapter.trans (hallP.trans hp)),
    hjoint.trans (halljoint.symm.trans (hallP.trans hp))⟩


theorem native_binary_complete : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
let B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
let avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
let membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
let outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let J : V → Finset G := fun v => if v.2 = 2 then H else Finset.univ
let alphabet : O → Finset G := fun i =>
  match i with
  | Sum.inl (Sum.inl _) => Finset.univ
  | Sum.inl (Sum.inr v) => J v
  | Sum.inr _ => H
let Ancilla : O → Type := fun i => {s : G // s ∈ alphabet i}
let amplitude : (i : O) → Ancilla i → Complex := fun i s =>
  match i with
  | Sum.inl (Sum.inr v) =>
    Complex.ofReal ((Real.sqrt (Finset.card (J v) : Real))⁻¹)
  | _ => if Subtype.val s = 1 then 1 else 0
let fluxEdges : F → List (E × Bool) := fun p =>
  let y := p.2
  if p.1 = 0 then
    [(Sum.inl (0, Fin.castSucc y), false),
     (Sum.inr (0, y), false),
     (Sum.inl (0, Fin.succ y), true)]
  else if p.1 = 1 then
    [(Sum.inl (1, Fin.castSucc y), false),
     (Sum.inr (1, y), false),
     (Sum.inl (1, Fin.succ y), true),
     (Sum.inr (0, y), true)]
  else
    [(Sum.inl (2, Fin.castSucc y), false),
     (Sum.inl (2, Fin.succ y), true),
     (Sum.inr (1, y), true)]
let vertexEdges : V → List (E × Bool) := fun v =>
  [(Sum.inl (Fin.castSucc v.1, v.2), false),
   (Sum.inl (Fin.succ v.1, v.2), true)] ++
  (if v.2 = 0 then [(Sum.inr (v.1, 0), true)]
   else if v.2 = 1 then
     [(Sum.inr (v.1, 0), false), (Sum.inr (v.1, 1), true)]
   else [(Sum.inr (v.1, 1), false)])
let controls : O → List (E × Bool) := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => fluxEdges p
  | Sum.inl (Sum.inr v) => vertexEdges v
  | Sum.inr x => [(Sum.inl (x, 2), false)]
let gate : (i : O) → E × Bool →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i t out inp =>
  match i with
  | Sum.inl (Sum.inl _) =>
    if out.1 = inp.1 ∧ Subtype.val out.2 = Subtype.val inp.2 *
        (if t.2 then (inp.1 t.1)⁻¹ else inp.1 t.1) then 1 else 0
  | Sum.inl (Sum.inr _) =>
    if out.2 = inp.2 ∧ out.1 = Function.update inp.1 t.1
        (if t.2 then Subtype.val inp.2 * inp.1 t.1
         else inp.1 t.1 * (Subtype.val inp.2)⁻¹) then 1 else 0
  | Sum.inr _ =>
    if out.1 = inp.1 ∧ Subtype.val out.2 =
        Subtype.val inp.2 * (if inp.1 t.1 ∈ H then 1 else a) then 1 else 0
let circuit : (i : O) → Matrix (C × Ancilla i) (C × Ancilla i) Complex :=
  fun i => List.foldl (fun U t => gate i t * U) 1 (controls i)
let zero : (i : O) → Ancilla i := fun i =>
  ⟨1, by cases i with
    | inl j => cases j with
      | inl p => exact Finset.mem_univ 1
      | inr v =>
        change (1 : G) ∈ (if v.2 = 2 then H else Finset.univ)
        split
        · simp [H]
        · exact Finset.mem_univ 1
    | inr x => simp [alphabet, H]⟩
let Operator := Matrix C C Complex
let isUnitary : {n : Type} → [Fintype n] → [DecidableEq n] →
    Matrix n n Complex → Prop := fun U =>
  Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
let Bases := (i : O) → Matrix (Ancilla i) (Ancilla i) Complex
let validBasis : Bases → Prop := fun basis =>
  (∀ i : O, isUnitary (basis i)) ∧
  (∀ (i : O) (s : Ancilla i), basis i s (zero i) = amplitude i s) ∧
  (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
  (∀ x : Fin 3, basis (Sum.inr x) = 1)
let initialEmbedding : (i : O) → Matrix (C × Ancilla i) C Complex :=
  fun i out inp => if out = (inp, zero i) then 1 else 0
let read : (i : O) → Ancilla i → Matrix C (C × Ancilla i) Complex :=
  fun i s out inp => if inp = (out, s) then 1 else 0
let liftBasis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
let coherent : Bases → (i : O) →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun basis i =>
  Matrix.conjTranspose (liftBasis i (basis i)) * circuit i * liftBasis i (basis i)
let fine : Bases → (i : O) → Ancilla i → Operator := fun basis i s =>
  read i s * coherent basis i * initialEmbedding i
let order : List O := Finset.toList Finset.univ
let FineRecord := (i : O) → Ancilla i
let counted : Bases → FineRecord → Operator := fun basis κ =>
  List.foldl (fun U i => fine basis i (κ i) * U) 1 order
let BinaryRecord := O → Fin 2
let joint : BinaryRecord → Operator := fun κ =>
  List.foldl (fun U i =>
    (if κ i = 0 then outputChecks i else 1 - outputChecks i) * U) 1 order
(Finset.sum Finset.univ (fun κ : BinaryRecord =>
  Matrix.conjTranspose (joint κ) * joint κ) = (1 : Operator))
) := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro G a H M V Q E C F I O z src tgt action word B avg membership outputChecks mixedTuples VM J alphabet Ancilla amplitude fluxEdges vertexEdges controls gate circuit zero Operator isUnitary Bases validBasis initialEmbedding read liftBasis coherent fine order FineRecord counted BinaryRecord joint
  have hn : order.Nodup := Finset.nodup_toList _
  have hc : ∀ i : O, i ∈ order := by
    intro i
    exact Finset.mem_toList.mpr (Finset.mem_univ i)
  have haction : action = LocalChecks13.action := by
    funext v s c e
    dsimp only [action, src, tgt, LocalChecks13.action, VertexOrbits13.A,
      VertexOrbits13.src, VertexOrbits13.tgt]
    simp only [LocalChecks13.ite_decider]
    rfl
  have hchecks : outputChecks = LocalChecks13.outputChecks := by
    funext i c d
    cases i with
    | inl j => cases j with
      | inl p =>
        simp only [outputChecks, B, word, LocalChecks13.outputChecks,
          LocalChecks13.B, LocalChecks13.word, LocalChecks13.ite_decider]
      | inr v =>
        simp only [outputChecks, avg, haction,
          LocalChecks13.outputChecks, LocalChecks13.avg,
          H, a, VertexOrbits13.H, VertexOrbits13.a,
          LocalChecks13.ite_decider, LocalChecks13.swap_decider,
          LocalChecks13.insert_decider, LocalChecks13.univ_fintype]
        rfl
    | inr x =>
      simp only [outputChecks, membership, LocalChecks13.outputChecks,
        LocalChecks13.membership, H, a, VertexOrbits13.H, VertexOrbits13.a,
        LocalChecks13.ite_decider, LocalChecks13.swap_decider,
        LocalChecks13.insert_decider]
  have hsa : ∀ i : O, (outputChecks i).conjTranspose = outputChecks i := by
    rw [hchecks]
    exact LocalChecks13.output_selfAdjoint
  have hid : ∀ i : O, outputChecks i * outputChecks i = outputChecks i := by
    rw [hchecks]
    simpa only [LocalChecks13.mul_fintype] using LocalChecks13.output_idempotent
  have h := NativeSequence.binary_complete outputChecks order hn hc hsa hid
  dsimp only at h
  simpa only [joint, BinaryRecord, Operator, LocalChecks13.mul_fintype,
    LocalChecks13.one_decider, LocalChecks13.univ_fintype] using h


def ReviewedFirstEndpoint : Prop := (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
let B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
let avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
let membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
let outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let J : V → Finset G := fun v => if v.2 = 2 then H else Finset.univ
let alphabet : O → Finset G := fun i =>
  match i with
  | Sum.inl (Sum.inl _) => Finset.univ
  | Sum.inl (Sum.inr v) => J v
  | Sum.inr _ => H
let Ancilla : O → Type := fun i => {s : G // s ∈ alphabet i}
let amplitude : (i : O) → Ancilla i → Complex := fun i s =>
  match i with
  | Sum.inl (Sum.inr v) =>
    Complex.ofReal ((Real.sqrt (Finset.card (J v) : Real))⁻¹)
  | _ => if Subtype.val s = 1 then 1 else 0
let fluxEdges : F → List (E × Bool) := fun p =>
  let y := p.2
  if p.1 = 0 then
    [(Sum.inl (0, Fin.castSucc y), false),
     (Sum.inr (0, y), false),
     (Sum.inl (0, Fin.succ y), true)]
  else if p.1 = 1 then
    [(Sum.inl (1, Fin.castSucc y), false),
     (Sum.inr (1, y), false),
     (Sum.inl (1, Fin.succ y), true),
     (Sum.inr (0, y), true)]
  else
    [(Sum.inl (2, Fin.castSucc y), false),
     (Sum.inl (2, Fin.succ y), true),
     (Sum.inr (1, y), true)]
let vertexEdges : V → List (E × Bool) := fun v =>
  [(Sum.inl (Fin.castSucc v.1, v.2), false),
   (Sum.inl (Fin.succ v.1, v.2), true)] ++
  (if v.2 = 0 then [(Sum.inr (v.1, 0), true)]
   else if v.2 = 1 then
     [(Sum.inr (v.1, 0), false), (Sum.inr (v.1, 1), true)]
   else [(Sum.inr (v.1, 1), false)])
let controls : O → List (E × Bool) := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => fluxEdges p
  | Sum.inl (Sum.inr v) => vertexEdges v
  | Sum.inr x => [(Sum.inl (x, 2), false)]
let gate : (i : O) → E × Bool →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i t out inp =>
  match i with
  | Sum.inl (Sum.inl _) =>
    if out.1 = inp.1 ∧ Subtype.val out.2 = Subtype.val inp.2 *
        (if t.2 then (inp.1 t.1)⁻¹ else inp.1 t.1) then 1 else 0
  | Sum.inl (Sum.inr _) =>
    if out.2 = inp.2 ∧ out.1 = Function.update inp.1 t.1
        (if t.2 then Subtype.val inp.2 * inp.1 t.1
         else inp.1 t.1 * (Subtype.val inp.2)⁻¹) then 1 else 0
  | Sum.inr _ =>
    if out.1 = inp.1 ∧ Subtype.val out.2 =
        Subtype.val inp.2 * (if inp.1 t.1 ∈ H then 1 else a) then 1 else 0
let circuit : (i : O) → Matrix (C × Ancilla i) (C × Ancilla i) Complex :=
  fun i => List.foldl (fun U t => gate i t * U) 1 (controls i)
let zero : (i : O) → Ancilla i := fun i =>
  ⟨1, by cases i with
    | inl j => cases j with
      | inl p => exact Finset.mem_univ 1
      | inr v =>
        change (1 : G) ∈ (if v.2 = 2 then H else Finset.univ)
        split
        · simp [H]
        · exact Finset.mem_univ 1
    | inr x => simp [alphabet, H]⟩
let Operator := Matrix C C Complex
let isUnitary : {n : Type} → [Fintype n] → [DecidableEq n] →
    Matrix n n Complex → Prop := fun U =>
  Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
let Bases := (i : O) → Matrix (Ancilla i) (Ancilla i) Complex
let validBasis : Bases → Prop := fun basis =>
  (∀ i : O, isUnitary (basis i)) ∧
  (∀ (i : O) (s : Ancilla i), basis i s (zero i) = amplitude i s) ∧
  (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
  (∀ x : Fin 3, basis (Sum.inr x) = 1)
let initialEmbedding : (i : O) → Matrix (C × Ancilla i) C Complex :=
  fun i out inp => if out = (inp, zero i) then 1 else 0
let read : (i : O) → Ancilla i → Matrix C (C × Ancilla i) Complex :=
  fun i s out inp => if inp = (out, s) then 1 else 0
let liftBasis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
let coherent : Bases → (i : O) →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun basis i =>
  Matrix.conjTranspose (liftBasis i (basis i)) * circuit i * liftBasis i (basis i)
let fine : Bases → (i : O) → Ancilla i → Operator := fun basis i s =>
  read i s * coherent basis i * initialEmbedding i
let order : List O := Finset.toList Finset.univ
let FineRecord := (i : O) → Ancilla i
let counted : Bases → FineRecord → Operator := fun basis κ =>
  List.foldl (fun U i => fine basis i (κ i) * U) 1 order
let BinaryRecord := O → Fin 2
let joint : BinaryRecord → Operator := fun κ =>
  List.foldl (fun U i =>
    (if κ i = 0 then outputChecks i else 1 - outputChecks i) * U) 1 order
let P : Operator := VM * Matrix.conjTranspose VM
((∃ basis : Bases, validBasis basis) ∧
  ∀ basis : Bases, validBasis basis →
    counted basis zero = P ∧ joint (fun _ => 0) = P ∧
    (Finset.sum Finset.univ (fun κ : FineRecord =>
      Matrix.conjTranspose (counted basis κ) * counted basis κ) = (1 : Operator)) ∧
    (Finset.sum Finset.univ (fun κ : BinaryRecord =>
      Matrix.conjTranspose (joint κ) * joint κ) = (1 : Operator)))
)
theorem ExactReviewedFirstConjunct : ReviewedFirstEndpoint := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  delta ReviewedFirstEndpoint
  intro G a H M V Q E C F I O z src tgt action word B avg membership outputChecks mixedTuples VM J alphabet Ancilla amplitude fluxEdges vertexEdges controls gate circuit zero Operator isUnitary Bases validBasis initialEmbedding read liftBasis coherent fine order FineRecord counted BinaryRecord joint P
  have hfirst := native_basis_and_allPass
  obtain ⟨hex, hall⟩ := hfirst
  refine ⟨hex, ?_⟩
  intro basis hb
  exact ⟨(hall basis hb).1, (hall basis hb).2,
    native_fine_complete basis hb, native_binary_complete⟩

theorem FreshExactReviewedFirstCheck : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
let B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
let avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
let membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
let outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let J : V → Finset G := fun v => if v.2 = 2 then H else Finset.univ
let alphabet : O → Finset G := fun i =>
  match i with
  | Sum.inl (Sum.inl _) => Finset.univ
  | Sum.inl (Sum.inr v) => J v
  | Sum.inr _ => H
let Ancilla : O → Type := fun i => {s : G // s ∈ alphabet i}
let amplitude : (i : O) → Ancilla i → Complex := fun i s =>
  match i with
  | Sum.inl (Sum.inr v) =>
    Complex.ofReal ((Real.sqrt (Finset.card (J v) : Real))⁻¹)
  | _ => if Subtype.val s = 1 then 1 else 0
let fluxEdges : F → List (E × Bool) := fun p =>
  let y := p.2
  if p.1 = 0 then
    [(Sum.inl (0, Fin.castSucc y), false),
     (Sum.inr (0, y), false),
     (Sum.inl (0, Fin.succ y), true)]
  else if p.1 = 1 then
    [(Sum.inl (1, Fin.castSucc y), false),
     (Sum.inr (1, y), false),
     (Sum.inl (1, Fin.succ y), true),
     (Sum.inr (0, y), true)]
  else
    [(Sum.inl (2, Fin.castSucc y), false),
     (Sum.inl (2, Fin.succ y), true),
     (Sum.inr (1, y), true)]
let vertexEdges : V → List (E × Bool) := fun v =>
  [(Sum.inl (Fin.castSucc v.1, v.2), false),
   (Sum.inl (Fin.succ v.1, v.2), true)] ++
  (if v.2 = 0 then [(Sum.inr (v.1, 0), true)]
   else if v.2 = 1 then
     [(Sum.inr (v.1, 0), false), (Sum.inr (v.1, 1), true)]
   else [(Sum.inr (v.1, 1), false)])
let controls : O → List (E × Bool) := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => fluxEdges p
  | Sum.inl (Sum.inr v) => vertexEdges v
  | Sum.inr x => [(Sum.inl (x, 2), false)]
let gate : (i : O) → E × Bool →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i t out inp =>
  match i with
  | Sum.inl (Sum.inl _) =>
    if out.1 = inp.1 ∧ Subtype.val out.2 = Subtype.val inp.2 *
        (if t.2 then (inp.1 t.1)⁻¹ else inp.1 t.1) then 1 else 0
  | Sum.inl (Sum.inr _) =>
    if out.2 = inp.2 ∧ out.1 = Function.update inp.1 t.1
        (if t.2 then Subtype.val inp.2 * inp.1 t.1
         else inp.1 t.1 * (Subtype.val inp.2)⁻¹) then 1 else 0
  | Sum.inr _ =>
    if out.1 = inp.1 ∧ Subtype.val out.2 =
        Subtype.val inp.2 * (if inp.1 t.1 ∈ H then 1 else a) then 1 else 0
let circuit : (i : O) → Matrix (C × Ancilla i) (C × Ancilla i) Complex :=
  fun i => List.foldl (fun U t => gate i t * U) 1 (controls i)
let zero : (i : O) → Ancilla i := fun i =>
  ⟨1, by cases i with
    | inl j => cases j with
      | inl p => exact Finset.mem_univ 1
      | inr v =>
        change (1 : G) ∈ (if v.2 = 2 then H else Finset.univ)
        split
        · simp [H]
        · exact Finset.mem_univ 1
    | inr x => simp [alphabet, H]⟩
let Operator := Matrix C C Complex
let isUnitary : {n : Type} → [Fintype n] → [DecidableEq n] →
    Matrix n n Complex → Prop := fun U =>
  Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
let Bases := (i : O) → Matrix (Ancilla i) (Ancilla i) Complex
let validBasis : Bases → Prop := fun basis =>
  (∀ i : O, isUnitary (basis i)) ∧
  (∀ (i : O) (s : Ancilla i), basis i s (zero i) = amplitude i s) ∧
  (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
  (∀ x : Fin 3, basis (Sum.inr x) = 1)
let initialEmbedding : (i : O) → Matrix (C × Ancilla i) C Complex :=
  fun i out inp => if out = (inp, zero i) then 1 else 0
let read : (i : O) → Ancilla i → Matrix C (C × Ancilla i) Complex :=
  fun i s out inp => if inp = (out, s) then 1 else 0
let liftBasis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
let coherent : Bases → (i : O) →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun basis i =>
  Matrix.conjTranspose (liftBasis i (basis i)) * circuit i * liftBasis i (basis i)
let fine : Bases → (i : O) → Ancilla i → Operator := fun basis i s =>
  read i s * coherent basis i * initialEmbedding i
let order : List O := Finset.toList Finset.univ
let FineRecord := (i : O) → Ancilla i
let counted : Bases → FineRecord → Operator := fun basis κ =>
  List.foldl (fun U i => fine basis i (κ i) * U) 1 order
let BinaryRecord := O → Fin 2
let joint : BinaryRecord → Operator := fun κ =>
  List.foldl (fun U i =>
    (if κ i = 0 then outputChecks i else 1 - outputChecks i) * U) 1 order
let P : Operator := VM * Matrix.conjTranspose VM
((∃ basis : Bases, validBasis basis) ∧
  ∀ basis : Bases, validBasis basis →
    counted basis zero = P ∧ joint (fun _ => 0) = P ∧
    (Finset.sum Finset.univ (fun κ : FineRecord =>
      Matrix.conjTranspose (counted basis κ) * counted basis κ) = (1 : Operator)) ∧
    (Finset.sum Finset.univ (fun κ : BinaryRecord =>
      Matrix.conjTranspose (joint κ) * joint κ) = (1 : Operator)))
) := @ExactReviewedFirstConjunct

namespace NativeSG
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
abbrev G := Equiv.Perm (Fin 3)
abbrev V := Fin 2 × Fin 3
abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev C := E → G
abbrev Operator := Matrix C C Complex
def src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
def tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
def action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
def isUnitary : {n : Type} → [Fintype n] → [DecidableEq n] →
    Matrix n n Complex → Prop := fun U =>
  Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
def subgroupZero : (L : Subgroup G) → L := fun L => ⟨1, L.one_mem⟩
def subgroupAmplitude : (L : Subgroup G) → Complex := fun L =>
  Complex.ofReal ((Real.sqrt (Fintype.card L : Real))⁻¹)
def validSubgroupBasis : (L : Subgroup G) → Matrix L L Complex → Prop :=
  fun L B => isUnitary B ∧ ∀ s : L, B s (subgroupZero L) = subgroupAmplitude L
def subgroupInitialize : (L : Subgroup G) → Matrix (C × L) C Complex :=
  fun L out inp => if out = (inp, subgroupZero L) then 1 else 0
def subgroupLift : (L : Subgroup G) → Matrix L L Complex →
    Matrix (C × L) (C × L) Complex := fun L B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
def controlledGauge : (L : Subgroup G) → V → Matrix (C × L) (C × L) Complex :=
  fun L v out inp =>
    if out.2 = inp.2 ∧ out.1 = action v (Subtype.val inp.2) inp.1 then 1 else 0
def subgroupCoherent : (L : Subgroup G) → Matrix L L Complex → V →
    Matrix (C × L) (C × L) Complex := fun L B v =>
  Matrix.conjTranspose (subgroupLift L B) * controlledGauge L v * subgroupLift L B
def subgroupAverage : (L : Subgroup G) → V → Operator := fun L v out inp =>
  (Fintype.card L : Complex)⁻¹ * Finset.sum Finset.univ (fun s : L =>
    if out = action v (Subtype.val s) inp then 1 else 0)
def subgroupZeroProjector : (L : Subgroup G) → Matrix (C × L) (C × L) Complex :=
  fun L out inp => if out = inp ∧ inp.2 = subgroupZero L then 1 else 0
def liftFlag : (L : Subgroup G) → Matrix (C × L) (C × L) Complex →
    Matrix ((C × L) × Fin 2) ((C × L) × Fin 2) Complex :=
  fun L U out inp => if out.2 = inp.2 then U out.1 inp.1 else 0
def copyIndicator : (L : Subgroup G) →
    Matrix ((C × L) × Fin 2) ((C × L) × Fin 2) Complex :=
  fun L out inp =>
    if out.1 = inp.1 ∧ out.2 =
      (if inp.1.2 = subgroupZero L then inp.2 else if inp.2 = 0 then 1 else 0)
    then 1 else 0
def flagInitialize : (L : Subgroup G) → Matrix ((C × L) × Fin 2) C Complex :=
  fun L out inp => if out = ((inp, subgroupZero L), 0) then 1 else 0
def flagRead : (L : Subgroup G) → Fin 2 →
    Matrix (C × L) ((C × L) × Fin 2) Complex :=
  fun L b out inp => if inp = (out, b) then 1 else 0
def binaryOutcome : (L : Subgroup G) → Matrix L L Complex → V → Fin 2 →
    Matrix (C × L) C Complex := fun L B v b =>
  flagRead L b *
    (Matrix.conjTranspose (liftFlag L (subgroupCoherent L B v)) *
      copyIndicator L * liftFlag L (subgroupCoherent L B v)) * flagInitialize L

def conclusion : Prop :=
(∀ L : Subgroup G,
  (∃ B : Matrix L L Complex, validSubgroupBasis L B) ∧
  ∀ B : Matrix L L Complex, validSubgroupBasis L B →
  ∀ v : V,
    let U := subgroupCoherent L B v
    let A := subgroupAverage L v
    isUnitary U ∧
    (∀ b : Fin 2,
      Matrix.conjTranspose U *
        (if b = 0 then subgroupZeroProjector L else 1 - subgroupZeroProjector L) * U *
          subgroupInitialize L =
        subgroupInitialize L * (if b = 0 then A else 1 - A)) ∧
    (∀ b : Fin 2,
      binaryOutcome L B v b = subgroupInitialize L * (if b = 0 then A else 1 - A)))


lemma card_fintype {α : Type*} [Finite α] (d : Fintype α) :
    @Fintype.card α d = @Fintype.card α (Fintype.ofFinite α) := by
  cases Subsingleton.elim d (Fintype.ofFinite α)
  rfl

lemma average_coeff_irrel {α : Type*} (d e : Fintype α) (f g : α → ℂ)
    (h : f = g) :
    (↑(@Fintype.card α d) : ℂ)⁻¹ * Finset.sum (@Finset.univ α d) f =
    (↑(@Fintype.card α e) : ℂ)⁻¹ * Finset.sum (@Finset.univ α e) g := by
  subst g
  cases Subsingleton.elim d e
  rfl

lemma amplitude_irrel {α : Type*} (d e : Fintype α) :
    Complex.ofReal ((Real.sqrt (@Fintype.card α d : ℝ))⁻¹) =
    Complex.ofReal ((Real.sqrt (@Fintype.card α e : ℝ))⁻¹) := by
  cases Subsingleton.elim d e
  rfl

/- Decidability arguments are ordinary binders, so the native stored choices
are inferred from the target instead of being replaced by new synthesis. -/
lemma indicator_irrel (P Q : Prop) (d : Decidable P) (e : Decidable Q)
    (h : P ↔ Q) : @ite ℂ P d 1 0 = @ite ℂ Q e 1 0 := by
  by_cases hp : P
  · have hq := h.mp hp
    simp only [ite_eq_left hp, ite_eq_left hq]
  · have hq : ¬Q := fun hq => hp (h.mpr hq)
    simp only [ite_eq_right hp, ite_eq_right hq]

lemma choice_congr {α : Sort*} (P Q : Prop) (d : Decidable P) (e : Decidable Q)
    (x y : α) (h : P ↔ Q) : @ite α P d x y = @ite α Q e x y := by
  by_cases hp : P
  · have hq := h.mp hp
    simp only [ite_eq_left hp, ite_eq_left hq]
  · have hq : ¬Q := fun hq => hp (h.mpr hq)
    simp only [ite_eq_right hp, ite_eq_right hq]

lemma choice_irrel {α : Sort*} (P : Prop) (d e : Decidable P) (x y : α) :
    @ite α P d x y = @ite α P e x y := by
  cases Subsingleton.elim d e
  rfl

/- Whole matrix expressions are transported with symbolic matrix inputs.
This prevents the simplifier from matching a local let against its unfolded
right side and evaluating a physical configuration enumeration. -/
lemma sandwich_iff_irrel {X Y : Type*}
    (c1 c2 : Fintype X) (d1 d2 : Fintype Y)
    (U U' P P' : Matrix Y Y ℂ) (E E' : Matrix Y X ℂ) (A A' : Matrix X X ℂ)
    (hU : U = U') (hP : P = P') (hE : E = E') (hA : A = A') :
    (letI : Fintype X := c1; letI : Fintype Y := d1;
      U.conjTranspose * P * U * E = E * A) ↔
    (letI : Fintype X := c2; letI : Fintype Y := d2;
      U'.conjTranspose * P' * U' * E' = E' * A') := by
  subst U'; subst P'; subst E'; subst A'
  cases Subsingleton.elim c1 c2
  cases Subsingleton.elim d1 d2
  rfl

lemma output_iff_irrel {X Y : Type*} (c1 c2 : Fintype X)
    (K K' E E' : Matrix Y X ℂ) (A A' : Matrix X X ℂ)
    (hK : K = K') (hE : E = E') (hA : A = A') :
    (letI : Fintype X := c1; K = E * A) ↔
    (letI : Fintype X := c2; K' = E' * A') := by
  subst K'; subst E'; subst A'
  cases Subsingleton.elim c1 c2
  rfl

lemma complement_irrel {X : Type*} (d e : DecidableEq X)
    (P Q : Matrix X X ℂ) (h : P = Q) :
    (letI : DecidableEq X := d; (1 : Matrix X X ℂ) - P) =
    (letI : DecidableEq X := e; (1 : Matrix X X ℂ) - Q) := by
  subst Q
  cases Subsingleton.elim d e
  rfl

lemma action_eq : action = LCE63.action := by
  funext v s c e
  rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;> rfl

lemma unitary_eq {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) :
    isUnitary U = BLD.isUnitary U := by
  simp only [isUnitary, BLD.isUnitary,
    LocalChecks13.mul_fintype, LocalChecks13.one_decider]

lemma zero_eq (L : Subgroup G) : subgroupZero L = BLD.subgroupZero L := rfl

lemma amplitude_eq (L : Subgroup G) : subgroupAmplitude L = BLD.subgroupAmplitude L := by
  simp only [subgroupAmplitude, BLD.subgroupAmplitude, card_fintype]

lemma basis_eq (L : Subgroup G) (B : Matrix L L ℂ) :
    validSubgroupBasis L B = BLD.validSubgroupBasis L B := by
  simp only [validSubgroupBasis, BLD.validSubgroupBasis, unitary_eq, zero_eq, amplitude_eq]

lemma initialize_eq (L : Subgroup G) : subgroupInitialize L = BLD.subgroupInitialize L := by
  funext out inp
  dsimp only [subgroupInitialize, BLD.subgroupInitialize]
  apply LocalChecks13.indicator_congr
  simp only [zero_eq]

lemma lift_eq (L : Subgroup G) (B : Matrix L L ℂ) : subgroupLift L B = BLD.subgroupLift L B := by
  funext out inp
  simp only [subgroupLift, BLD.subgroupLift, LocalChecks13.ite_decider]

lemma controlled_eq (L : Subgroup G) (v : V) : controlledGauge L v = BLD.controlledGauge L v := by
  funext out inp
  simp only [controlledGauge, BLD.controlledGauge, action_eq, LocalChecks13.ite_decider]

lemma coherent_eq (L : Subgroup G) (B : Matrix L L ℂ) (v : V) :
    subgroupCoherent L B v = BLD.subgroupCoherent L B v := by
  simp only [subgroupCoherent, BLD.subgroupCoherent, lift_eq, controlled_eq,
    LocalChecks13.mul_fintype]

lemma average_eq (L : Subgroup G) (v : V) : subgroupAverage L v = BLD.subgroupAverage L v := by
  funext out inp
  simp only [subgroupAverage, BLD.subgroupAverage, action_eq, LocalChecks13.ite_decider,
    LocalChecks13.univ_fintype, card_fintype]

lemma zeroProjector_eq (L : Subgroup G) : subgroupZeroProjector L = BLD.subgroupZeroProjector L := by
  funext out inp
  dsimp only [subgroupZeroProjector, BLD.subgroupZeroProjector]
  apply LocalChecks13.indicator_congr
  simp only [zero_eq]

lemma native_zeroProjector_factor (L : Subgroup G) :
    subgroupZeroProjector L = subgroupInitialize L * (subgroupInitialize L).conjTranspose := by
  simpa only [zeroProjector_eq, initialize_eq, BLD.subgroupInitialize_eq,
    LocalChecks13.mul_fintype] using BLD.subgroupZeroProjector_eq L

lemma liftFlag_eq (L : Subgroup G) (U : Matrix (C × L) (C × L) ℂ) :
    liftFlag L U = BLD.liftFlag L U := by
  funext out inp
  simp only [liftFlag, BLD.liftFlag, LocalChecks13.ite_decider]

lemma copy_eq (L : Subgroup G) : copyIndicator L = BLD.copyIndicator L := by
  funext out inp
  simp only [copyIndicator, BLD.copyIndicator, zero_eq, LocalChecks13.ite_decider]

lemma flagInitialize_eq (L : Subgroup G) : flagInitialize L = BLD.flagInitialize L := by
  funext out inp
  dsimp only [flagInitialize, BLD.flagInitialize]
  apply LocalChecks13.indicator_congr
  simp only [zero_eq]

lemma flagRead_eq (L : Subgroup G) (b : Fin 2) : flagRead L b = BLD.flagRead L b := by
  funext out inp
  simp only [flagRead, BLD.flagRead, LocalChecks13.ite_decider]

lemma outcome_eq (L : Subgroup G) (B : Matrix L L ℂ) (v : V) (b : Fin 2) :
    binaryOutcome L B v b = BLD.binaryOutcome L B v b := by
  simp only [binaryOutcome, BLD.binaryOutcome, flagRead_eq, liftFlag_eq,
    copy_eq, coherent_eq, flagInitialize_eq, LocalChecks13.mul_fintype]

lemma proved : conclusion := by
  intro L
  have hh := BLD.proved.2 L
  constructor
  · obtain ⟨B,hB⟩ := hh.1
    exact ⟨B, (basis_eq L B).mpr hB⟩
  · intro B hB v
    have h := hh.2 B ((basis_eq L B).mp hB) v
    simpa only [unitary_eq, coherent_eq, zeroProjector_eq, initialize_eq,
      average_eq, outcome_eq, LocalChecks13.mul_fintype, LocalChecks13.one_decider] using h

end
end NativeSG

theorem NativeSubgroupSecond :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
let B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
let avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
let membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
let outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let J : V → Finset G := fun v => if v.2 = 2 then H else Finset.univ
let alphabet : O → Finset G := fun i =>
  match i with
  | Sum.inl (Sum.inl _) => Finset.univ
  | Sum.inl (Sum.inr v) => J v
  | Sum.inr _ => H
let Ancilla : O → Type := fun i => {s : G // s ∈ alphabet i}
let amplitude : (i : O) → Ancilla i → Complex := fun i s =>
  match i with
  | Sum.inl (Sum.inr v) =>
    Complex.ofReal ((Real.sqrt (Finset.card (J v) : Real))⁻¹)
  | _ => if Subtype.val s = 1 then 1 else 0
let fluxEdges : F → List (E × Bool) := fun p =>
  let y := p.2
  if p.1 = 0 then
    [(Sum.inl (0, Fin.castSucc y), false),
     (Sum.inr (0, y), false),
     (Sum.inl (0, Fin.succ y), true)]
  else if p.1 = 1 then
    [(Sum.inl (1, Fin.castSucc y), false),
     (Sum.inr (1, y), false),
     (Sum.inl (1, Fin.succ y), true),
     (Sum.inr (0, y), true)]
  else
    [(Sum.inl (2, Fin.castSucc y), false),
     (Sum.inl (2, Fin.succ y), true),
     (Sum.inr (1, y), true)]
let vertexEdges : V → List (E × Bool) := fun v =>
  [(Sum.inl (Fin.castSucc v.1, v.2), false),
   (Sum.inl (Fin.succ v.1, v.2), true)] ++
  (if v.2 = 0 then [(Sum.inr (v.1, 0), true)]
   else if v.2 = 1 then
     [(Sum.inr (v.1, 0), false), (Sum.inr (v.1, 1), true)]
   else [(Sum.inr (v.1, 1), false)])
let controls : O → List (E × Bool) := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => fluxEdges p
  | Sum.inl (Sum.inr v) => vertexEdges v
  | Sum.inr x => [(Sum.inl (x, 2), false)]
let gate : (i : O) → E × Bool →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i t out inp =>
  match i with
  | Sum.inl (Sum.inl _) =>
    if out.1 = inp.1 ∧ Subtype.val out.2 = Subtype.val inp.2 *
        (if t.2 then (inp.1 t.1)⁻¹ else inp.1 t.1) then 1 else 0
  | Sum.inl (Sum.inr _) =>
    if out.2 = inp.2 ∧ out.1 = Function.update inp.1 t.1
        (if t.2 then Subtype.val inp.2 * inp.1 t.1
         else inp.1 t.1 * (Subtype.val inp.2)⁻¹) then 1 else 0
  | Sum.inr _ =>
    if out.1 = inp.1 ∧ Subtype.val out.2 =
        Subtype.val inp.2 * (if inp.1 t.1 ∈ H then 1 else a) then 1 else 0
let circuit : (i : O) → Matrix (C × Ancilla i) (C × Ancilla i) Complex :=
  fun i => List.foldl (fun U t => gate i t * U) 1 (controls i)
let zero : (i : O) → Ancilla i := fun i =>
  ⟨1, by cases i with
    | inl j => cases j with
      | inl p => exact Finset.mem_univ 1
      | inr v =>
        change (1 : G) ∈ (if v.2 = 2 then H else Finset.univ)
        split
        · simp [H]
        · exact Finset.mem_univ 1
    | inr x => simp [alphabet, H]⟩
let Operator := Matrix C C Complex
let isUnitary : {n : Type} → [Fintype n] → [DecidableEq n] →
    Matrix n n Complex → Prop := fun U =>
  Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
let Bases := (i : O) → Matrix (Ancilla i) (Ancilla i) Complex
let validBasis : Bases → Prop := fun basis =>
  (∀ i : O, isUnitary (basis i)) ∧
  (∀ (i : O) (s : Ancilla i), basis i s (zero i) = amplitude i s) ∧
  (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
  (∀ x : Fin 3, basis (Sum.inr x) = 1)
let initialEmbedding : (i : O) → Matrix (C × Ancilla i) C Complex :=
  fun i out inp => if out = (inp, zero i) then 1 else 0
let read : (i : O) → Ancilla i → Matrix C (C × Ancilla i) Complex :=
  fun i s out inp => if inp = (out, s) then 1 else 0
let liftBasis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
let coherent : Bases → (i : O) →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun basis i =>
  Matrix.conjTranspose (liftBasis i (basis i)) * circuit i * liftBasis i (basis i)
let fine : Bases → (i : O) → Ancilla i → Operator := fun basis i s =>
  read i s * coherent basis i * initialEmbedding i
let order : List O := Finset.toList Finset.univ
let FineRecord := (i : O) → Ancilla i
let counted : Bases → FineRecord → Operator := fun basis κ =>
  List.foldl (fun U i => fine basis i (κ i) * U) 1 order
let BinaryRecord := O → Fin 2
let joint : BinaryRecord → Operator := fun κ =>
  List.foldl (fun U i =>
    (if κ i = 0 then outputChecks i else 1 - outputChecks i) * U) 1 order
let P : Operator := VM * Matrix.conjTranspose VM
let subgroupZero : (L : Subgroup G) → L := fun L => ⟨1, L.one_mem⟩
let subgroupAmplitude : (L : Subgroup G) → Complex := fun L =>
  Complex.ofReal ((Real.sqrt (Fintype.card L : Real))⁻¹)
let validSubgroupBasis : (L : Subgroup G) → Matrix L L Complex → Prop :=
  fun L B => isUnitary B ∧ ∀ s : L, B s (subgroupZero L) = subgroupAmplitude L
let subgroupInitialize : (L : Subgroup G) → Matrix (C × L) C Complex :=
  fun L out inp => if out = (inp, subgroupZero L) then 1 else 0
let subgroupLift : (L : Subgroup G) → Matrix L L Complex →
    Matrix (C × L) (C × L) Complex := fun L B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
let controlledGauge : (L : Subgroup G) → V → Matrix (C × L) (C × L) Complex :=
  fun L v out inp =>
    if out.2 = inp.2 ∧ out.1 = action v (Subtype.val inp.2) inp.1 then 1 else 0
let subgroupCoherent : (L : Subgroup G) → Matrix L L Complex → V →
    Matrix (C × L) (C × L) Complex := fun L B v =>
  Matrix.conjTranspose (subgroupLift L B) * controlledGauge L v * subgroupLift L B
let subgroupAverage : (L : Subgroup G) → V → Operator := fun L v out inp =>
  (Fintype.card L : Complex)⁻¹ * Finset.sum Finset.univ (fun s : L =>
    if out = action v (Subtype.val s) inp then 1 else 0)
let subgroupZeroProjector : (L : Subgroup G) → Matrix (C × L) (C × L) Complex :=
  fun L out inp => if out = inp ∧ inp.2 = subgroupZero L then 1 else 0
let liftFlag : (L : Subgroup G) → Matrix (C × L) (C × L) Complex →
    Matrix ((C × L) × Fin 2) ((C × L) × Fin 2) Complex :=
  fun L U out inp => if out.2 = inp.2 then U out.1 inp.1 else 0
let copyIndicator : (L : Subgroup G) →
    Matrix ((C × L) × Fin 2) ((C × L) × Fin 2) Complex :=
  fun L out inp =>
    if out.1 = inp.1 ∧ out.2 =
      (if inp.1.2 = subgroupZero L then inp.2 else if inp.2 = 0 then 1 else 0)
    then 1 else 0
let flagInitialize : (L : Subgroup G) → Matrix ((C × L) × Fin 2) C Complex :=
  fun L out inp => if out = ((inp, subgroupZero L), 0) then 1 else 0
let flagRead : (L : Subgroup G) → Fin 2 →
    Matrix (C × L) ((C × L) × Fin 2) Complex :=
  fun L b out inp => if inp = (out, b) then 1 else 0
let binaryOutcome : (L : Subgroup G) → Matrix L L Complex → V → Fin 2 →
    Matrix (C × L) C Complex := fun L B v b =>
  flagRead L b *
    (Matrix.conjTranspose (liftFlag L (subgroupCoherent L B v)) *
      copyIndicator L * liftFlag L (subgroupCoherent L B v)) * flagInitialize L
(∀ L : Subgroup G,
  (∃ B : Matrix L L Complex, validSubgroupBasis L B) ∧
  ∀ B : Matrix L L Complex, validSubgroupBasis L B →
  ∀ v : V,
    let U := subgroupCoherent L B v
    let A := subgroupAverage L v
    isUnitary U ∧
    (∀ b : Fin 2,
      Matrix.conjTranspose U *
        (if b = 0 then subgroupZeroProjector L else 1 - subgroupZeroProjector L) * U *
          subgroupInitialize L =
        subgroupInitialize L * (if b = 0 then A else 1 - A)) ∧
    (∀ b : Fin 2,
      binaryOutcome L B v b = subgroupInitialize L * (if b = 0 then A else 1 - A)))
 := by
  classical
  intro G a H M V Q E C F I O z src tgt action word B avg membership outputChecks mixedTuples VM J alphabet Ancilla amplitude fluxEdges vertexEdges controls gate circuit zero Operator isUnitary Bases validBasis initialEmbedding read liftBasis coherent fine order FineRecord counted BinaryRecord joint P subgroupZero subgroupAmplitude validSubgroupBasis subgroupInitialize subgroupLift controlledGauge subgroupCoherent subgroupAverage subgroupZeroProjector liftFlag copyIndicator flagInitialize flagRead binaryOutcome
  clear P joint BinaryRecord counted FineRecord order fine coherent liftBasis read
    initialEmbedding validBasis Bases zero circuit gate controls vertexEdges fluxEdges
    amplitude Ancilla alphabet J VM mixedTuples outputChecks membership avg B word z O I F Q M H a
  intro L
  have hzero : subgroupZero L = NativeSG.subgroupZero L := rfl
  have hamp : subgroupAmplitude L = NativeSG.subgroupAmplitude L := by
    dsimp only [subgroupAmplitude, NativeSG.subgroupAmplitude]
    exact NativeSG.amplitude_irrel _ _
  have hu {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) :
      isUnitary U = NativeSG.isUnitary U := by
    simp only [isUnitary, NativeSG.isUnitary,
      LocalChecks13.mul_fintype, LocalChecks13.one_decider]
  have hb (B : Matrix L L ℂ) : validSubgroupBasis L B = NativeSG.validSubgroupBasis L B := by
    simp only [validSubgroupBasis, NativeSG.validSubgroupBasis, hu, hzero, hamp,
      NativeSG.isUnitary, LocalChecks13.mul_fintype, LocalChecks13.one_decider] <;> rfl
  have hi : subgroupInitialize L = NativeSG.subgroupInitialize L := by
    funext out inp
    dsimp only [subgroupInitialize, NativeSG.subgroupInitialize]
    apply NativeSG.indicator_irrel
    simp only [hzero]

  have hl (B : Matrix L L ℂ) : subgroupLift L B = NativeSG.subgroupLift L B := by
    funext out inp
    simp only [subgroupLift, NativeSG.subgroupLift, LocalChecks13.ite_decider]
  have hsrc : src = NativeSG.src := by
    funext e
    rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;>
      simp only [src, NativeSG.src, LocalChecks13.ite_decider]
  have htgt : tgt = NativeSG.tgt := by
    funext e
    rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;>
      simp only [tgt, NativeSG.tgt, LocalChecks13.ite_decider]
  have ha : action = NativeSG.action := by
    funext v s c e
    dsimp only [action, NativeSG.action]
    refine congrArg₂ (fun X Y : G => X * c e * Y) ?_ ?_
    · apply NativeSG.choice_congr
      rw [hsrc]
    · apply NativeSG.choice_congr
      rw [htgt]
  have hc (v : V) : controlledGauge L v = NativeSG.controlledGauge L v := by
    funext out inp
    simp only [controlledGauge, NativeSG.controlledGauge, ha, LocalChecks13.ite_decider]
  have hU (B : Matrix L L ℂ) (v : V) : subgroupCoherent L B v = NativeSG.subgroupCoherent L B v := by
    simp only [subgroupCoherent, NativeSG.subgroupCoherent, hl, hc, LocalChecks13.mul_fintype]
  have hA (v : V) : subgroupAverage L v = NativeSG.subgroupAverage L v := by
    funext out inp
    dsimp only [subgroupAverage, NativeSG.subgroupAverage]
    apply NativeSG.average_coeff_irrel
    funext s
    apply NativeSG.indicator_irrel
    rw [ha]
  have hP : subgroupZeroProjector L = NativeSG.subgroupZeroProjector L := by
    funext out inp
    dsimp only [subgroupZeroProjector, NativeSG.subgroupZeroProjector]
    apply NativeSG.indicator_irrel
    simp only [hzero]

  have hlf (U : Matrix (C × L) (C × L) ℂ) : liftFlag L U = NativeSG.liftFlag L U := by
    funext out inp
    simp only [liftFlag, NativeSG.liftFlag, LocalChecks13.ite_decider] <;>
      simp only [LocalChecks13.ite_decider] <;>
      first | rfl | (congr 2 <;> apply NativeSG.choice_irrel)
  have hcopy : copyIndicator L = NativeSG.copyIndicator L := by
    funext out inp
    simp only [copyIndicator, NativeSG.copyIndicator, hzero, LocalChecks13.ite_decider]
  have hfi : flagInitialize L = NativeSG.flagInitialize L := by
    funext out inp
    dsimp only [flagInitialize, NativeSG.flagInitialize]
    apply NativeSG.indicator_irrel
    simp only [hzero]

  have hfr (b : Fin 2) : flagRead L b = NativeSG.flagRead L b := by
    funext out inp
    simp only [flagRead, NativeSG.flagRead, LocalChecks13.ite_decider]
  have ho (B : Matrix L L ℂ) (v : V) (b : Fin 2) :
      binaryOutcome L B v b = NativeSG.binaryOutcome L B v b := by
    simp only [binaryOutcome, NativeSG.binaryOutcome, hfr, hlf, hcopy, hU, hfi,
      LocalChecks13.mul_fintype]
  have hh := NativeSG.proved L
  constructor
  · obtain ⟨B,hB⟩ := hh.1
    exact ⟨B, (hb B).mpr hB⟩
  · intro B hB v
    have h := hh.2 B ((hb B).mp hB) v
    refine ⟨?_, ?_, ?_⟩
    · simpa only [isUnitary, NativeSG.isUnitary, hU,
        LocalChecks13.mul_fintype, LocalChecks13.one_decider] using h.1
    · intro b
      have hbranch := h.2.1 b
      by_cases hb : b = 0
      · simp only [ite_eq_left hb] at hbranch ⊢
        exact (NativeSG.sandwich_iff_irrel _ _ _ _ _ _ _ _ _ _ _ _
          (hU B v) hP hi (hA v)).mpr hbranch
      · simp only [ite_eq_right hb] at hbranch ⊢
        exact (NativeSG.sandwich_iff_irrel _ _ _ _ _ _ _ _ _ _ _ _
          (hU B v) (NativeSG.complement_irrel _ _ _ _ hP) hi
          (NativeSG.complement_irrel _ _ _ _ (hA v))).mpr hbranch
    · intro b
      have hbranch := h.2.2 b
      by_cases hb : b = 0
      · simp only [ite_eq_left hb] at hbranch ⊢
        exact (NativeSG.output_iff_irrel _ _ _ _ _ _ _ _
          (ho B v b) hi (hA v)).mpr hbranch
      · simp only [ite_eq_right hb] at hbranch ⊢
        exact (NativeSG.output_iff_irrel _ _ _ _ _ _ _ _
          (ho B v b) hi (NativeSG.complement_irrel _ _ _ _ (hA v))).mpr hbranch




theorem BinaryLudersVerifierAndCompletionDistinction : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
let B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
let avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
let membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
let outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let J : V → Finset G := fun v => if v.2 = 2 then H else Finset.univ
let alphabet : O → Finset G := fun i =>
  match i with
  | Sum.inl (Sum.inl _) => Finset.univ
  | Sum.inl (Sum.inr v) => J v
  | Sum.inr _ => H
let Ancilla : O → Type := fun i => {s : G // s ∈ alphabet i}
let amplitude : (i : O) → Ancilla i → Complex := fun i s =>
  match i with
  | Sum.inl (Sum.inr v) =>
    Complex.ofReal ((Real.sqrt (Finset.card (J v) : Real))⁻¹)
  | _ => if Subtype.val s = 1 then 1 else 0
let fluxEdges : F → List (E × Bool) := fun p =>
  let y := p.2
  if p.1 = 0 then
    [(Sum.inl (0, Fin.castSucc y), false),
     (Sum.inr (0, y), false),
     (Sum.inl (0, Fin.succ y), true)]
  else if p.1 = 1 then
    [(Sum.inl (1, Fin.castSucc y), false),
     (Sum.inr (1, y), false),
     (Sum.inl (1, Fin.succ y), true),
     (Sum.inr (0, y), true)]
  else
    [(Sum.inl (2, Fin.castSucc y), false),
     (Sum.inl (2, Fin.succ y), true),
     (Sum.inr (1, y), true)]
let vertexEdges : V → List (E × Bool) := fun v =>
  [(Sum.inl (Fin.castSucc v.1, v.2), false),
   (Sum.inl (Fin.succ v.1, v.2), true)] ++
  (if v.2 = 0 then [(Sum.inr (v.1, 0), true)]
   else if v.2 = 1 then
     [(Sum.inr (v.1, 0), false), (Sum.inr (v.1, 1), true)]
   else [(Sum.inr (v.1, 1), false)])
let controls : O → List (E × Bool) := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => fluxEdges p
  | Sum.inl (Sum.inr v) => vertexEdges v
  | Sum.inr x => [(Sum.inl (x, 2), false)]
let gate : (i : O) → E × Bool →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i t out inp =>
  match i with
  | Sum.inl (Sum.inl _) =>
    if out.1 = inp.1 ∧ Subtype.val out.2 = Subtype.val inp.2 *
        (if t.2 then (inp.1 t.1)⁻¹ else inp.1 t.1) then 1 else 0
  | Sum.inl (Sum.inr _) =>
    if out.2 = inp.2 ∧ out.1 = Function.update inp.1 t.1
        (if t.2 then Subtype.val inp.2 * inp.1 t.1
         else inp.1 t.1 * (Subtype.val inp.2)⁻¹) then 1 else 0
  | Sum.inr _ =>
    if out.1 = inp.1 ∧ Subtype.val out.2 =
        Subtype.val inp.2 * (if inp.1 t.1 ∈ H then 1 else a) then 1 else 0
let circuit : (i : O) → Matrix (C × Ancilla i) (C × Ancilla i) Complex :=
  fun i => List.foldl (fun U t => gate i t * U) 1 (controls i)
let zero : (i : O) → Ancilla i := fun i =>
  ⟨1, by cases i with
    | inl j => cases j with
      | inl p => exact Finset.mem_univ 1
      | inr v =>
        change (1 : G) ∈ (if v.2 = 2 then H else Finset.univ)
        split
        · simp [H]
        · exact Finset.mem_univ 1
    | inr x => simp [alphabet, H]⟩
let Operator := Matrix C C Complex
let isUnitary : {n : Type} → [Fintype n] → [DecidableEq n] →
    Matrix n n Complex → Prop := fun U =>
  Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
let Bases := (i : O) → Matrix (Ancilla i) (Ancilla i) Complex
let validBasis : Bases → Prop := fun basis =>
  (∀ i : O, isUnitary (basis i)) ∧
  (∀ (i : O) (s : Ancilla i), basis i s (zero i) = amplitude i s) ∧
  (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
  (∀ x : Fin 3, basis (Sum.inr x) = 1)
let initialEmbedding : (i : O) → Matrix (C × Ancilla i) C Complex :=
  fun i out inp => if out = (inp, zero i) then 1 else 0
let read : (i : O) → Ancilla i → Matrix C (C × Ancilla i) Complex :=
  fun i s out inp => if inp = (out, s) then 1 else 0
let liftBasis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
let coherent : Bases → (i : O) →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun basis i =>
  Matrix.conjTranspose (liftBasis i (basis i)) * circuit i * liftBasis i (basis i)
let fine : Bases → (i : O) → Ancilla i → Operator := fun basis i s =>
  read i s * coherent basis i * initialEmbedding i
let order : List O := Finset.toList Finset.univ
let FineRecord := (i : O) → Ancilla i
let counted : Bases → FineRecord → Operator := fun basis κ =>
  List.foldl (fun U i => fine basis i (κ i) * U) 1 order
let BinaryRecord := O → Fin 2
let joint : BinaryRecord → Operator := fun κ =>
  List.foldl (fun U i =>
    (if κ i = 0 then outputChecks i else 1 - outputChecks i) * U) 1 order
let P : Operator := VM * Matrix.conjTranspose VM
let subgroupZero : (L : Subgroup G) → L := fun L => ⟨1, L.one_mem⟩
let subgroupAmplitude : (L : Subgroup G) → Complex := fun L =>
  Complex.ofReal ((Real.sqrt (Fintype.card L : Real))⁻¹)
let validSubgroupBasis : (L : Subgroup G) → Matrix L L Complex → Prop :=
  fun L B => isUnitary B ∧ ∀ s : L, B s (subgroupZero L) = subgroupAmplitude L
let subgroupInitialize : (L : Subgroup G) → Matrix (C × L) C Complex :=
  fun L out inp => if out = (inp, subgroupZero L) then 1 else 0
let subgroupLift : (L : Subgroup G) → Matrix L L Complex →
    Matrix (C × L) (C × L) Complex := fun L B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
let controlledGauge : (L : Subgroup G) → V → Matrix (C × L) (C × L) Complex :=
  fun L v out inp =>
    if out.2 = inp.2 ∧ out.1 = action v (Subtype.val inp.2) inp.1 then 1 else 0
let subgroupCoherent : (L : Subgroup G) → Matrix L L Complex → V →
    Matrix (C × L) (C × L) Complex := fun L B v =>
  Matrix.conjTranspose (subgroupLift L B) * controlledGauge L v * subgroupLift L B
let subgroupAverage : (L : Subgroup G) → V → Operator := fun L v out inp =>
  (Fintype.card L : Complex)⁻¹ * Finset.sum Finset.univ (fun s : L =>
    if out = action v (Subtype.val s) inp then 1 else 0)
let subgroupZeroProjector : (L : Subgroup G) → Matrix (C × L) (C × L) Complex :=
  fun L out inp => if out = inp ∧ inp.2 = subgroupZero L then 1 else 0
let liftFlag : (L : Subgroup G) → Matrix (C × L) (C × L) Complex →
    Matrix ((C × L) × Fin 2) ((C × L) × Fin 2) Complex :=
  fun L U out inp => if out.2 = inp.2 then U out.1 inp.1 else 0
let copyIndicator : (L : Subgroup G) →
    Matrix ((C × L) × Fin 2) ((C × L) × Fin 2) Complex :=
  fun L out inp =>
    if out.1 = inp.1 ∧ out.2 =
      (if inp.1.2 = subgroupZero L then inp.2 else if inp.2 = 0 then 1 else 0)
    then 1 else 0
let flagInitialize : (L : Subgroup G) → Matrix ((C × L) × Fin 2) C Complex :=
  fun L out inp => if out = ((inp, subgroupZero L), 0) then 1 else 0
let flagRead : (L : Subgroup G) → Fin 2 →
    Matrix (C × L) ((C × L) × Fin 2) Complex :=
  fun L b out inp => if inp = (out, b) then 1 else 0
let binaryOutcome : (L : Subgroup G) → Matrix L L Complex → V → Fin 2 →
    Matrix (C × L) C Complex := fun L B v b =>
  flagRead L b *
    (Matrix.conjTranspose (liftFlag L (subgroupCoherent L B v)) *
      copyIndicator L * liftFlag L (subgroupCoherent L B v)) * flagInitialize L
((∃ basis : Bases, validBasis basis) ∧
  ∀ basis : Bases, validBasis basis →
    counted basis zero = P ∧ joint (fun _ => 0) = P ∧
    (Finset.sum Finset.univ (fun κ : FineRecord =>
      Matrix.conjTranspose (counted basis κ) * counted basis κ) = (1 : Operator)) ∧
    (Finset.sum Finset.univ (fun κ : BinaryRecord =>
      Matrix.conjTranspose (joint κ) * joint κ) = (1 : Operator))) ∧
(∀ L : Subgroup G,
  (∃ B : Matrix L L Complex, validSubgroupBasis L B) ∧
  ∀ B : Matrix L L Complex, validSubgroupBasis L B →
  ∀ v : V,
    let U := subgroupCoherent L B v
    let A := subgroupAverage L v
    isUnitary U ∧
    (∀ b : Fin 2,
      Matrix.conjTranspose U *
        (if b = 0 then subgroupZeroProjector L else 1 - subgroupZeroProjector L) * U *
          subgroupInitialize L =
        subgroupInitialize L * (if b = 0 then A else 1 - A)) ∧
    (∀ b : Fin 2,
      binaryOutcome L B v b = subgroupInitialize L * (if b = 0 then A else 1 - A)))

) :=
(by
  constructor
  · exact FreshExactReviewedFirstCheck
  · exact NativeSubgroupSecond)
