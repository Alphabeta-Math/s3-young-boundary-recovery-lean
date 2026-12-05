import Proofs.LocalCheckExtractionAndResourceCount
import Proofs.CompletePhysicalQuantumInstrument
import Proofs.FiniteProjectiveMeasurement
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.TriangularFluxAncillaExtraction
import Proofs.VertexGaugePotentialActionAndEndpointOrbits
/- Proof provenance for the existing reviewed endpoint.
Source: english/trusted-verifier.tex, unnumbered proof of local extraction and
unnumbered binary Luders paragraph, lines 36–66 and 86–101. No numbered
Alphabeta steps are supplied for this argument. Read source/status-and-corrections.md;
its unrelated repeatability counterexample is not used, and no literature
error affecting this endpoint is alleged. The forward coherent U in U-adjoint P_b U E
is preserved exactly. The result concerns trusted ideal verifier circuits;
no noisy verifier or circuit fault distance is inferred, and no 43-gate cost
is assigned to the extra compute-copy-uncompute circuit.

Coordinator route followed: LCE63.basis_exists provides the witness only;
BLD.fine_zero and fine_complete hold for EVERY valid basis. LCE63.accepted_flux,
accepted_membership and accepted_of_flux_membership supply all actual accepted
checks, while LCE63.jointCheck_eq supplies the all-pass code projector.
LCE63.gates_unitary_all supplies each literal controlled gate. The local
FineReadout and SequentialInstrument arguments prove the full fine-record sum
using the actual local circuit isometries and an exact dependent-record
bijection. The binary sum uses CompleteInstrument13.seq_effect_complete with
the actual reverse chronological ordering and the registered output
self-adjoint/idempotent check proofs. Rejected Kraus operators are not assumed
to commute. The subgroup half reuses actual uniform_basis_exists,
coherent_unitary and binary_no_leakage with exactly the valid basis hypotheses.
FlagUncompute.flag_kraus is applied only after the literal coefficient/projector
adapters are proved. VertexOrbits13.action_inv, LocalChecks13.avg_selfAdjoint/
avg_idempotent, TriangleFlux.graph_unitary, LCE63.controlled_sandwich and the
uniform-column extension are reused inside that support with all subgroup
closure, inverse, nonemptiness, unitary and column hypotheses discharged.

externalLeanVerifications receipts were inspected and EVERY source/log SHA256
was compared with the recorded receipt before embedding their namespaces once.
ProjectionBlock source SHA256:
ea355728d794b6203c64263d09a152345d52dc76e690d12e75ef642ee662a98e.
Subgroup.lean SHA256:
f5207ef922a7afdf5f0590b2f32bd5000989d3cc19d8acc27cd658eed4e1d38e.
Coherent.lean.in SHA256:
8066b0f5ed7c5dbcd4515fca9d3167376d20c088eb51f46f5ee826a273014d32.
Checked aggregate CoherentCheck.lean SHA256:
bbfd540e323f89724a5fe159242abfba130ec9c7e7f9b720044de1c1cb36154d.
Flag.lean.in SHA256:
7b4751661bccb26115bdaad8b21e834172035553ff8bc35c99a349d1f1e4f21f.
Checked FlagCheck.lean SHA256:
5eef567a0185cfebdeb9103d970b5ff4aaaf2a14e50ef48d23fdb04195223476.
Sequential.lean source/standard-axiom receipt was additionally checked:
e5e36975476f748e9429166b8d6a7a908025f7de57e6621bf6280f72c9144a82.
Fine.lean is treated as source only and checked in this consumer; no prior
verification receipt for it is assumed. These are ordinary internal artifacts,
not new prerequisite IDs, installed imports, external proof credit or axioms.

Necessary elaboration departures: split the symbolic algebra into small named
lemmas, retain concrete intervals/filters symbolically, and identify Fintype
and Decidable instance choices pointwise using the registered adapters. The
final export replaces each reviewed local definition with its equal named
counterpart. These value-preserving adapters do not change an English or Lean
endpoint. All checks use the mandatory shared slot, Lean v4.36.0-rc2, -j1 and
timeouts starting after slot acquisition, with the existing compiled closure.
No upstream rebuild or different-version artifact is used. Exploratory failed
checks are retained in this workspace; compiler failures alone do not establish
a statement defect. No new prerequisite, statement correction or amendment,
remote write, publication or agent dispatch is requested.

Mathlib was searched in the pinned local checkout at
048fffa1dbcd080d3058fab41d8c188168595c22 (Apache-2.0).
Meaningful actual external uses: Matrix.conjTranspose_mul reverses finite
matrix products; Matrix.conjTranspose_mul_self_eq_zero under ComplexOrder
closes the zero-Gram no-leakage argument; Matrix.mul_kronecker_mul and
Matrix.conjTranspose_kronecker transport unitary identities to ancillary
lifts. All finite-index and proper-star hypotheses are supplied. The registered
LCE63 basis supplier already records its own orthonormal extension provenance.
No direct Xiao or Physlib theorem use is claimed for this endpoint.
-/
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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

def ReviewedEndpoint : Prop := (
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

)

section Export
set_option allowUnsafeReducibility true in
attribute [local reducible] Matrix

theorem BinaryLudersVerifierAndCompletionDistinction : ReviewedEndpoint :=
by
  delta ReviewedEndpoint
  intro G
  intro a
  have h_a : a = LCE63.a := by
    delta LCE63.a
    simp only [a, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  simp (config := {zeta := false, zetaDelta := false}) only [h_a]
  intro H
  have h_H : H = LCE63.H := by
    delta LCE63.H
    simp only [H, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  simp (config := {zeta := false, zetaDelta := false}) only [h_H]
  intro M
  intro V
  intro Q
  intro E
  intro C
  intro F
  intro I
  intro O
  intro z
  have h_z : z = LCE63.z := by
    delta LCE63.z
    funext g q e
    rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;>
    simp only [z, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  simp (config := {zeta := false, zetaDelta := false}) only [h_z]
  intro src
  have h_src : src = LCE63.src := by
    delta LCE63.src
    funext e
    rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;>
    simp only [src, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  simp (config := {zeta := false, zetaDelta := false}) only [h_src]
  intro tgt
  have h_tgt : tgt = LCE63.tgt := by
    delta LCE63.tgt
    funext e
    rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;>
    simp only [tgt, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  simp (config := {zeta := false, zetaDelta := false}) only [h_tgt]
  intro action
  have h_action : action = LCE63.action := by
    delta LCE63.action
    funext v s c e
    simp only [action, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  simp (config := {zeta := false, zetaDelta := false}) only [h_action]
  intro word
  have h_word : word = LCE63.word := by
    delta LCE63.word
    funext p c
    simp only [word, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  simp (config := {zeta := false, zetaDelta := false}) only [h_word]
  intro B
  have h_B : B = LCE63.B := by
    delta LCE63.B
    funext p c d
    simp only [B, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  simp (config := {zeta := false, zetaDelta := false}) only [h_B]
  intro avg
  have h_avg : avg = LCE63.avg := by
    delta LCE63.avg
    funext v S c d
    simp only [avg, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_avg]
  intro membership
  have h_membership : membership = LCE63.membership := by
    delta LCE63.membership
    funext x c d
    simp only [membership, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  simp (config := {zeta := false, zetaDelta := false}) only [h_membership]
  intro outputChecks
  have h_outputChecks : outputChecks = LCE63.outputChecks := by
    delta LCE63.outputChecks
    funext i
    rcases i with ((p | v) | x) <;>
    simp only [outputChecks, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  simp (config := {zeta := false, zetaDelta := false}) only [h_outputChecks]
  intro mixedTuples
  have h_mixedTuples : mixedTuples = LCE63.mixedTuples := by
    delta LCE63.mixedTuples
    simp only [mixedTuples, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_mixedTuples]
  intro VM
  have h_VM : VM = LCE63.VM := by
    delta LCE63.VM
    funext c h
    simp only [VM, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_VM]
  intro J
  have h_J : J = LCE63.J := by
    delta LCE63.J
    funext v
    simp only [J, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  simp (config := {zeta := false, zetaDelta := false}) only [h_J]
  intro alphabet
  have h_alphabet : alphabet = LCE63.alphabet := by
    delta LCE63.alphabet
    funext i
    rcases i with ((p | v) | x) <;>
    simp only [alphabet, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  simp (config := {zeta := false, zetaDelta := false}) only [h_alphabet]
  intro Ancilla
  intro amplitude
  have h_amplitude : amplitude = LCE63.amplitude := by
    delta LCE63.amplitude
    funext i s
    rcases i with ((p | v) | x) <;>
    simp only [amplitude, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  simp (config := {zeta := false, zetaDelta := false}) only [h_amplitude]
  intro fluxEdges
  have h_fluxEdges : fluxEdges = LCE63.fluxEdges := by
    delta LCE63.fluxEdges
    funext p
    simp only [fluxEdges, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  simp (config := {zeta := false, zetaDelta := false}) only [h_fluxEdges]
  intro vertexEdges
  have h_vertexEdges : vertexEdges = LCE63.vertexEdges := by
    delta LCE63.vertexEdges
    funext v
    simp only [vertexEdges, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  simp (config := {zeta := false, zetaDelta := false}) only [h_vertexEdges]
  intro controls
  have h_controls : controls = LCE63.controls := by
    delta LCE63.controls
    funext i
    rcases i with ((p | v) | x) <;>
    simp only [controls, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  simp (config := {zeta := false, zetaDelta := false}) only [h_controls]
  intro gate
  have h_gate : gate = LCE63.gate := by
    delta LCE63.gate
    funext i t out inp
    rcases i with ((p | v) | x) <;>
    simp only [gate, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_gate]
  intro circuit
  have h_circuit : circuit = LCE63.circuit := by
    delta LCE63.circuit
    funext i
    simp only [circuit, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_circuit]
  intro zero
  have h_zero : zero = BLD.zero := by
    delta BLD.zero
    funext i
    apply Subtype.ext
    rfl
  simp (config := {zeta := false, zetaDelta := false}) only [h_zero]
  intro Operator
  intro isUnitary
  have h_isUnitary : @isUnitary = @BLD.isUnitary := by
    delta BLD.isUnitary
    funext n inst inst U
    simp only [isUnitary, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_isUnitary]
  intro Bases
  intro validBasis
  have h_validBasis : validBasis = BLD.validBasis := by
    delta BLD.validBasis
    funext basis
    simp only [validBasis, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_validBasis]
  intro initialEmbedding
  have h_initialEmbedding : initialEmbedding = BLD.initialEmbedding := by
    delta BLD.initialEmbedding
    funext i out inp
    simp only [initialEmbedding, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_initialEmbedding]
  intro read
  have h_read : read = BLD.read := by
    delta BLD.read
    funext i s out inp
    simp only [read, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_read]
  intro liftBasis
  have h_liftBasis : liftBasis = BLD.liftBasis := by
    delta BLD.liftBasis
    funext i B out inp
    simp only [liftBasis, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_liftBasis]
  intro coherent
  have h_coherent : coherent = BLD.coherent := by
    delta BLD.coherent
    funext basis i
    simp only [coherent, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_coherent]
  intro fine
  have h_fine : fine = BLD.fine := by
    delta BLD.fine
    funext basis i s
    simp only [fine, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_fine]
  intro order
  have h_order : order = LCE63.order := by
    delta LCE63.order
    simp only [order, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_order]
  intro FineRecord
  intro counted
  have h_counted : counted = BLD.counted := by
    delta BLD.counted
    funext basis k
    simp only [counted, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_counted]
  intro BinaryRecord
  intro joint
  have h_joint : joint = BLD.joint := by
    delta BLD.joint
    funext k
    simp only [joint, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_joint]
  intro P
  have h_P : P = BLD.P := by
    delta BLD.P
    simp only [P, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_P]
  intro subgroupZero
  have h_subgroupZero : subgroupZero = BLD.subgroupZero := by
    delta BLD.subgroupZero
    funext L
    simp only [subgroupZero, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_subgroupZero]
  intro subgroupAmplitude
  have h_subgroupAmplitude : subgroupAmplitude = BLD.subgroupAmplitude := by
    delta BLD.subgroupAmplitude
    funext L
    simp only [subgroupAmplitude, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_subgroupAmplitude]
  intro validSubgroupBasis
  have h_validSubgroupBasis : validSubgroupBasis = BLD.validSubgroupBasis := by
    delta BLD.validSubgroupBasis
    funext L B
    simp only [validSubgroupBasis, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_validSubgroupBasis]
  intro subgroupInitialize
  have h_subgroupInitialize : subgroupInitialize = BLD.subgroupInitialize := by
    delta BLD.subgroupInitialize
    funext L out inp
    simp only [subgroupInitialize, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_subgroupInitialize]
  intro subgroupLift
  have h_subgroupLift : subgroupLift = BLD.subgroupLift := by
    delta BLD.subgroupLift
    funext L B out inp
    simp only [subgroupLift, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_subgroupLift]
  intro controlledGauge
  have h_controlledGauge : controlledGauge = BLD.controlledGauge := by
    delta BLD.controlledGauge
    funext L v out inp
    simp only [controlledGauge, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_controlledGauge]
  intro subgroupCoherent
  have h_subgroupCoherent : subgroupCoherent = BLD.subgroupCoherent := by
    delta BLD.subgroupCoherent
    funext L B v
    simp only [subgroupCoherent, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_subgroupCoherent]
  intro subgroupAverage
  have h_subgroupAverage : subgroupAverage = BLD.subgroupAverage := by
    delta BLD.subgroupAverage
    funext L v out inp
    simp only [subgroupAverage, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_subgroupAverage]
  intro subgroupZeroProjector
  have h_subgroupZeroProjector : subgroupZeroProjector = BLD.subgroupZeroProjector := by
    delta BLD.subgroupZeroProjector
    funext L out inp
    simp only [subgroupZeroProjector, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_subgroupZeroProjector]
  intro liftFlag
  have h_liftFlag : liftFlag = BLD.liftFlag := by
    delta BLD.liftFlag
    funext L U out inp
    simp only [liftFlag, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_liftFlag]
  intro copyIndicator
  have h_copyIndicator : copyIndicator = BLD.copyIndicator := by
    delta BLD.copyIndicator
    funext L out inp
    simp only [copyIndicator, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_copyIndicator]
  intro flagInitialize
  have h_flagInitialize : flagInitialize = BLD.flagInitialize := by
    delta BLD.flagInitialize
    funext L out inp
    simp only [flagInitialize, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_flagInitialize]
  intro flagRead
  have h_flagRead : flagRead = BLD.flagRead := by
    delta BLD.flagRead
    funext L b out inp
    simp only [flagRead, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_flagRead]
  intro binaryOutcome
  have h_binaryOutcome : binaryOutcome = BLD.binaryOutcome := by
    delta BLD.binaryOutcome
    funext L B v b
    simp only [binaryOutcome, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  simp (config := {zeta := false, zetaDelta := false}) only [h_binaryOutcome]
  have h := BLD.proved
  unfold BLD.conclusion at h
  simp only [BLD.isUnitary, LocalChecks13.mul_fintype, LocalChecks13.one_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' first
    | exact Subsingleton.elim _ _
    | rfl
    | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
    | split

end Export

theorem FreshReviewedCheck : (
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

) := @BinaryLudersVerifierAndCompletionDistinction

#print axioms BinaryLudersVerifierAndCompletionDistinction
#print axioms FreshReviewedCheck
#print axioms BLD.proved
