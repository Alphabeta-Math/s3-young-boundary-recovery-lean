import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.QutritCosetReadoutIsUnitary
import Proofs.RefinementToTheDesiredInstrument

/-
Integration of the four returned helper checks: no repair was necessary.
Source: english/physical-construction.tex:296-326, Example 3.12 (no numbered
proof steps), article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1.
This proof preserves the article method and every reviewed conjunct.
The coordinator route is realized through the two compiled project suppliers;
only their needed matrix/basis and subgroup-carrier connections are checked.
External supporting proof actually used indirectly by the qutrit supplier:
EuclideanSpace.piLpCongrLeft_single, mathlib4 revision
048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0,
https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/Analysis/InnerProductSpace/PiL2.lean#L337
It supplies hu, consumed by shift_matches on the entire Euclidean basis.
The local helpers below are internal proof artifacts, not external suppliers.
No externalLeanVerifications or different-version artifacts were supplied.
All imports are from the controller-provided existing compiled closure.
-/
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace CoarsePhase
noncomputable section
open scoped BigOperators

-- Symbolic coordinate calculations keep finite matrix sums unexpanded.
def ket {ι : Type*} [DecidableEq ι] (p : ι) : ι → Complex :=
  fun x => if x = p then 1 else 0

def density {ι : Type*} (v : ι → Complex) : Matrix ι ι Complex :=
  fun x y => v x * star (v y)

theorem shift_matches {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ZMod 3)
    (u : (EuclideanSpace Complex (ι × ZMod 3)) ≃ₗᵢ[Complex]
      (EuclideanSpace Complex (ι × ZMod 3)))
    (hu : ∀ x z, u (EuclideanSpace.single (x, z) 1) =
      EuclideanSpace.single (x, z + f x) 1) :
    Matrix.toEuclideanLin (fun p q : ι × ZMod 3 =>
      if p = (q.1, q.2 + f q.1) then (1 : Complex) else 0) = u.toLinearMap := by
  apply (EuclideanSpace.basisFun (ι × ZMod 3) Complex).toBasis.ext
  intro q
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change _ = u (EuclideanSpace.single q 1)
  rw [hu q.1 q.2]
  ext p
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single,
    PiLp.ofLp_single, PiLp.single_apply]

theorem shift_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ZMod 3)
    (u : (EuclideanSpace Complex (ι × ZMod 3)) ≃ₗᵢ[Complex]
      (EuclideanSpace Complex (ι × ZMod 3)))
    (hu : ∀ x z, u (EuclideanSpace.single (x, z) 1) =
      EuclideanSpace.single (x, z + f x) 1) (x : ι) :
    Matrix.mulVec (fun p q : ι × ZMod 3 =>
      if p = (q.1, q.2 + f q.1) then (1 : Complex) else 0)
      (fun p : ι × ZMod 3 => ket x p.1 * (if p.2 = 0 then 1 else 0)) =
    ket (x, f x) := by
  have h := congrArg (fun L => L (EuclideanSpace.single (x, 0) 1))
    (shift_matches f u hu)
  change _ = u (EuclideanSpace.single (x, 0) 1) at h
  rw [hu, zero_add] at h
  funext p
  have hc := congrArg (fun v : EuclideanSpace Complex (ι × ZMod 3) => v p) h
  have hp : (fun p : ι × ZMod 3 => ket x p.1 * (if p.2 = 0 then 1 else 0)) =
      (fun p => if p = (x, 0) then 1 else 0) := by
    funext p
    by_cases h1 : p.1 = x <;> by_cases h2 : p.2 = 0 <;> simp [ket, Prod.ext_iff, h1, h2]
  rw [hp]
  change Matrix.mulVec (fun p q : ι × ZMod 3 =>
      if p = (q.1, q.2 + f q.1) then (1 : Complex) else 0)
      (Pi.single (x, 0) 1) p = (Pi.single (x, f x) (1 : Complex) : (ι × ZMod 3) → Complex) p at hc
  have hv : (Pi.single (x, 0) (1 : Complex) : (ι × ZMod 3) → Complex) =
      (fun p => if p = (x, 0) then 1 else 0) := by
    funext p
    simp [Pi.single_apply]
  rw [hv] at hc
  simpa only [Pi.single_apply, ket] using hc

theorem diagonal_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (p : ι) :
    Matrix.mulVec (fun x y : ι => if x = y ∧ x ∈ S then (1 : Complex) else 0)
      (ket p) = if p ∈ S then ket p else 0 := by
  funext x
  by_cases hp : p ∈ S <;> by_cases hx : x = p <;>
    simp [Matrix.mulVec, dotProduct, ket, hp, hx]

def pointProjector {ι : Type*} [DecidableEq ι] (t : ι) : Matrix ι ι Complex :=
  fun i j => if i = t ∧ j = t then 1 else 0

theorem diagonal_read {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι Complex) (x y : ι) :
    (∑ t : ι,
      pointProjector t * ρ *
        Matrix.conjTranspose (pointProjector t)) x y =
    if x = y then ρ x x else 0 := by
  by_cases h : x = y
  · subst y
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      pointProjector, ite_and, eq_comm]
  · simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      pointProjector, ite_and, eq_comm, h]

theorem fine_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ι) (hpq : p ≠ q) (α β : Complex) :
    let ψ := α • ket p + β • ket q
    let fine : Matrix ι ι Complex → Matrix ι ι Complex := fun ρ =>
      ∑ t : ι, pointProjector t * ρ *
        Matrix.conjTranspose (pointProjector t)
    fine (density ψ) =
      (α * star α) • density (ket p) + (β * star β) • density (ket q) ∧
    (α ≠ 0 → β ≠ 0 → fine (density ψ) ≠ density ψ) := by
  intro ψ fine
  have entry (x y : ι) : fine (density ψ) x y =
      if x = y then density ψ x x else 0 := diagonal_read _ x y
  constructor
  · ext x y
    rw [entry]
    by_cases hx : x = p <;> by_cases hq : x = q <;>
      by_cases hy : y = p <;> by_cases hyq : y = q <;>
      by_cases hxy : x = y <;>
      simp_all [ψ, density, ket, Pi.smul_apply, smul_eq_mul]
  · intro hα hβ he
    have h := congrArg (fun A : Matrix ι ι Complex => A p q) he
    rw [entry] at h
    have hz : α * star β = 0 := by
      simpa [ψ, density, ket, hpq, Ne.symm hpq] using h.symm
    exact (mul_ne_zero hα (star_ne_zero.mpr hβ)) hz

theorem subtype_sum {ι A : Type*} [AddCommMonoid A] (S : Finset ι)
    [Fintype {x : ι // x ∈ S}] (f : ι → A) :
    (∑ x : {x : ι // x ∈ S}, f x.val) = ∑ x ∈ S, f x := by
  exact (Finset.sum_subtype S (fun _ => Iff.rfl) f).symm

end
end CoarsePhase

theorem CoarsePhase.canonical : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let M := {h : G // h ∈ H}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let J : G → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * r then 1 else 0
let K : G → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
let ket : G → G → Complex := fun g x => if x = g then 1 else 0
let jointKet : (G × ZMod 3) → (G × ZMod 3) → Complex :=
  fun p q => if q = p then 1 else 0
let prepare : (G → Complex) → (G × ZMod 3) → Complex :=
  fun v p => v p.1 * (if p.2 = 0 then 1 else 0)
let labelsCosets : (G → ZMod 3) → Prop := fun f =>
  ∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y
let U : (G → ZMod 3) → Matrix (G × ZMod 3) (G × ZMod 3) Complex :=
  fun f p q => if p = (q.1, q.2 + f q.1) then 1 else 0
let Q : G → Matrix G G Complex := fun r x y =>
  if x = y ∧ x ∈ rightCoset r then 1 else 0
let D : G → Matrix G G Complex := fun t x y =>
  if x = t ∧ y = t then 1 else 0
let density : (G → Complex) → Matrix G G Complex :=
  fun v x y => v x * star (v y)
let fineReadout : Matrix G G Complex → Matrix G G Complex := fun ρ =>
  Finset.sum Finset.univ (fun t : G => D t * ρ * Matrix.conjTranspose (D t))
Finset.biUnion R rightCoset = Finset.univ ∧
(∀ r : G, r ∈ R → ∀ s : G, s ∈ R → r ≠ s →
  Disjoint (rightCoset r) (rightCoset s)) ∧
b ≠ a * b ∧
(∀ f : G → ZMod 3, labelsCosets f →
  f b = f (a * b) ∧
  ∀ α β : Complex,
    let ψ := α • ket b + β • ket (a * b)
    Matrix.mulVec (U f) (prepare ψ) =
      α • jointKet (b, f b) + β • jointKet (a * b, f b)) ∧
(∀ α β : Complex,
  let ψ := α • ket b + β • ket (a * b)
  (∀ r : G, r ∈ R → Matrix.mulVec (Q r) ψ = if r = b then ψ else 0) ∧
  fineReadout (density ψ) =
    (α * star α) • density (ket b) + (β * star β) • density (ket (a * b)) ∧
  (α ≠ 0 → β ≠ 0 → fineReadout (density ψ) ≠ density ψ)) ∧
Finset.sum R (fun r => Matrix.conjTranspose (K r) * K r) =
  (1 : Matrix G G Complex) ∧
(∀ r : G, r ∈ R → K r * Matrix.conjTranspose (K r) =
  (1 : Matrix M M Complex))
) :=
(set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
by
  classical
  -- Example 3.12 has no numbered proof. Follow its common qutrit record,
  -- retained coarse amplitudes, lost fine off-diagonal entry, and coset Kraus
  -- identities. The endpoint is unchanged. The only coordinate departure
  -- is the checked adapter from the refinement supplier's subgroup carrier
  -- to the present finite-set carrier. Ordinary local lemmas keep sums symbolic.
  -- Actual registered suppliers: QutritCosetReadoutIsUnitary (basis action),
  -- ActualCosetCoordinates.equivalence and EvaluatedMackeyLocal.s3_memH
  -- (inside RefinementToTheDesiredInstrument's compiled closure), and
  -- RefinedInstrument.rows_complete. No externalLeanVerifications were supplied;
  -- no conditional or different-version artifact, Xiao theorem, or new plan ID
  -- is assumed here. The full-import matrix elaboration settings match that
  -- supplier and repair inference only. Standard mathlib infrastructure is at
  -- 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0.
  intro G a b c H R M rightCoset J K ket jointKet prepare labelsCosets U Q D density fineReadout
  have hne : b ≠ a * b := by decide +kernel
  have cover : Finset.biUnion R rightCoset = Finset.univ := by
    ext x
    fin_cases x <;> decide +kernel
  have disjoint : ∀ r : G, r ∈ R → ∀ s : G, s ∈ R → r ≠ s →
      Disjoint (rightCoset r) (rightCoset s) := by
    intro r hr s hs h
    fin_cases r <;> fin_cases s <;> revert hr hs h <;> decide +kernel
  have same : rightCoset b = rightCoset (a * b) := by decide +kernel
  have member_b : ∀ r : G, r ∈ R → (b ∈ rightCoset r ↔ r = b) := by
    intro r hr
    fin_cases r <;> revert hr <;> decide +kernel
  have member_ab : ∀ r : G, r ∈ R → (a * b ∈ rightCoset r ↔ r = b) := by
    intro r hr
    fin_cases r <;> revert hr <;> decide +kernel
  have coherent : ∀ f : G → ZMod 3, labelsCosets f →
      f b = f (a * b) ∧ ∀ α β : Complex,
      Matrix.mulVec (U f) (prepare (α • ket b + β • ket (a * b))) =
        α • jointKet (b, f b) + β • jointKet (a * b, f b) := by
    intro f hf
    have label := (hf b (a * b)).mpr same
    rcases QutritCosetReadoutIsUnitary.2 f hf with ⟨u, hu, _⟩
    have basis (x : G) : Matrix.mulVec (U f) (prepare (ket x)) =
        jointKet (x, f x) := CoarsePhase.shift_ket f u hu x
    refine ⟨label, ?_⟩
    intro α β
    have hp : prepare (α • ket b + β • ket (a * b)) =
        α • prepare (ket b) + β • prepare (ket (a * b)) := by
      funext p
      simp only [prepare, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      basis, basis, ← label]
  have measurements : ∀ α β : Complex,
      let ψ := α • ket b + β • ket (a * b)
      (∀ r : G, r ∈ R → Matrix.mulVec (Q r) ψ = if r = b then ψ else 0) ∧
      fineReadout (density ψ) =
        (α * star α) • density (ket b) + (β * star β) • density (ket (a * b)) ∧
      (α ≠ 0 → β ≠ 0 → fineReadout (density ψ) ≠ density ψ) := by
    intro α β ψ
    refine ⟨?_, CoarsePhase.fine_two b (a * b) hne α β⟩
    intro r hr
    change Matrix.mulVec (Q r) (α • ket b + β • ket (a * b)) = _
    have hb : Matrix.mulVec (Q r) (ket b) = if b ∈ rightCoset r then ket b else 0 :=
      CoarsePhase.diagonal_ket (rightCoset r) b
    have hab : Matrix.mulVec (Q r) (ket (a * b)) =
        if a * b ∈ rightCoset r then ket (a * b) else 0 :=
      CoarsePhase.diagonal_ket (rightCoset r) (a * b)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hb, hab]
    by_cases h : r = b
    · simp only [ite_eq_left ((member_b r hr).mpr h), ite_eq_left ((member_ab r hr).mpr h), ite_eq_left h]
      rfl
    · simp [h, mt (member_b r hr).mp h, mt (member_ab r hr).mp h]
  let RH := {r : G // r ∈ R}
  -- The registered supplier proves the subgroup is exactly {1,a}; transporting
  -- its actual coset bijection avoids re-proving the Mackey refinement.
  let hEquiv : M ≃ ActualCosetCoordinates.H :=
    { toFun := fun h => ⟨h.val, (EvaluatedMackeyLocal.s3_memH h.val).mpr
        (by simpa only [H, Finset.mem_insert, Finset.mem_singleton] using h.property)⟩
      invFun := fun h => ⟨h.val, by
        simpa only [H, Finset.mem_insert, Finset.mem_singleton] using
          (EvaluatedMackeyLocal.s3_memH h.val).mp h.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let rEquiv : RH ≃ ActualCosetCoordinates.R := Equiv.refl _
  let e : (RH × M) ≃ G :=
    (Equiv.prodCongr rEquiv hEquiv).trans ActualCosetCoordinates.equivalence
  have he (r : RH) (h : M) : e (r, h) = h.val * r.val := rfl
  have hk (r : RH) : K r.val = RefinedInstrument.row e r := by
    ext h g
    simp [K, J, Matrix.conjTranspose_apply, RefinedInstrument.row,
      RefinedInstrument.W, he]
  have complete : Finset.sum R (fun r => Matrix.conjTranspose (K r) * K r) =
      (1 : Matrix G G Complex) := by
    have hc := RefinedInstrument.rows_complete e
    simp_rw [← hk] at hc
    have hs : (∑ r : RH, Matrix.conjTranspose (K r.val) * K r.val) =
        ∑ r ∈ R, Matrix.conjTranspose (K r) * K r := by
      exact CoarsePhase.subtype_sum R (fun r : G => Matrix.conjTranspose (K r) * K r)
    rw [hs] at hc
    apply Matrix.ext
    intro x y
    have hv := congrArg (fun A : Matrix G G Complex => A x y) hc
    simpa only [Matrix.sum_apply, Matrix.one_apply, RefinedMackeyCoordinates.ite_classical] using hv
  have coisometry : ∀ r : G, r ∈ R → K r * Matrix.conjTranspose (K r) =
      (1 : Matrix M M Complex) := by
    intro r hr
    rw [hk ⟨r, hr⟩]
    ext h k
    simp [Matrix.mul_apply, RefinedInstrument.row, RefinedInstrument.W,
      Matrix.conjTranspose_apply, e.injective.eq_iff, Matrix.one_apply, eq_comm]
  exact ⟨cover, disjoint, hne, coherent, measurements, complete, coisometry⟩)

namespace CoarsePhase
noncomputable section
-- Presentation adapters: all decidability witnesses describe the same sets,
-- permutations and matrices. Enumeration witnesses are subsingletons.
lemma ite_decider {α : Sort*} (P : Prop) (x y : α) (d : Decidable P) :
    @ite α P d x y = @ite α P (Classical.propDecidable P) x y := by
  cases Subsingleton.elim d (Classical.propDecidable P)
  rfl
lemma insert_decider {α : Type*} (a : α) (s : Finset α) (d : DecidableEq α) :
    (letI : DecidableEq α := d; insert a s) = (letI : DecidableEq α := Classical.decEq α; insert a s) := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl
lemma image_decider {α β : Type*} (f : α → β) (s : Finset α) (d : DecidableEq β) :
    @Finset.image α β d f s = @Finset.image α β (Classical.decEq β) f s := by
  cases Subsingleton.elim d (Classical.decEq β)
  rfl
lemma biUnion_decider {α β : Type*} (s : Finset α) (f : α → Finset β)
    (d : DecidableEq β) :
    @Finset.biUnion α β d s f = @Finset.biUnion α β (Classical.decEq β) s f := by
  cases Subsingleton.elim d (Classical.decEq β)
  rfl
lemma swap_decider {α : Type*} (x y : α) (d : DecidableEq α) :
    @Equiv.swap α d x y = @Equiv.swap α (Classical.decEq α) x y := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl
lemma univ_fintype {α : Type*} [Finite α] (d : Fintype α) :
    @Finset.univ α d = @Finset.univ α (Fintype.ofFinite α) := by
  cases Subsingleton.elim d (Fintype.ofFinite α)
  rfl
lemma mul_fintype {α β γ : Type*} [Finite β]
    (P : Matrix α β Complex) (Q : Matrix β γ Complex) (d : Fintype β) :
    (letI : Fintype β := d; (P * Q : Matrix α γ Complex)) =
      (letI : Fintype β := Fintype.ofFinite β; (P * Q : Matrix α γ Complex)) := by
  cases Subsingleton.elim d (Fintype.ofFinite β)
  rfl
lemma mulVec_fintype {α β : Type*} [Finite β]
    (P : Matrix α β Complex) (d : Fintype β) :
    (letI : Fintype β := d; Matrix.mulVec P) =
      (letI : Fintype β := Fintype.ofFinite β; Matrix.mulVec P) := by
  cases Subsingleton.elim d (Fintype.ofFinite β)
  rfl
lemma one_decider {α : Type*} (d : DecidableEq α) :
    (letI : DecidableEq α := d; (1 : Matrix α α Complex)) =
      (letI : DecidableEq α := Classical.decEq α; (1 : Matrix α α Complex)) := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl
end
end CoarsePhase

theorem CoarseCosetReadoutPreservesPhase : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let M := {h : G // h ∈ H}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let J : G → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * r then 1 else 0
let K : G → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
let ket : G → G → Complex := fun g x => if x = g then 1 else 0
let jointKet : (G × ZMod 3) → (G × ZMod 3) → Complex :=
  fun p q => if q = p then 1 else 0
let prepare : (G → Complex) → (G × ZMod 3) → Complex :=
  fun v p => v p.1 * (if p.2 = 0 then 1 else 0)
let labelsCosets : (G → ZMod 3) → Prop := fun f =>
  ∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y
let U : (G → ZMod 3) → Matrix (G × ZMod 3) (G × ZMod 3) Complex :=
  fun f p q => if p = (q.1, q.2 + f q.1) then 1 else 0
let Q : G → Matrix G G Complex := fun r x y =>
  if x = y ∧ x ∈ rightCoset r then 1 else 0
let D : G → Matrix G G Complex := fun t x y =>
  if x = t ∧ y = t then 1 else 0
let density : (G → Complex) → Matrix G G Complex :=
  fun v x y => v x * star (v y)
let fineReadout : Matrix G G Complex → Matrix G G Complex := fun ρ =>
  Finset.sum Finset.univ (fun t : G => D t * ρ * Matrix.conjTranspose (D t))
Finset.biUnion R rightCoset = Finset.univ ∧
(∀ r : G, r ∈ R → ∀ s : G, s ∈ R → r ≠ s →
  Disjoint (rightCoset r) (rightCoset s)) ∧
b ≠ a * b ∧
(∀ f : G → ZMod 3, labelsCosets f →
  f b = f (a * b) ∧
  ∀ α β : Complex,
    let ψ := α • ket b + β • ket (a * b)
    Matrix.mulVec (U f) (prepare ψ) =
      α • jointKet (b, f b) + β • jointKet (a * b, f b)) ∧
(∀ α β : Complex,
  let ψ := α • ket b + β • ket (a * b)
  (∀ r : G, r ∈ R → Matrix.mulVec (Q r) ψ = if r = b then ψ else 0) ∧
  fineReadout (density ψ) =
    (α * star α) • density (ket b) + (β * star β) • density (ket (a * b)) ∧
  (α ≠ 0 → β ≠ 0 → fineReadout (density ψ) ≠ density ψ)) ∧
Finset.sum R (fun r => Matrix.conjTranspose (K r) * K r) =
  (1 : Matrix G G Complex) ∧
(∀ r : G, r ∈ R → K r * Matrix.conjTranspose (K r) =
  (1 : Matrix M M Complex))
) :=
(by
  -- The reviewed letI changes computational witnesses. Normalize those witnesses
  -- and use type-aware congruence for the H carrier; every mathematical
  -- object and every conjunct remains the exact independently reviewed one.
  have h := CoarsePhase.canonical
  dsimp only at h ⊢
  simp only [CoarsePhase.ite_decider, CoarsePhase.insert_decider,
    CoarsePhase.image_decider, CoarsePhase.biUnion_decider,
    CoarsePhase.swap_decider, CoarsePhase.univ_fintype,
    CoarsePhase.mul_fintype, CoarsePhase.mulVec_fintype,
    CoarsePhase.one_decider] at h ⊢
  convert h using 1
  congr! (config := {typeEqs := true, transparency := .default}))

#print axioms CoarseCosetReadoutPreservesPhase
#print axioms CoarsePhase.canonical
#print axioms CoarsePhase.shift_matches
#print axioms CoarsePhase.shift_ket
#print axioms QutritCosetReadoutIsUnitary
#print axioms ActualCosetCoordinates.equivalence
#print axioms RefinedInstrument.rows_complete
#print axioms EvaluatedMackeyLocal.s3_memH
