import Mathlib
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.RefinementToTheDesiredInstrument

open scoped Matrix
namespace UndecoratedSum
noncomputable section
variable {R H G : Type*} [Fintype R] [Fintype H] [Fintype G]
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def sumRows (f : (R × H) ≃ G) : Matrix H G Complex :=
  ∑ r, RefinedInstrument.row f r

theorem entry (f : (R × H) ≃ G) (h k : H) (s : R) :
    sumRows f h (f (s,k)) = if h = k then 1 else 0 := by
  by_cases hk : h = k
  · subst k
    simp [sumRows, Matrix.sum_apply, RefinedInstrument.row, RefinedInstrument.W,
      f.injective.eq_iff, Prod.mk.injEq, eq_comm]
  · simp [sumRows, Matrix.sum_apply, RefinedInstrument.row, RefinedInstrument.W,
      f.injective.eq_iff, Prod.mk.injEq, hk, Ne.symm hk]

theorem gram (f : (R × H) ≃ G) :
    sumRows f * (sumRows f).conjTranspose =
      (Fintype.card R : Complex) • (1 : Matrix H H Complex) := by
  ext h k
  rw [Matrix.mul_apply]
  calc
    (∑ g, sumRows f h g * (sumRows f).conjTranspose g k) =
        ∑ z : R × H, (if h = z.2 then (1 : Complex) else 0) *
          (if k = z.2 then 1 else 0) := by
      symm
      apply Fintype.sum_equiv f
      rintro ⟨r,u⟩
      simp only [Matrix.conjTranspose_apply, entry]
      by_cases hk : k = u <;> simp [hk]
    _ = ((Fintype.card R : Complex) • (1 : Matrix H H Complex)) h k := by
      by_cases hk : h = k
      · subst k; simp [Fintype.sum_prod_type, Matrix.one_apply]
      · simp [Fintype.sum_prod_type, Matrix.one_apply, hk, Ne.symm hk]
end
end UndecoratedSum
#print axioms UndecoratedSum.entry
#print axioms UndecoratedSum.gram

namespace UndecoratedInstanceAdapters
theorem swap_eq {α : Type*} (i j : DecidableEq α) (x y : α) :
    @Equiv.swap α i x y = @Equiv.swap α j x y := by
  have hij : i = j := Subsingleton.elim _ _
  cases hij
  rfl

theorem representative_card :
    Fintype.card {r : ActualCosetCoordinates.G // r ∈ ActualCosetCoordinates.Rset} = 3 := by
  rw [Fintype.card_coe]
  decide

theorem three_ne_one : (3 : Complex) ≠ 1 := by norm_num
end UndecoratedInstanceAdapters

namespace PhysicalModelBridges
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def subgroupLabelEquiv {G : Type*} [Group G] (S : Finset G) (H : Subgroup G)
    (hmem : ∀ g : G, g ∈ S ↔ g ∈ H) : {g : G // g ∈ S} ≃ H where
  toFun g := ⟨g.val, (hmem g.val).mp g.property⟩
  invFun h := ⟨h.val, (hmem h.val).mpr h.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem subgroupLabelEquiv_val {G : Type*} [Group G] (S : Finset G) (H : Subgroup G)
    (hmem : ∀ g : G, g ∈ S ↔ g ∈ H) (h : {g : G // g ∈ S}) :
    ((subgroupLabelEquiv S H hmem h : H) : G) = h.val := rfl


end
end PhysicalModelBridges

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


theorem UndecoratedKrausSumIsNotTheCosetUnitary : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H := {h : G // h ∈ ({1, a} : Finset G)}
let R : Finset G := {1, b, c}
let J : G → Matrix G H Complex := fun r g h =>
  if g = Subtype.val h * r then 1 else 0
let K : G → Matrix H G Complex := fun r => Matrix.conjTranspose (J r)
let S : Matrix H G Complex := Finset.sum R K
S * Matrix.conjTranspose S = (3 : Complex) • (1 : Matrix H H Complex) ∧
¬ (Matrix.conjTranspose S * S = (1 : Matrix G G Complex) ∧
    S * Matrix.conjTranspose S = (1 : Matrix H H Complex))
) :=
by
  classical
  intro G a b c H R J K S
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  have ha : a = ActualCosetCoordinates.a := by
    exact UndecoratedInstanceAdapters.swap_eq _ _ _ _
  have hb : b = ActualCosetCoordinates.b := by
    exact UndecoratedInstanceAdapters.swap_eq _ _ _ _
  have hc : c = ActualCosetCoordinates.c := by
    exact UndecoratedInstanceAdapters.swap_eq _ _ _ _
  let RR := {r : G // r ∈ R}
  let label : H ≃ ActualCosetCoordinates.H :=
    PhysicalModelBridges.subgroupLabelEquiv _ _ (fun g => by
      simpa only [ha, ActualCosetCoordinates.H, ActualCosetCoordinates.a, Finset.mem_insert, Finset.mem_singleton] using
        (EvaluatedMackeyLocal.s3_memH g).symm)
  let reps : RR ≃ ActualCosetCoordinates.R := {
    toFun := fun r => ⟨r.val, by simpa only [R, ActualCosetCoordinates.Rset, hb, hc, Finset.mem_insert, Finset.mem_singleton] using r.property⟩
    invFun := fun r => ⟨r.val, by simpa only [R, ActualCosetCoordinates.Rset, hb, hc, Finset.mem_insert, Finset.mem_singleton] using r.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let f : (RR × H) ≃ G :=
    (Equiv.prodCongr reps label).trans ActualCosetCoordinates.equivalence
  have hf (r : RR) (h : H) : f (r,h) = h.val * r.val := rfl
  have hK (r : RR) : K r.val = RefinedInstrument.row f r := by
    ext h g
    simp only [K, J, Matrix.conjTranspose_apply, RefinedInstrument.row, RefinedInstrument.W, hf, RefinedMackeyCoordinates.ite_classical]
    by_cases he : g = h.val * r.val <;> simp [he]
  have hS : S = UndecoratedSum.sumRows f := by
    change (∑ r ∈ R, K r) = _
    rw [← Finset.sum_coe_sort R K]
    exact Finset.sum_congr rfl (fun r _ => hK r)
  have cardR : Fintype.card RR = 3 := by
    rw [Fintype.card_congr reps]
    exact UndecoratedInstanceAdapters.representative_card
  have hgram : S * S.conjTranspose = (3 : Complex) • (1 : Matrix H H Complex) := by
    rw [hS, UndecoratedSum.gram, cardR]
    apply Matrix.ext; intro h k
    simp only [Matrix.smul_apply, Matrix.one_apply, RefinedMackeyCoordinates.ite_classical]
    rfl
  refine ⟨hgram, ?_⟩
  rintro ⟨_, hh⟩
  rw [hgram] at hh
  have hc := congrArg (fun A : Matrix H H Complex => A ⟨1, by simp⟩ ⟨1, by simp⟩) hh
  exact UndecoratedInstanceAdapters.three_ne_one (by simpa using hc)

#print axioms UndecoratedKrausSumIsNotTheCosetUnitary

theorem RootNativeClosed : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H := {h : G // h ∈ ({1, a} : Finset G)}
let R : Finset G := {1, b, c}
let J : G → Matrix G H Complex := fun r g h =>
  if g = Subtype.val h * r then 1 else 0
let K : G → Matrix H G Complex := fun r => Matrix.conjTranspose (J r)
let S : Matrix H G Complex := Finset.sum R K
S * Matrix.conjTranspose S = (3 : Complex) • (1 : Matrix H H Complex) ∧
¬ (Matrix.conjTranspose S * S = (1 : Matrix G G Complex) ∧
    S * Matrix.conjTranspose S = (1 : Matrix H H Complex))
) := @UndecoratedKrausSumIsNotTheCosetUnitary
#print axioms RootNativeClosed
