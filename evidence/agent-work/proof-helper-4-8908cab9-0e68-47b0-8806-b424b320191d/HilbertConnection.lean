import Proofs.UniqueFlatPotentialReconstruction
import Proofs.EndpointOrbitSizesAndAmplitudes
import Mathlib.Algebra.Star.BigOperators

/- Assigned connection check only; definitions and proofs extracted unchanged
from the retained FinalCheck.lean. Article: physical-construction.tex,
Theorem 3.5 unnumbered orbit paragraph, revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1, equations (5)-(6).
No numbered proof steps or translation review are introduced.
The sole presentation departure is isolating normalization/Hilbert helpers.
-/
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace VertexOrbits13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def H : Finset G := {1, a}
abbrev V := Fin 2 × Fin 3
abbrev Q := V → G
abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev C := E → G
def permitted : Q → Prop := fun q => ∀ x : Fin 2, q (x, 2) ∈ H
def QH : Finset Q := Finset.filter permitted Finset.univ
/- The reviewed let-expression can synthesize a computational predicate
decider, while a named predicate uses the classical decider. Filter extensionality
connects these symbolically and avoids reducing the 6^6 tuple universe. -/
lemma filter_decider {α : Type*} (S : Finset α) (P : α → Prop) (d : DecidablePred P) :
    @Finset.filter α P d S =
      @Finset.filter α P (fun x => Classical.propDecidable (P x)) S := by
  ext x
  simp only [Finset.mem_filter]

abbrev M := {h : G // h ∈ H}
def z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
def src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
def tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y) else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
def A : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
def act : Q → Q → Q := fun t q v => t v * q v
def allowed : V → G → Prop := fun v s => v.2 = 2 → s ∈ H
def top : C → Prop := fun c => ∀ x : Fin 3, c (Sum.inl (x, 2)) ∈ H
def flat : C → Prop := fun c => ∀ y : Fin 2,
  c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹ = 1 ∧
  c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹ = 1 ∧
  c (Sum.inl (2, Fin.castSucc y)) * (c (Sum.inl (2, Fin.succ y)))⁻¹ *
      (c (Sum.inr (1, y)))⁻¹ = 1
def ket : C → C → Complex := fun c d => if c = d then 1 else 0
def innerC : (C → Complex) → (C → Complex) → Complex := fun ψ φ =>
  Finset.sum Finset.univ (fun c => star (ψ c) * φ c)
def bG : G → C → Complex := fun g c =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Q => ket (z g q) c)
def bM : M → C → Complex := fun h c =>
  (1 / 72 : Complex) * Finset.sum QH (fun q => ket (z (Subtype.val h) q) c)
def VG : (G → Complex) → C → Complex := fun f c =>
  Finset.sum Finset.univ (fun g => f g * bG g c)
def VM : (M → Complex) → C → Complex := fun f c =>
  Finset.sum Finset.univ (fun h => f h * bM h c)
def avg : V → Finset G → (C → Complex) → C → Complex := fun v J ψ c =>
  (Finset.card J : Complex)⁻¹ * Finset.sum J (fun s => ψ (A v s⁻¹ c))
def inputFixed : (C → Complex) → Prop := fun ψ =>
  (∀ c, ¬ flat c → ψ c = 0) ∧ ∀ v, avg v Finset.univ ψ = ψ
def outputFixed : (C → Complex) → Prop := fun ψ =>
  (∀ c, ¬ flat c → ψ c = 0) ∧
  (∀ c, ¬ top c → ψ c = 0) ∧
  ∀ v, avg v (if v.2 = 2 then H else Finset.univ) ψ = ψ

/- Coordinate adapter to the registered reconstruction proof. The English
argument uses curried horizontal/vertical arrays, while the reviewed endpoint
uses a function on a sum of edge indices. This equivalence changes only the
representation, not the physical configuration. -/
def pack (w : FlatPotentialReconstruction.Configuration G) : C :=
  fun e => match e with
    | .inl (x,y) => w.1 x y
    | .inr (x,y) => w.2 x y

def unpack (c : C) : FlatPotentialReconstruction.Configuration G :=
  (fun x y => c (.inl (x,y)), fun x y => c (.inr (x,y)))

lemma pack_unpack (c : C) : pack (unpack c) = c := by
  funext e
  cases e with
  | inl p => cases p; rfl
  | inr p => cases p; rfl

lemma unpack_pack (w : FlatPotentialReconstruction.Configuration G) :
    unpack (pack w) = w := rfl

lemma pack_injective : Function.Injective pack := by
  intro w w' h
  exact congrArg unpack h

lemma z_pack (g : G) (q : Q) :
    z g q = pack (FlatPotentialReconstruction.z (g, fun x y => q (x,y))) := by
  funext e
  cases e with
  | inl p => cases p; rfl
  | inr p => cases p; rfl

lemma flat_pack (w : FlatPotentialReconstruction.Configuration G) :
    flat (pack w) ↔ FlatPotentialReconstruction.flat w := Iff.rfl

lemma flat_z (g : G) (q : Q) : flat (z g q) := by
  rw [z_pack, flat_pack]
  exact FlatPotentialReconstruction.flat_z _

lemma joint_injective : Function.Injective (fun p : G × Q => z p.1 p.2) := by
  intro p p' h
  have he := FlatPotentialReconstruction.z_injective
    (pack_injective ((z_pack p.1 p.2).symm.trans (h.trans (z_pack p'.1 p'.2))))
  apply Prod.ext
  · exact congrArg (fun u : G × (Fin 2 → Fin 3 → G) => u.1) he
  · funext v
    exact congrFun (congrFun (congrArg Prod.snd he) v.1) v.2

lemma z_injective (g : G) : Function.Injective (z g) := by
  intro q q' h
  exact congrArg Prod.snd (@joint_injective (g,q) (g,q') h)

lemma mem_H_iff (g : G) : g ∈ H ↔ g ∈ OrbitSizes13.H := by
  simp [H, OrbitSizes13.H, a, OrbitSizes13.a]
lemma one_mem_H : (1 : G) ∈ H := by simp [H]
lemma mul_mem_H {g k : G} (hg : g ∈ H) (hk : k ∈ H) : g * k ∈ H := by
  exact (mem_H_iff _).mpr (OrbitSizes13.mul_mem_H
    ((mem_H_iff _).mp hg) ((mem_H_iff _).mp hk))
lemma inv_mem_H {g : G} (hg : g ∈ H) : g⁻¹ ∈ H := by
  exact (mem_H_iff _).mpr (OrbitSizes13.inv_mem_H ((mem_H_iff _).mp hg))

lemma row_holonomy (g : G) (q : Q) (y : Fin 3) :
    z g q (.inl (0,y)) * z g q (.inl (1,y)) * z g q (.inl (2,y)) = g := by
  simp [z, mul_assoc]

lemma ket_inner (c d : C) : innerC (ket c) (ket d) = if c = d then 1 else 0 := by
  classical
  simp [innerC, ket]

lemma basis_inner (g g' : G) (q q' : Q) :
    innerC (ket (z g q)) (ket (z g' q')) =
      if g = g' ∧ q = q' then 1 else 0 := by
  rw [ket_inner]
  have hh : z g q = z g' q' ↔ g = g' ∧ q = q' :=
    ⟨fun h => Prod.mk.inj (@joint_injective (g,q) (g',q') h),
      fun h => by rcases h with ⟨rfl,rfl⟩; rfl⟩
  simp only [hh]


lemma bG_z (g : G) (q : Q) : bG g (z g q) = 1/216 := by
  have heq : ∀ r : Q, z g r = z g q ↔ r = q := fun r =>
    ⟨fun h => z_injective g h, fun h => congrArg (z g) h⟩
  simp [bG, ket, heq]
lemma bG_zero (g : G) (c : C) (hc : ¬ ∃ q, z g q = c) : bG g c = 0 := by
  have heq : ∀ q : Q, z g q ≠ c := fun q h => hc ⟨q,h⟩
  simp [bG, ket, heq]
lemma bM_z (h : M) (q : Q) (hq : permitted q) : bM h (z h.val q) = 1/72 := by
  have heq : ∀ r : Q, z h.val r = z h.val q ↔ r = q := fun r =>
    ⟨fun he => z_injective h.val he, fun he => congrArg (z h.val) he⟩
  simp [bM, ket, heq, QH, hq]
lemma bM_zero (h : M) (c : C)
    (hc : ¬ ∃ q, permitted q ∧ z h.val q = c) : bM h c = 0 := by
  unfold bM
  have hz : ∀ q ∈ QH, ket (z h.val q) c = 0 := by
    intro q hq
    have hp : permitted q := (Finset.mem_filter.mp hq).2
    exact ite_eq_right (fun h => hc ⟨q,hp,h⟩)
  rw [Finset.sum_eq_zero hz, mul_zero]

lemma bG_value (g : G) (c : C) :
    bG g c = if ∃ q, z g q = c then 1/216 else 0 := by
  split_ifs with hc
  · obtain ⟨q,rfl⟩ := hc; exact bG_z g q
  · exact bG_zero g c hc
lemma bM_value (h : M) (c : C) :
    bM h c = if ∃ q, permitted q ∧ z h.val q = c then 1/72 else 0 := by
  split_ifs with hc
  · obtain ⟨q,hq,rfl⟩ := hc; exact bM_z h q hq
  · exact bM_zero h c hc


lemma bG_other (g k : G) (q : Q) :
    bG k (z g q) = if k = g then 1/216 else 0 := by
  by_cases hk : k = g
  · subst k; simp [bG_z]
  · rw [bG_zero]
    · simp [hk]
    · rintro ⟨r,hr⟩
      exact hk (congrArg Prod.fst (@joint_injective (k,r) (g,q) hr))
lemma bM_other (h k : M) (q : Q) (hq : permitted q) :
    bM k (z h.val q) = if k = h then 1/72 else 0 := by
  by_cases hk : k = h
  · subst k; simp [bM_z h q hq]
  · rw [bM_zero]
    · simp [hk]
    · rintro ⟨r,_,hr⟩
      exact hk (Subtype.ext (congrArg Prod.fst
        (@joint_injective (k.val,r) (h.val,q) hr)))
lemma VG_z (f : G → ℂ) (g : G) (q : Q) : VG f (z g q) = f g * (1/216) := by
  simp [VG, bG_other]
lemma VM_z (f : M → ℂ) (h : M) (q : Q) (hq : permitted q) :
    VM f (z h.val q) = f h * (1/72) := by
  simp [VM, bM_other h _ q hq]

def curryTuple : Q ≃ OrbitSizes13.Q := Equiv.curry (Fin 2) (Fin 3) G
lemma permitted_curry (q : Q) :
    permitted q ↔ curryTuple q ∈ OrbitSizes13.mixedTuples := by
  simp only [OrbitSizes13.mem_mixedTuples]
  exact forall_congr' (fun x => mem_H_iff (q (x,2)))
def restrictedCurry : {q : Q // q ∈ QH} ≃
    {q : OrbitSizes13.Q // q ∈ OrbitSizes13.mixedTuples} where
  toFun q := ⟨curryTuple q.val, (permitted_curry q.val).mp (Finset.mem_filter.mp q.property).2⟩
  invFun q := ⟨curryTuple.symm q.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (permitted_curry _).mpr (by simp)⟩⟩
  left_inv q := Subtype.ext (curryTuple.symm_apply_apply q.val)
  right_inv q := Subtype.ext (curryTuple.apply_symm_apply q.val)
lemma card_Q : Fintype.card Q = 46656 := by
  rw [Fintype.card_congr curryTuple, OrbitSizes13.card_Q]
  norm_num
lemma card_QH : QH.card = 5184 := by
  calc
    _ = Fintype.card {q : Q // q ∈ QH} := (Fintype.card_coe QH).symm
    _ = Fintype.card {q : OrbitSizes13.Q // q ∈ OrbitSizes13.mixedTuples} :=
      Fintype.card_congr restrictedCurry
    _ = OrbitSizes13.mixedTuples.card := Fintype.card_coe _
    _ = 5184 := OrbitSizes13.mixed_card_nat

lemma sum_delta {α β : Type*} [Fintype β] [DecidableEq β] (S : Finset α) (f : α → β) (F : β → ℂ) :
    (∑ b : β, (∑ a ∈ S, if f a = b then (1 : ℂ) else 0) * F b) =
      ∑ a ∈ S, F (f a) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp
lemma bG_sum (g : G) (F : C → ℂ) :
    (∑ c : C, bG g c * F c) = (1/216) * ∑ q : Q, F (z g q) := by
  simp only [bG, mul_assoc, ← Finset.mul_sum]
  rw [show (∑ c : C, (∑ q : Q, ket (z g q) c) * F c) = ∑ q : Q, F (z g q) from
    sum_delta (α := Q) (β := C) Finset.univ (z g) F]
lemma bM_sum (h : M) (F : C → ℂ) :
    (∑ c : C, bM h c * F c) = (1/72) * ∑ q ∈ QH, F (z h.val q) := by
  simp only [bM, mul_assoc, ← Finset.mul_sum]
  rw [show (∑ c : C, (∑ q ∈ QH, ket (z h.val q) c) * F c) = ∑ q ∈ QH, F (z h.val q) from
    sum_delta (α := Q) (β := C) QH (z h.val) F]
lemma star_bG (g : G) (c : C) : star (bG g c) = bG g c := by
  rw [bG_value]
  split_ifs <;> simp
lemma star_bM (h : M) (c : C) : star (bM h c) = bM h c := by
  rw [bM_value]
  split_ifs <;> simp
lemma inner_bG (g k : G) : innerC (bG g) (bG k) = if g = k then 1 else 0 := by
  unfold innerC
  simp only [star_bG]
  rw [bG_sum]
  simp only [bG_other]
  by_cases hk : k = g
  · subst k
    simp only [ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_Q]
    norm_num
  · simp [hk, Ne.symm hk]
lemma inner_bM (h k : M) : innerC (bM h) (bM k) = if h = k then 1 else 0 := by
  unfold innerC
  simp only [star_bM]
  rw [bM_sum]
  have hb : ∀ q ∈ QH, bM k (z h.val q) = if k = h then 1/72 else 0 :=
    fun q hq => bM_other h k q (Finset.mem_filter.mp hq).2
  simp_rw [Finset.sum_congr rfl hb]
  by_cases hk : k = h
  · subst k
    simp [card_QH]
    norm_num
  · simp [hk, Ne.symm hk]

/- Finite linear extension of orthonormal columns. This uses only symbolic
sums; no physical Hilbert-space basis universe is evaluated. -/
lemma orthonormal_linear {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι]
    (B : ι → β → ℂ)
    (hB : ∀ i j, (∑ b : β, star (B i b) * B j b) = if i = j then 1 else 0)
    (f k : ι → ℂ) :
    (∑ b : β, star (∑ i : ι, f i * B i b) * (∑ j : ι, k j * B j b)) =
      ∑ i : ι, star (f i) * k i := by
  classical
  simp only [star_sum, star_mul]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : ι, (star (f i) * k j) * (∑ b : β, star (B i b) * B j b) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      ring
    _ = _ := by
      simp only [hB]
      simp
lemma VG_isometry (f k : G → ℂ) :
    innerC (VG f) (VG k) = ∑ g : G, star (f g) * k g := by
  apply orthonormal_linear bG _ f k
  intro i j
  simpa only [innerC] using inner_bG i j
lemma VM_isometry (f k : M → ℂ) :
    innerC (VM f) (VM k) = ∑ h : M, star (f h) * k h := by
  apply orthonormal_linear bM _ f k
  intro i j
  simpa only [innerC] using inner_bM i j


end
end VertexOrbits13


theorem CheckedHilbertConnection : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let permitted : Q → Prop := fun q => ∀ x : Fin 2, q (x, 2) ∈ H
let QH : Finset Q := Finset.filter permitted Finset.univ
let M := {h : G // h ∈ H}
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
    if x = 0 then Option.none else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y) else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let A : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let act : Q → Q → Q := fun t q v => t v * q v
let allowed : V → G → Prop := fun v s => v.2 = 2 → s ∈ H
let top : C → Prop := fun c => ∀ x : Fin 3, c (Sum.inl (x, 2)) ∈ H
let flat : C → Prop := fun c => ∀ y : Fin 2,
  c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹ = 1 ∧
  c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹ = 1 ∧
  c (Sum.inl (2, Fin.castSucc y)) * (c (Sum.inl (2, Fin.succ y)))⁻¹ *
      (c (Sum.inr (1, y)))⁻¹ = 1
let ket : C → C → Complex := fun c d => if c = d then 1 else 0
let innerC : (C → Complex) → (C → Complex) → Complex := fun ψ φ =>
  Finset.sum Finset.univ (fun c => star (ψ c) * φ c)
let bG : G → C → Complex := fun g c =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Q => ket (z g q) c)
let bM : M → C → Complex := fun h c =>
  (1 / 72 : Complex) * Finset.sum QH (fun q => ket (z (Subtype.val h) q) c)
let VG : (G → Complex) → C → Complex := fun f c =>
  Finset.sum Finset.univ (fun g => f g * bG g c)
let VM : (M → Complex) → C → Complex := fun f c =>
  Finset.sum Finset.univ (fun h => f h * bM h c)
let avg : V → Finset G → (C → Complex) → C → Complex := fun v J ψ c =>
  (Finset.card J : Complex)⁻¹ * Finset.sum J (fun s => ψ (A v s⁻¹ c))
let inputFixed : (C → Complex) → Prop := fun ψ =>
  (∀ c, ¬ flat c → ψ c = 0) ∧ ∀ v, avg v Finset.univ ψ = ψ
let outputFixed : (C → Complex) → Prop := fun ψ =>
  (∀ c, ¬ flat c → ψ c = 0) ∧
  (∀ c, ¬ top c → ψ c = 0) ∧
  ∀ v, avg v (if v.2 = 2 then H else Finset.univ) ψ = ψ
(∀ (g g' : G) (q q' : Q),
  innerC (ket (z g q)) (ket (z g' q')) =
    if g = g' ∧ q = q' then 1 else 0) ∧
(∀ (g : G) (q : Q) (y : Fin 3),
  z g q (Sum.inl (0, y)) * z g q (Sum.inl (1, y)) *
    z g q (Sum.inl (2, y)) = g) ∧
(∀ f k : G → Complex,
  innerC (VG f) (VG k) = Finset.sum Finset.univ (fun g => star (f g) * k g)) ∧
(∀ f k : M → Complex,
  innerC (VM f) (VM k) = Finset.sum Finset.univ (fun h => star (f h) * k h))
) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact VertexOrbits13.basis_inner
  · exact VertexOrbits13.row_holonomy
  · exact VertexOrbits13.VG_isometry
  · simp only [VertexOrbits13.filter_decider]
    exact VertexOrbits13.VM_isometry

#print axioms VertexOrbits13.mem_H_iff
#print axioms VertexOrbits13.mul_mem_H
#print axioms VertexOrbits13.inv_mem_H
#print axioms VertexOrbits13.permitted_curry
#print axioms VertexOrbits13.restrictedCurry
#print axioms VertexOrbits13.card_Q
#print axioms VertexOrbits13.card_QH
#print axioms VertexOrbits13.bG_z
#print axioms VertexOrbits13.bM_z
#print axioms VertexOrbits13.basis_inner
#print axioms VertexOrbits13.row_holonomy
#print axioms VertexOrbits13.sum_delta
#print axioms VertexOrbits13.inner_bG
#print axioms VertexOrbits13.inner_bM
#print axioms VertexOrbits13.orthonormal_linear
#print axioms VertexOrbits13.VG_isometry
#print axioms VertexOrbits13.VM_isometry
#print axioms VertexOrbits13.filter_decider
#print axioms CheckedHilbertConnection
