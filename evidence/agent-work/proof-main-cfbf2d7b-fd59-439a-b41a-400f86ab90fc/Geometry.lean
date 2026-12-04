import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.EquivFin

namespace WidthRetry
noncomputable section
variable {G : Type*} [Group G]

/- Backward reconstruction from the fixed right boundary. This proves
orthogonality of distinct logical/potential configurations at every width. -/
lemma row_reconstruction {m : ℕ} (u v : Fin (m+1) → G)
    (hb : u (Fin.last m) = v (Fin.last m))
    (he : ∀ i : Fin m,
      u i.castSucc * (u i.succ)⁻¹ = v i.castSucc * (v i.succ)⁻¹) : u = v := by
  funext i
  induction i using Fin.reverseInduction with
  | last => exact hb
  | cast i ih =>
    have h := he i
    rw [ih] at h
    exact mul_right_cancel h

def vertexPotential (n : ℕ) (g : G) (q : Fin n × Fin 3 → G)
    (x : Fin (n+2)) (y : Fin 3) : G :=
  Fin.cases g (Fin.lastCases 1 (fun j : Fin n => q (j,y))) x

def configuration (n : ℕ) (g : G) (q : Fin n × Fin 3 → G) :
    Sum (Fin (n+1) × Fin 3) (Fin n × Fin 2) → G := fun edge =>
  match edge with
  | Sum.inl (x,y) => vertexPotential n g q x.castSucc y *
      (vertexPotential n g q x.succ y)⁻¹
  | Sum.inr (x,y) => q (x,y.castSucc) * (q (x,y.succ))⁻¹

lemma configuration_injective (n : ℕ) :
    Function.Injective (fun p : G × (Fin n × Fin 3 → G) =>
      configuration n p.1 p.2) := by
  intro ⟨g,q⟩ ⟨g',q'⟩ h
  have hu (y : Fin 3) : (fun x => vertexPotential n g q x y) =
      (fun x => vertexPotential n g' q' x y) := by
    apply row_reconstruction
    · simp only [vertexPotential, show Fin.last (n+1) = (Fin.last n).succ from rfl,
        Fin.cases_succ, Fin.lastCases_last]
    · intro i
      exact congrFun h (Sum.inl (i,y))
  have hg : g = g' := by
    have h := congrFun (hu 0) 0
    simpa [vertexPotential] using h
  have hq : q = q' := by
    funext ⟨x,y⟩
    have h := congrFun (hu y) x.castSucc.succ
    simpa [vertexPotential] using h
  exact Prod.ext hg hq

/- The article's forward recursion q₁=x₁⁻¹g, qⱼ=xⱼ⁻¹qⱼ₋₁
is equivalently an injective self-map of a finite top-row tuple space. -/
def prefixLabels (n : ℕ) (g : G) (q : Fin n → G) : Fin n → G :=
  fun i => Fin.cases g q i.castSucc * (q i)⁻¹

lemma prefixLabels_injective (n : ℕ) (g : G) :
    Function.Injective (prefixLabels n g) := by
  intro q q' h
  have hu : (Fin.cases g q : Fin (n+1) → G) = Fin.cases g q' := by
    funext i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have h := congrFun h i
      change Fin.cases g q i.castSucc * (q i)⁻¹ =
        Fin.cases g q' i.castSucc * (q' i)⁻¹ at h
      rw [ih] at h
      have hh := mul_left_cancel h
      simpa using hh
  funext i
  exact congrFun hu i.succ

lemma prefixLabels_bijective [Finite G] (n : ℕ) (g : G) :
    Function.Bijective (prefixLabels n g) :=
  (Finite.injective_iff_bijective).1 (prefixLabels_injective n g)


def topTransform (n : ℕ) (g : G) (q : Fin n × Fin 3 → G) : Fin n × Fin 3 → G :=
  fun p => if p.2 = 2 then prefixLabels n g (fun i => q (i,2)) p.1 else q p

lemma topTransform_bijective [Finite G] (n : ℕ) (g : G) :
    Function.Bijective (topTransform n g) := by
  apply Finite.injective_iff_bijective.1
  intro q q' h
  have ht : (fun i => q (i,2)) = (fun i => q' (i,2)) := by
    apply prefixLabels_injective n g
    funext i
    have hh := congrFun h (i,2)
    simpa [topTransform] using hh
  funext ⟨x,y⟩
  by_cases hy : y = 2
  · subst y
    exact congrFun ht x
  · have hh := congrFun h (x,y)
    simpa [topTransform, hy] using hh

@[simp] lemma lastCases_two {A : Type*} (a : A) (f : Fin 2 → A) :
    Fin.lastCases a f (2 : Fin 3) = a := Fin.lastCases_last

/- A direct finite equivalence isolates the n constrained top coordinates
from the 2n freely chosen lower coordinates; no configuration is enumerated. -/
def mixedTupleEquiv [Fintype G] [DecidableEq G] (n : ℕ) (H : Finset G) :
    {q : Fin n × Fin 3 → G // ∀ i, q (i,2) ∈ H} ≃
      (Fin n × Fin 2 → G) × (Fin n → {h : G // h ∈ H}) where
  toFun q := (fun p => q.val (p.1,p.2.castSucc), fun i => ⟨q.val (i,2),q.property i⟩)
  invFun p := ⟨fun xy => Fin.lastCases (p.2 xy.1).val (fun y => p.1 (xy.1,y)) xy.2,
    fun i => by
      dsimp only
      rw [lastCases_two]
      exact (p.2 i).property⟩
  left_inv q := by
    apply Subtype.ext
    funext ⟨x,y⟩
    refine Fin.lastCases ?_ (fun j => ?_) y <;> simp
  right_inv p := by
    apply Prod.ext
    · funext ⟨x,y⟩
      simp
    · funext x
      apply Subtype.ext
      simp

omit [Group G] in
lemma mixedTuple_card [Fintype G] [DecidableEq G] (n : ℕ) (H : Finset G) :
    (Finset.univ.filter (fun q : Fin n × Fin 3 → G => ∀ i, q (i,2) ∈ H)).card =
      Fintype.card G ^ (2*n) * H.card ^ n := by
  rw [← Fintype.card_coe]
  let e : {q : Fin n × Fin 3 → G //
      q ∈ Finset.univ.filter (fun q => ∀ i, q (i,2) ∈ H)} ≃
      {q : Fin n × Fin 3 → G // ∀ i, q (i,2) ∈ H} :=
    Equiv.subtypeEquivRight (fun _ => by simp)
  rw [Fintype.card_congr (e.trans (mixedTupleEquiv n H))]
  simp [Fintype.card_prod, Nat.mul_comm]

lemma selectedTuple_card [Fintype G] [DecidableEq G] (n : ℕ) (g : G) (H : Finset G) :
    (Finset.univ.filter (fun q : Fin n × Fin 3 → G =>
      ∀ i, prefixLabels n g (fun j => q (j,2)) i ∈ H)).card =
      Fintype.card G ^ (2*n) * H.card ^ n := by
  classical
  let e := Equiv.ofBijective (topTransform n g) (topTransform_bijective n g)
  have he : (Finset.univ.filter (fun q : Fin n × Fin 3 → G =>
      ∀ i, prefixLabels n g (fun j => q (j,2)) i ∈ H)).map e.toEmbedding =
      Finset.univ.filter (fun q : Fin n × Fin 3 → G => ∀ i, q (i,2) ∈ H) := by
    ext q
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a,ha,rfl⟩ i
      exact ha i
    · intro hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      intro i
      have hh := congrFun (e.apply_symm_apply q) (i,2)
      change topTransform n g (e.symm q) (i,2) = q (i,2) at hh
      have hh' : prefixLabels n g (fun j => e.symm q (j,2)) i = q (i,2) := by
        simpa [topTransform] using hh
      rw [hh']
      exact hq i
  rw [← Finset.card_map e.toEmbedding, he, mixedTuple_card]


lemma vertexPotential_castSucc (n : ℕ) (g : G) (q : Fin n × Fin 3 → G)
    (i : Fin (n+1)) (y : Fin 3) :
    vertexPotential n g q i.castSucc y = Fin.cases g (fun j => q (j,y)) i := by
  induction i using Fin.cases with
  | zero => simp [vertexPotential]
  | succ i => simp [vertexPotential, Fin.castSucc_succ]

lemma configuration_prefix (n : ℕ) (g : G) (q : Fin n × Fin 3 → G)
    (i : Fin n) (y : Fin 3) :
    configuration n g q (Sum.inl (i.castSucc,y)) =
      prefixLabels n g (fun j => q (j,y)) i := by
  simp only [configuration, vertexPotential_castSucc, prefixLabels]
  simp [vertexPotential]

lemma preliminary_card [Fintype G] [DecidableEq G] (n : ℕ) (g : G) (H : Finset G) :
    (Finset.univ.filter (fun q : Fin n × Fin 3 → G =>
      ∀ i : Fin n, configuration n g q (Sum.inl (i.castSucc,2)) ∈ H)).card =
      Fintype.card G ^ (2*n) * H.card ^ n := by
  simp_rw [configuration_prefix]
  exact selectedTuple_card n g H

lemma s3_preliminary_card (n : ℕ) (g : Equiv.Perm (Fin 3)) :
    (Finset.univ.filter (fun q : Fin n × Fin 3 → Equiv.Perm (Fin 3) =>
      ∀ i : Fin n, configuration n g q (Sum.inl (i.castSucc,2)) ∈
        ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))))).card =
      6 ^ (2*n) * 2 ^ n := by
  rw [preliminary_card]
  have hswap : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by
    intro h
    have hh := DFunLike.congr_fun h 0
    norm_num [Equiv.swap_apply_def] at hh
  simp [Fintype.card_perm, Nat.factorial, hswap]

end
end WidthRetry
#print axioms WidthRetry.configuration_injective
#print axioms WidthRetry.prefixLabels_bijective
