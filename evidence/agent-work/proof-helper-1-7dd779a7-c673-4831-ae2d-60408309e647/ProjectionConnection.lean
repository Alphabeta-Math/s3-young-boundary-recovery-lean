import Proofs.EvaluatedMackeyInclusionAndProjectionMaps

/- Scoped connection check for FullSixVectorMackeyEvaluation, extracted from
   proof-main-133fd194-6636-4b6d-b989-514296f5a426/FinalCheck.lean.
   Example 2.6 has no numbered proof steps. Retains Theorem 2.5's actual
   balanced carriers and evaluated maps. Uses the registered diagonal and
   off-diagonal composites instead of re-expanding the already proved sums.
   This is an internal helper, not a new endpoint or prerequisite. -/
noncomputable section

theorem SixVectorProjectionConnection :
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Subgroup G := Subgroup.zpowers a
let T : Subgroup G := ⊤
let inc : MackeyDiagrams.ConjEmbedding H T :=
  { toHom :=
      { toFun := fun h => ⟨h.val, Subgroup.mem_top h.val⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let idH := MackeyDiagrams.ConjEmbedding.id H
let tr : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup G) H :=
  { toHom := 1
    hasRepresentative := ⟨1, fun h => by
      have hh : (h : G) = 1 := h.property
      simp [hh]⟩ }
let d0 := MackeyDiagrams.Dot.id (inc.comp idH)
let d1 : MackeyDiagrams.Dot (inc.comp tr) (inc.comp tr) :=
  { element := ⟨b, Subgroup.mem_top b⟩
    intertwines := by
      intro h
      have hh : h = 1 := Subsingleton.elim h 1
      subst h
      simp }
let X := (MackeyDiagrams.Biset.restriction inc).tensor
  (MackeyDiagrams.Biset.induction inc)
let B0 := (MackeyDiagrams.Biset.induction idH).tensor
  (MackeyDiagrams.Biset.restriction idH)
let B1 := (MackeyDiagrams.Biset.induction tr).tensor
  (MackeyDiagrams.Biset.restriction tr)
letI : Fintype H := Fintype.ofFinite H
letI : Finite B0.carrier := by
  change Finite (Quotient _)
  infer_instance
letI : Finite B1.carrier := by
  change Finite (Quotient _)
  infer_instance
let M := Finsupp G Complex
let M0 := Finsupp B0.carrier Complex
let M1 := Finsupp B1.carrier Complex
let fromG := Finsupp.lmapDomain Complex Complex
  (fun g : G => MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T))
let finite0 : ∀ z : X.carrier, Set.Finite
    {w : B0.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc idH idH d0 w = z} := fun _ => Set.toFinite _
let finite1 : ∀ z : X.carrier, Set.Finite
    {w : B1.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc tr tr d1 w = z} := fun _ => Set.toFinite _
let p0 : M →ₗ[Complex] M0 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc idH idH d0 finite0).eval.toLinearMap.comp fromG
let p1 : M →ₗ[Complex] M1 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc tr tr d1 finite1).eval.toLinearMap.comp fromG
let ketG : G → M := fun g => Finsupp.single g (1 : Complex)
let ket0 : H → H → M0 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction idH).pair
    (MackeyDiagrams.Biset.restriction idH) k h) (1 : Complex)
let ket1 : H → H → M1 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction tr).pair
    (MackeyDiagrams.Biset.restriction tr) k h) (1 : Complex)
(∃ (E0 : M0 ≃ₗ[Complex] Finsupp H Complex)
    (E1 : M1 ≃ₗ[Complex] Finsupp (H × H) Complex),
  (∀ k h : H, E0 (ket0 k h) = Finsupp.single (k * h) (1 : Complex)) ∧
  (∀ k h : H, E1 (ket1 k h) = Finsupp.single (k, h) (1 : Complex)) ∧
  (∀ k h : H,
      E0 (p0 (ketG ((k : G) * (h : G)))) = Finsupp.single (k*h) 1 ∧
      E1 (p1 (ketG ((k : G) * (h : G)))) = 0) ∧
  (∀ k h : H,
      E0 (p0 (ketG ((k : G) * b * (h : G)))) = 0 ∧
      E1 (p1 (ketG ((k : G) * b * (h : G)))) = Finsupp.single (k,h) 1)) := by
  classical
  intro G a b c H T inc idH tr d0 d1 X B0 B1
    M M0 M1 fromG finite0 finite1 p0 p1 ketG ket0 ket1
  let : Fintype H := Fintype.ofFinite H
  obtain ⟨hH, ⟨E0,hE0⟩, ⟨E1,hE1⟩, hi0,hp0,hi1,hp1,
    h00,h11,h01,h10,hcomplete, hrest⟩ := EvaluatedMackeyInclusionAndProjectionMaps
  let i0 : M0 →ₗ[Complex] M := EvaluatedMackeyLocal.evaluatedI H inc idH idH d0
  let i1 : M1 →ₗ[Complex] M := EvaluatedMackeyLocal.evaluatedI H inc tr tr d1
  change ∀ k h : H, i0 (ket0 k h) = ketG ((k : G) * (h : G)) at hi0
  change ∀ k h : H, i1 (ket1 k h) = ketG ((k : G) * b * (h : G)) at hi1
  have Q0 (k h : H) :
      E0 (p0 (ketG ((k : G) * (h : G)))) = Finsupp.single (k*h) 1 ∧
      E1 (p1 (ketG ((k : G) * (h : G)))) = 0 := by
    have h0 := LinearMap.congr_fun h00 (ket0 k h)
    have h1 := LinearMap.congr_fun h10 (ket0 k h)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at h0 h1
    change p0 (i0 (ket0 k h)) = ket0 k h at h0
    change p1 (i0 (ket0 k h)) = 0 at h1
    rw [hi0] at h0 h1
    exact ⟨by rw [h0, hE0], by rw [h1, map_zero]⟩
  have Q1 (k h : H) :
      E0 (p0 (ketG ((k : G) * b * (h : G)))) = 0 ∧
      E1 (p1 (ketG ((k : G) * b * (h : G)))) = Finsupp.single (k,h) 1 := by
    have h0 := LinearMap.congr_fun h01 (ket1 k h)
    have h1 := LinearMap.congr_fun h11 (ket1 k h)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at h0 h1
    change p0 (i1 (ket1 k h)) = 0 at h0
    change p1 (i1 (ket1 k h)) = ket1 k h at h1
    rw [hi1] at h0 h1
    exact ⟨by rw [h0, map_zero], by rw [h1, hE1]⟩
  exact ⟨E0, E1, hE0, hE1, Q0, Q1⟩

#print axioms EvaluatedMackeyInclusionAndProjectionMaps
#print axioms EvaluatedMackeyLocal.evaluatedI
#print axioms SixVectorProjectionConnection
