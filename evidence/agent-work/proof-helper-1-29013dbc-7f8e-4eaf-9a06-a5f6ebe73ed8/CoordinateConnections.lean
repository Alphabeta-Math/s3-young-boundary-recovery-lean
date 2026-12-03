import Proofs.UniqueFlatPotentialReconstruction
import Proofs.TopVertexPotentialUpdate

/- Assigned coordinate-connection check only, not a new endpoint or translation
review. The definitions and adapters below are copied unchanged from the retained
FinalCheck.lean; see Extraction.json for source hashes and selected blocks.
Method: Theorem 3.5 unnumbered reconstruction/orbit paragraphs and Example 3.6,
article 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. No numbered proof steps exist
for the selected paragraphs. Local coordinate case splits specialize only the
six vertices and thirteen edges; g, q, s and configurations stay symbolic.
-/
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace VertexOrbits13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
abbrev V := Fin 2 × Fin 3
abbrev Q := V → G
abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev C := E → G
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
def flat : C → Prop := fun c => ∀ y : Fin 2,
  c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹ = 1 ∧
  c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹ = 1 ∧
  c (Sum.inl (2, Fin.castSucc y)) * (c (Sum.inl (2, Fin.succ y)))⁻¹ *
      (c (Sum.inr (1, y)))⁻¹ = 1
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

lemma reconstruct (c : C) (hc : flat c) : ∃! p : G × Q, z p.1 p.2 = c := by
  obtain ⟨p, hp, _⟩ := FlatPotentialReconstruction.endpoint.2 (unpack c) hc
  let q : Q := fun v => p.2 v.1 v.2
  have hq : z p.1 q = c := by
    rw [z_pack]
    exact (congrArg pack hp).trans (pack_unpack c)
  exact ⟨(p.1, q), hq, fun p' hp' => joint_injective (hp'.trans hq.symm)⟩

/- The specialized registered supplier is reused through its exact
product-of-edge-arrays representation, before extending to other vertices. -/
lemma top_vertex_supplier (g : G) (q : Q) (s : G) :
    A (0,2) s (z g q) = z g (Function.update q (0,2) (s*q (0,2))) := by
  let P := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
  let packP : P → C := fun w e =>
    match e with
    | .inl p => w.1 p
    | .inr p => w.2 p
  have he := congrArg packP (TopVertexPotentialUpdate.1 g q s)
  have hz : z g (Function.update q (0,2) (s*q (0,2))) =
      packP ((fun p =>
        if p.1 = 0 then g * ((Function.update q (0,2) (s*q (0,2))) (0,p.2))⁻¹
        else if p.1 = 1 then (Function.update q (0,2) (s*q (0,2))) (0,p.2) *
          ((Function.update q (0,2) (s*q (0,2))) (1,p.2))⁻¹
        else (Function.update q (0,2) (s*q (0,2))) (1,p.2)),
        fun p => (Function.update q (0,2) (s*q (0,2))) (p.1,Fin.castSucc p.2) *
          ((Function.update q (0,2) (s*q (0,2))) (p.1,Fin.succ p.2))⁻¹) := by
    funext e
    rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;> rfl
  apply Eq.symm
  calc
    _ = _ := hz.trans he
    _ = A (0,2) s (z g q) := by
      funext e
      rcases e with ⟨x,y⟩ | ⟨x,y⟩
      · fin_cases x <;> fin_cases y <;> simp [packP, A, src, tgt, z]
      · fin_cases x <;> fin_cases y <;> simp [packP, A, src, tgt, z]

/- Extension of Example 3.6 to every vertex, exactly as the coordinator
route requires. Finite cases are only the 6 vertices and 13 edge positions;
no tuple, configuration universe, filter, or sum is enumerated. -/
lemma vertex_update (g : G) (q : Q) (v : V) (s : G) :
    A v s (z g q) = z g (Function.update q v (s * q v)) := by
  by_cases hv : v = (0,2)
  · subst v; exact top_vertex_supplier g q s
  rcases v with ⟨vx,vy⟩
  funext e
  rcases e with ⟨x,y⟩ | ⟨x,y⟩
  · fin_cases vx <;> fin_cases vy <;> fin_cases x <;> fin_cases y <;>
      simp [A, src, tgt, z, mul_assoc]
  · fin_cases vx <;> fin_cases vy <;> fin_cases x <;> fin_cases y <;>
      simp [A, src, tgt, z, mul_assoc]


-- Minimal conjunction of the actual assigned connections. The existing full
-- endpoint and all other proof obligations remain in the retained candidate.
theorem coordinate_connections :
    (∀ g : G, ∀ q : Q, flat (z g q)) ∧
    Function.Injective (fun p : G × Q => z p.1 p.2) ∧
    (∀ c : C, flat c → ∃! p : G × Q, z p.1 p.2 = c) ∧
    (∀ (g : G) (q : Q) (v : V) (s : G),
      A v s (z g q) = z g (Function.update q v (s * q v))) :=
  ⟨flat_z, joint_injective, reconstruct, vertex_update⟩

-- On a flat configuration, the unique recovered logical label is unchanged
-- and every other potential is fixed by this actual incident-edge action.
theorem recovered_action (c : C) (hc : flat c) (v : V) (s : G) :
    ∃ (g : G) (q : Q),
      z g q = c ∧
      A v s c = z g (Function.update q v (s * q v)) ∧
      (∀ w : V, w ≠ v → Function.update q v (s * q v) w = q w) ∧
      (∀ (g' : G) (q' : Q), z g' q' = A v s c →
        g' = g ∧ q' = Function.update q v (s * q v)) := by
  obtain ⟨⟨g,q⟩, hp, _⟩ := reconstruct c hc
  refine ⟨g, q, hp, ?_, ?_, ?_⟩
  · rw [← hp]
    exact vertex_update g q v s
  · intro w hw
    exact Function.update_of_ne hw _ _
  · intro g' q' h'
    have he : z g' q' = z g (Function.update q v (s * q v)) := by
      rw [h', ← hp, vertex_update]
    exact Prod.mk.inj (@joint_injective
      (g',q') (g,Function.update q v (s * q v)) he)

end
end VertexOrbits13

#print axioms FlatPotentialReconstruction.flat_z
#print axioms FlatPotentialReconstruction.z_injective
#print axioms FlatPotentialReconstruction.endpoint
#print axioms TopVertexPotentialUpdate
#print axioms VertexOrbits13.pack_unpack
#print axioms VertexOrbits13.unpack_pack
#print axioms VertexOrbits13.z_pack
#print axioms VertexOrbits13.flat_pack
#print axioms VertexOrbits13.flat_z
#print axioms VertexOrbits13.joint_injective
#print axioms VertexOrbits13.z_injective
#print axioms VertexOrbits13.reconstruct
#print axioms VertexOrbits13.top_vertex_supplier
#print axioms VertexOrbits13.vertex_update
#print axioms VertexOrbits13.coordinate_connections
#print axioms VertexOrbits13.recovered_action
