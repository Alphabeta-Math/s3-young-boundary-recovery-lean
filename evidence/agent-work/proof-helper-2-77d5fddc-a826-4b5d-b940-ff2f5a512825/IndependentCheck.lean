import Mathlib.Algebra.Group.Basic
import Proofs.TopVertexPotentialUpdate

namespace PRC

-- Work with symbolic configurations. A native gate updates just one coordinate;
-- its inverse/injectivity is valid on all inputs, without flatness assumptions.
theorem update_injective {E G : Type} [DecidableEq E]
    (e : E) (g : G → G) (hg : Function.Injective g) :
    Function.Injective (fun w : E → G => Function.update w e (g (w e))) := by
  intro w v h
  funext x
  by_cases hx : x = e
  · subst x
    have he := congrFun h e
    simp only [Function.update_self] at he
    exact hg he
  · have he := congrFun h x
    simpa [Function.update_of_ne hx] using he

theorem layer_injective {E G : Type} [DecidableEq E]
    (gates : List (E × (G → G)))
    (hg : ∀ gate ∈ gates, Function.Injective gate.2) :
    Function.Injective (fun w : E → G =>
      gates.foldl (fun q gate => Function.update q gate.1 (gate.2 (q gate.1))) w) := by
  induction gates with
  | nil => exact Function.injective_id
  | cons g gs ih =>
    exact (ih (fun k hk => hg k (List.mem_cons_of_mem g hk))).comp
      (update_injective g.1 g.2 (hg g (List.mem_cons_self)))


-- Work symbolically on the full configuration space, without any code condition.
section GeneralGroup
variable {E G : Type} [DecidableEq E] [Group G]

def rightAction (s x : G) : G := x * s⁻¹
def leftAction (s x : G) : G := s * x

def applyLayer (gates : List (E × (G → G))) (w : E → G) : E → G :=
  gates.foldl (fun q gate => Function.update q gate.1 (gate.2 (q gate.1))) w

theorem rightAction_injective (s : G) : Function.Injective (rightAction s) := by
  intro x y h
  exact mul_right_cancel h

theorem leftAction_injective (s : G) : Function.Injective (leftAction s) := by
  intro x y h
  exact mul_left_cancel h

-- The vertical edge is the third entry and is required explicitly.
def vertexGates (incoming outgoing vertical : E) (s : G) : List (E × (G → G)) :=
  [(incoming, rightAction s), (outgoing, leftAction s), (vertical, rightAction s)]

def boundaryGates (bottom middle top : E) (s : G) : List (E × (G → G)) :=
  [(bottom, rightAction s), (middle, rightAction s), (top, rightAction s)]

theorem vertex_injective (incoming outgoing vertical : E) (s : G) :
    Function.Injective (applyLayer (vertexGates incoming outgoing vertical s)) := by
  apply layer_injective
  intro gate hgate
  simp only [vertexGates, List.mem_cons, List.not_mem_nil, or_false] at hgate
  rcases hgate with rfl | rfl | rfl
  · exact rightAction_injective s
  · exact leftAction_injective s
  · exact rightAction_injective s

theorem boundary_injective (bottom middle top : E) (s : G) :
    Function.Injective (applyLayer (boundaryGates bottom middle top s)) := by
  apply layer_injective
  intro gate hgate
  simp only [boundaryGates, List.mem_cons, List.not_mem_nil, or_false] at hgate
  rcases hgate with rfl | rfl | rfl <;> exact rightAction_injective s
end GeneralGroup

-- Specialize only the edge indexing, keeping G and record values symbolic.
section ActualEdges
variable {G : Type} [Group G]
abbrev Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
def top (x : Fin 3) : Edge := Sum.inl (x, 2)
def actualVertexGates (j : Fin 2) (s : G) : List (Edge × (G → G)) :=
  [(top (Fin.castSucc j), rightAction s),
   (top (Fin.succ j), leftAction s),
   (Sum.inr (j, 1), rightAction s)]
def actualBoundaryGates (r : G) : List (Edge × (G → G)) :=
  [(Sum.inl (2, 0), rightAction r),
   (Sum.inl (2, 1), rightAction r),
   (Sum.inl (2, 2), rightAction r)]
def corrected (r : Fin 3 → G) (w : Edge → G) : Edge → G :=
  applyLayer (actualBoundaryGates (r 2))
    (applyLayer (actualVertexGates 1 (r 1))
      (applyLayer (actualVertexGates 0 (r 0)) w))

theorem actualVertex_injective (j : Fin 2) (s : G) :
    Function.Injective (applyLayer (actualVertexGates j s)) :=
  vertex_injective (top (Fin.castSucc j)) (top (Fin.succ j)) (Sum.inr (j, 1)) s

theorem actualBoundary_injective (s : G) :
    Function.Injective (applyLayer (actualBoundaryGates s)) :=
  boundary_injective (Sum.inl (2, 0)) (Sum.inl (2, 1)) (Sum.inl (2, 2)) s

theorem corrected_injective (r : Fin 3 → G) : Function.Injective (corrected r) :=
  (actualBoundary_injective (r 2)).comp
    ((actualVertex_injective 1 (r 1)).comp (actualVertex_injective 0 (r 0)))

-- Representative restrictions do not affect the all-configuration argument.
example {R : Type} (val : R → G) (r : Fin 3 → R) :
    Function.Injective (corrected (fun i => val (r i))) :=
  corrected_injective _
end ActualEdges
end PRC

#check TopVertexPotentialUpdate
#print axioms TopVertexPotentialUpdate
#print axioms PRC.update_injective
#print axioms PRC.layer_injective
#print axioms PRC.rightAction_injective
#print axioms PRC.leftAction_injective
#print axioms PRC.vertex_injective
#print axioms PRC.boundary_injective
#print axioms PRC.actualVertex_injective
#print axioms PRC.actualBoundary_injective
#print axioms PRC.corrected_injective

-- Direct connection to the endpoint's exact local correction definitions.
theorem EndpointCorrectionConnection :
    let G := Equiv.Perm (Fin 3)
    let representatives : Finset G := {1, Equiv.swap 1 2, Equiv.swap 0 2}
    let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
    let Configuration := Edge → G
    let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
    let Representative := {r : G // r ∈ representatives}
    let Gate := Edge × (G → G)
    let rightAction : G → G → G := fun s x => x * s⁻¹
    let leftAction : G → G → G := fun s x => s * x
    let vertexGates : Fin 2 → G → List Gate := fun j s =>
      [(top (Fin.castSucc j), rightAction s),
       (top (Fin.succ j), leftAction s),
       (Sum.inr (j, 1), rightAction s)]
    let boundaryGates : G → List Gate := fun r =>
      [(Sum.inl (2, 0), rightAction r),
       (Sum.inl (2, 1), rightAction r),
       (Sum.inl (2, 2), rightAction r)]
    let applyLayer : List Gate → Configuration → Configuration := fun gates w =>
      List.foldl (fun q gate => Function.update q gate.1 (gate.2 (q gate.1))) w gates
    let Record := Fin 3 → Representative
    let afterFirstVertex : Record → Configuration → Configuration := fun r w =>
      applyLayer (vertexGates 0 (r 0).val) w
    let afterSecondVertex : Record → Configuration → Configuration := fun r w =>
      applyLayer (vertexGates 1 (r 1).val) (afterFirstVertex r w)
    let corrected : Record → Configuration → Configuration := fun r w =>
      applyLayer (boundaryGates (r 2).val) (afterSecondVertex r w)
    ∀ r : Record, Function.Injective (corrected r) := by
  intro G representatives Edge Configuration top Representative Gate rightAction leftAction
    vertexGates boundaryGates applyLayer Record afterFirstVertex afterSecondVertex corrected r
  exact PRC.corrected_injective (fun i => (r i).val)

#print axioms EndpointCorrectionConnection
