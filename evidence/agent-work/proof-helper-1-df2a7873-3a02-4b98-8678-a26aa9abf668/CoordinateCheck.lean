import Proofs.TwoEdgeErasureGraphProperties
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.RightBoundaryTranslationOfPotentials
import Proofs.UniqueFlatPotentialReconstruction
import Mathlib.Data.List.FinRange

noncomputable section
open VertexOrbits13
namespace GeometryConnection
example : E = Erasure13.Edge := rfl
example : C = (Erasure13.Edge → G) := rfl
example (c : C) : pack (unpack c) = c := pack_unpack c
example (g : G) (q : Q) :
    z g q = pack (FlatPotentialReconstruction.z (g, fun x y => q (x,y))) :=
  z_pack g q
example (w : FlatPotentialReconstruction.Configuration G) :
    flat (pack w) ↔ FlatPotentialReconstruction.flat w := Iff.rfl
example (c : C) (hc : flat c) : ∃! p : G × Q, z p.1 p.2 = c :=
  reconstruct c hc
example (g : G) (q : Q) : flat (z g q) := flat_z g q
example (h : M) (c : C) (hc : ¬ flat c) : bM h c = 0 := bM_nonflat h c hc
example (e : E) : (Erasure13.graph (Finset.univ \ {e})).Connected :=
  Erasure13.complement_connected {e} (by simp)
end GeometryConnection
#print axioms VertexOrbits13.z_pack
#print axioms VertexOrbits13.pack_unpack
#print axioms VertexOrbits13.flat_pack
