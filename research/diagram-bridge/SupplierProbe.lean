import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker

-- Research-only import/connection probe, not a project theorem endpoint.
#check DoubleCoset.doubleCoset
#check DoubleCoset.mem_doubleCoset
#check DoubleCoset.disjoint_out
#check Equiv.swap
#check Matrix.conjTranspose_mul
#check Matrix.posSemidef_conjTranspose_mul_self
#check Matrix.posSemidef_self_mul_conjTranspose
#check Matrix.posSemidef_vecMulVec_self_star
#check Matrix.trace_mul_comm
#print axioms Matrix.posSemidef_conjTranspose_mul_self
#print axioms Matrix.posSemidef_self_mul_conjTranspose
#print axioms DoubleCoset.disjoint_out
