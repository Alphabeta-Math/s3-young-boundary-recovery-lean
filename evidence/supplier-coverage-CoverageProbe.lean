import Mathlib.GroupTheory.IsSubnormal
import Mathlib.LinearAlgebra.Matrix.StdBasis
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
#check MackeyDiagrams.Dot.evalUp
#check MackeyDiagrams.Generator.traceBasis
#check MackeyDiagrams.Generator.mixedMultiplicationBasis
#check MackeyDiagrams.orthogonalDirectSum
#print axioms MackeyDiagrams.Dot.evalUp_then
#print axioms MackeyDiagrams.Biset.Hom.sum_partition_projections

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

#check MackeyDiagrams.Dot
#check MackeyDiagrams.Dot.evalUp_apply
#check MackeyDiagrams.Generator.traceBasis_image
#check MackeyDiagrams.Generator.traceBasis_outside
#check MackeyDiagrams.Generator.mixedProjection
#check MackeyDiagrams.Generator.injective_mixedMultiplicationBasis
#check MackeyDiagrams.Generator.mixedRange_eq_doubleCoset
#check MackeyDiagrams.Biset.Hom.inclusion_projection
#check MackeyDiagrams.Biset.Hom.projection_between_disjoint
#check MackeyDiagrams.Biset.Hom.sum_partition_projections
#check MackeyDiagrams.orthogonalDirectSum
#check Matrix.mul_kronecker_mul
#check Matrix.PosSemidef.conjTranspose_mul_mul_same

#check Subgroup.IsSubnormal.exists_normal_and_le_and_lt_top_of_ne
#check Matrix.stdBasis
#check Matrix.stdBasis_eq_single

#print axioms MackeyDiagrams.Dot.evalUp_apply
#print axioms MackeyDiagrams.Generator.traceBasis_image
#print axioms MackeyDiagrams.Generator.traceBasis_outside
#print axioms MackeyDiagrams.Generator.injective_mixedMultiplicationBasis
#print axioms MackeyDiagrams.Generator.mixedRange_eq_doubleCoset
#print axioms MackeyDiagrams.Biset.Hom.inclusion_projection
#print axioms MackeyDiagrams.Biset.Hom.projection_between_disjoint
#print axioms MackeyDiagrams.orthogonalDirectSum
#print axioms Matrix.conjTranspose_mul
#print axioms Matrix.trace_mul_comm
#print axioms Matrix.mul_kronecker_mul
#print axioms Matrix.PosSemidef.conjTranspose_mul_mul_same
#print axioms Subgroup.IsSubnormal.exists_normal_and_le_and_lt_top_of_ne
#print axioms Matrix.stdBasis
#print axioms Matrix.stdBasis_eq_single
