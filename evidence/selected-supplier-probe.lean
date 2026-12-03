-- Exact selected compatible suppliers, availability and axiom audit only.
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Mathlib.GroupTheory.IsSubnormal
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Map
#check Subgroup.IsSubnormal.exists_normal_and_le_and_lt_top_of_ne
#print axioms Subgroup.IsSubnormal.exists_normal_and_le_and_lt_top_of_ne
#check DoubleCoset.mem_doubleCoset
#print axioms DoubleCoset.mem_doubleCoset
#check Equiv.swap
#print axioms Equiv.swap
#check Matrix.conjTranspose_mul
#print axioms Matrix.conjTranspose_mul
#check Matrix.trace_mul_comm
#print axioms Matrix.trace_mul_comm
#check Matrix.PosSemidef.conjTranspose_mul_mul_same
#print axioms Matrix.PosSemidef.conjTranspose_mul_mul_same
#check Matrix.mul_kronecker_mul
#print axioms Matrix.mul_kronecker_mul
#check Matrix.conjTranspose_kronecker
#print axioms Matrix.conjTranspose_kronecker
#check Matrix.stdBasis_eq_single
#print axioms Matrix.stdBasis_eq_single
#check LinearMap.rTensor_comp
#print axioms LinearMap.rTensor_comp
#check LinearMap.rTensor_smul
#print axioms LinearMap.rTensor_smul
#check MackeyDiagrams.Dot.intertwines
#print axioms MackeyDiagrams.Dot.intertwines
#check MackeyDiagrams.Dot.evalUp_apply
#print axioms MackeyDiagrams.Dot.evalUp_apply
#check MackeyDiagrams.Generator.traceBasis_image
#print axioms MackeyDiagrams.Generator.traceBasis_image
#check MackeyDiagrams.Generator.traceBasis_outside
#print axioms MackeyDiagrams.Generator.traceBasis_outside
#check MackeyDiagrams.Generator.mixedMultiplicationBasis
#print axioms MackeyDiagrams.Generator.mixedMultiplicationBasis
#check MackeyDiagrams.Generator.mixedProjection
#print axioms MackeyDiagrams.Generator.mixedProjection
#check MackeyDiagrams.Generator.injective_mixedMultiplicationBasis
#print axioms MackeyDiagrams.Generator.injective_mixedMultiplicationBasis
#check MackeyDiagrams.Generator.mixedRange_eq_doubleCoset
#print axioms MackeyDiagrams.Generator.mixedRange_eq_doubleCoset
#check MackeyDiagrams.Biset.Hom.inclusion_projection
#print axioms MackeyDiagrams.Biset.Hom.inclusion_projection
#check MackeyDiagrams.Biset.Hom.projection_between_disjoint
#print axioms MackeyDiagrams.Biset.Hom.projection_between_disjoint
#check MackeyDiagrams.Biset.Hom.sum_partition_projections
#print axioms MackeyDiagrams.Biset.Hom.sum_partition_projections
#check MackeyDiagrams.orthogonalDirectSum
#print axioms MackeyDiagrams.orthogonalDirectSum
#check MackeyDiagrams.Diagram.eval_linearDownDot_single
#print axioms MackeyDiagrams.Diagram.eval_linearDownDot_single
