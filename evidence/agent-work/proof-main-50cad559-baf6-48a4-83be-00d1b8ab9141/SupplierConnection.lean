import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

set_option maxHeartbeats 500000
set_option maxRecDepth 8192
noncomputable section
namespace SignWitness
open scoped BigOperators
open scoped Classical

noncomputable abbrev G := Equiv.Perm (Fin 3)
noncomputable def a : G := Equiv.swap 0 1
noncomputable def H : Finset G := {1, a}
noncomputable abbrev M := {h : G // h ∈ H}
noncomputable abbrev Q := Fin 2 × Fin 3 → G
noncomputable abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
noncomputable abbrev C := E → G
noncomputable def z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
noncomputable def mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
noncomputable def VG : G → Finsupp C Complex := fun g =>
  (1 / 216 : Complex) •
    Finset.sum Finset.univ (fun q : Q => Finsupp.single (z g q) (1 : Complex))
noncomputable def VM : M → Finsupp C Complex := fun h =>
  (1 / 72 : Complex) •
    Finset.sum mixedTuples (fun q => Finsupp.single (z (Subtype.val h) q) (1 : Complex))
noncomputable def sign : G → Complex := fun g => ((Equiv.Perm.sign g : Int) : Complex)
noncomputable def edgeZ : E → Module.End Complex (Finsupp C Complex) := fun f =>
  Finsupp.linearCombination Complex
    (fun w : C => sign (w f) • Finsupp.single w (1 : Complex))
noncomputable def top : Finset E :=
  Finset.image (fun x : Fin 3 => (Sum.inl (x, 2) : E)) Finset.univ
noncomputable def Z : Module.End Complex (Finsupp C Complex) :=
  LinearMap.comp (edgeZ (Sum.inl (0, 2)))
    (LinearMap.comp (edgeZ (Sum.inl (1, 2))) (edgeZ (Sum.inl (2, 2))))
noncomputable def supported : Finset E → Module.End Complex (Finsupp C Complex) → Prop :=
  fun S O =>
    ∃ A : ({f : E // f ∈ S} → G) → ({f : E // f ∈ S} → G) → Complex,
      ∀ w w' : C,
        O (Finsupp.single w' (1 : Complex)) w =
          if ∀ f : E, f ∉ S → w f = w' f
          then A (fun f => w (Subtype.val f)) (fun f => w' (Subtype.val f))
          else 0


lemma z_supplier (g : G) (q : Q) : z g q = VertexOrbits13.z g q := by
  funext e
  cases e with
  | inl p =>
    rcases p with ⟨x,y⟩
    by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;>
      simp only [z, VertexOrbits13.z, h0, h1, ite_true, ite_false]
  | inr p => rfl

lemma H_supplier : H = VertexOrbits13.H := by
  ext g
  simp only [H, VertexOrbits13.H, a, VertexOrbits13.a,
    Finset.mem_insert, Finset.mem_singleton]

lemma mixed_supplier : mixedTuples = LocalChecks13.mixedTuples := by
  ext q
  simp only [mixedTuples, LocalChecks13.mixedTuples, Finset.mem_filter,
    Finset.mem_univ, true_and, H_supplier]

lemma VG_matrix_connection (g : G) (c : C) :
    VG g c = LocalChecks13.VG c g := by
  simp only [VG, LocalChecks13.VG, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.finsetSum_apply, Finsupp.single_apply, z_supplier, eq_comm]

lemma VM_matrix_connection (h : M) (c : C) :
    VM h c = LocalChecks13.VM c ⟨h.val, H_supplier ▸ h.property⟩ := by
  simp only [VM, LocalChecks13.VM, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.finsetSum_apply, Finsupp.single_apply, z_supplier,
    mixed_supplier, eq_comm]
end SignWitness

#check LocalChecksSpecifyExactlyTheEndpointCodes
#print axioms LocalChecksSpecifyExactlyTheEndpointCodes
#print axioms SignWitness.VG_matrix_connection
#print axioms SignWitness.VM_matrix_connection
