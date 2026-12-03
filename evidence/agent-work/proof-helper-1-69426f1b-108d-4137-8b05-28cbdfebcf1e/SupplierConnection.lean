import Proofs.RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation
import Proofs.FiniteProjectiveMeasurement

/- A narrow supplier check, not a proof or translation review of the endpoint.
The ordered prefix/final-coordinate convention is unchanged. -/
noncomputable section

#check RowWitness.hol_last
#check RowWitness.perm_mul
#check RowWitness.mul_perm
#check RowWitness.amp_norm
#print axioms RowWitness.hol_last
#print axioms RowWitness.perm_mul
#print axioms RowWitness.mul_perm
#print axioms RowWitness.amp_norm
#print axioms FiniteProjectiveMeasurement
#print FiniteProjectiveMeasurement

namespace SupplierConnection
abbrev G := Equiv.Perm (Fin 3)

lemma hol_matches (n : Nat) (y : Fin (n + 1) → G) :
    RowWitness.hol y = List.prod (List.ofFn y) := rfl

lemma ordered_prefix_connection (n : Nat) (y : Fin (n + 1) → G) :
    List.prod (List.ofFn y) =
      List.prod (List.ofFn (fun i : Fin n => y i.castSucc)) * y (Fin.last n) :=
  RowWitness.hol_last n y

lemma amplitude_matches (n : Nat) :
    RowWitness.amplitude (Q := G) n =
      ((Real.sqrt ((6 : Real) ^ n) : Real) : Complex)⁻¹ := by
  norm_num [RowWitness.amplitude, G, Fintype.card_perm, Nat.factorial]

lemma enc_matches (n : Nat) (y : Fin (n + 1) → G) (g : G) :
    RowWitness.enc (Q := G) n y g =
      (if List.prod (List.ofFn y) = g then
        ((Real.sqrt ((6 : Real) ^ n) : Real) : Complex)⁻¹ else 0) := by
  simp only [RowWitness.enc, RowWitness.hol, amplitude_matches]

lemma perm_matches {X : Type} [Fintype X] [DecidableEq X] (f : Equiv.Perm X) :
    RowWitness.perm f = (fun x y => if x = f y then (1 : Complex) else 0) := rfl

lemma normalization_connection (n : Nat) :
    star (((Real.sqrt ((6 : Real) ^ n) : Real) : Complex)⁻¹) *
      (((Real.sqrt ((6 : Real) ^ n) : Real) : Complex)⁻¹) =
      ((6 : Complex) ^ n)⁻¹ := by
  have h := RowWitness.amp_norm (Q := G) n
  simp only [amplitude_matches, G, Fintype.card_perm, Fintype.card_fin] at h
  norm_num [Nat.factorial] at h ⊢
  have hn : (6 : Complex) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  apply mul_left_cancel₀ hn
  rw [h, mul_inv_cancel₀ hn]

#print axioms hol_matches
#print axioms ordered_prefix_connection
#print axioms amplitude_matches
#print axioms enc_matches
#print axioms perm_matches
#print axioms normalization_connection
end SupplierConnection
