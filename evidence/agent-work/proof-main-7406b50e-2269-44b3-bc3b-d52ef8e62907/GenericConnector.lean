/- Internal local connection, generalizing the already checked BLD record
adapter to the ACTUAL supplied dependent alphabet. No finite configuration
universe is expanded and no equality with LCE63.Ancilla is required.
This is chronological completeness, conditional on each actual local effect
sum; it does not discharge the physical circuit or all-pass premises. -/
namespace NativeRecord
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D O : Type*} [Fintype D]

def enumeration (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l) :
    Fin l.length ≃ O := List.Nodup.getEquivOfForallMemList l hn hc

lemma ordered_eq (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l)
    {A : O → Type*} (K : (i : O) → A i → Matrix D D ℂ)
    (κ : (i : O) → A i) :
    SequentialInstrument.ordered (fun j => K (enumeration l hn hc j))
      (fun j => κ (enumeration l hn hc j)) =
      l.foldl (fun U i => K i (κ i) * U) 1 := by
  rw [SequentialInstrument.ordered]
  have he : List.ofFn (fun j => K (enumeration l hn hc j)
      (κ (enumeration l hn hc j))) = l.map (fun i => K i (κ i)) := by
    change List.ofFn (fun j => K (l.get j) (κ (l.get j))) = _
    exact List.ofFn_getElem_eq_map l (fun i => K i (κ i))
  rw [he]
  rw [← List.foldl_map (f := fun i => K i (κ i))
    (g := fun U X : Matrix D D ℂ => X * U)]
  simpa only [Matrix.mul_one, CompleteInstrument13.prod_fintype_decider] using
    (SequentialInstrument.foldl_reverse_prod (l.map (fun i => K i (κ i)))
      (1 : Matrix D D ℂ)).symm

lemma complete [Fintype O] (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l)
    {A : O → Type*} [∀ i, Fintype (A i)]
    (K : (i : O) → A i → Matrix D D ℂ)
    (h : ∀ i, ∑ a : A i, (K i a).conjTranspose * K i a = 1) :
    (∑ κ : (i : O) → A i,
      (l.foldl (fun U i => K i (κ i) * U) 1).conjTranspose *
        l.foldl (fun U i => K i (κ i) * U) 1) = 1 := by
  let e := Equiv.piCongrLeft A (enumeration l hn hc)
  calc
    _ = ∑ r : (j : Fin l.length) → A (enumeration l hn hc j),
        (SequentialInstrument.ordered (fun j => K (enumeration l hn hc j)) r).conjTranspose *
          SequentialInstrument.ordered (fun j => K (enumeration l hn hc j)) r := by
      apply Fintype.sum_equiv e.symm
      intro κ
      have hr : e.symm κ = (fun j => κ (enumeration l hn hc j)) := by
        funext j
        exact Equiv.piCongrLeft_symm_apply A (enumeration l hn hc) κ j
      rw [hr, ordered_eq]
    _ = 1 := by
      have ht := SequentialInstrument.complete (D := D) l.length
        (fun j => A (enumeration l hn hc j)) (fun j => K (enumeration l hn hc j))
        (fun j => by simpa only [LocalChecks13.one_decider] using h (enumeration l hn hc j))
      simpa only [LocalChecks13.one_decider] using ht

#print axioms ordered_eq
#print axioms complete
end
end NativeRecord
