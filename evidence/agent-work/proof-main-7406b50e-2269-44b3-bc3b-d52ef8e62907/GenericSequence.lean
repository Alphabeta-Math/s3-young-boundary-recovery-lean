/- The same enumeration and chronological fold adapter is used for fine and
binary records. These conditional generic connectors are internal proof
code, not added hypotheses or independent plan items. Native integration
must supply the actual physical gates and projectors from registered proofs. -/
namespace NativeSequence
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D O T : Type} [Fintype D] [Fintype O]

lemma fine_complete {A : O → Type} [∀ i, Fintype (A i)]
    (zero : (i : O) → A i) (basis : (i : O) → Matrix (A i) (A i) ℂ)
    (gate : (i : O) → T → Matrix (D × A i) (D × A i) ℂ)
    (controls : O → List T)
    (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l)
    (hB : ∀ i, BLD.isUnitary (basis i))
    (hg : ∀ i t, t ∈ controls i → BLD.isUnitary (gate i t)) :
    let K := fun (i : O) (s : A i) => NativeFine.fine (zero i) (basis i)
      ((controls i).foldl (fun U t => gate i t * U) 1) s
    (∑ κ : (i : O) → A i,
      (l.foldl (fun U i => K i (κ i) * U) 1).conjTranspose *
        l.foldl (fun U i => K i (κ i) * U) 1) = (1 : Matrix D D ℂ) := by
  dsimp only
  apply NativeRecord.complete l hn hc
  intro i
  apply NativeFine.complete (zero i) (basis i) _ (hB i)
  apply NativeFine.fold_unitary (gate i) (controls i) (hg i) 1
  constructor <;> simp

lemma fine_zero {A : O → Type} [∀ i, Fintype (A i)]
    (zero : (i : O) → A i) (basis : (i : O) → Matrix (A i) (A i) ℂ)
    (U : (i : O) → Matrix (D × A i) (D × A i) ℂ)
    (u : (i : O) → A i → ℂ) (hcol : ∀ i s, basis i s (zero i) = u i s)
    (l : List O) :
    l.foldl (fun W i => NativeFine.fine (zero i) (basis i) (U i) (zero i) * W) 1 =
    l.foldl (fun W i =>
      (NativeFine.prepared (D := D) (u i)).conjTranspose *
        (U i * NativeFine.prepared (D := D) (u i)) * W) 1 := by
  have he : (fun W i => NativeFine.fine (zero i) (basis i) (U i) (zero i) * W) =
      (fun (W : Matrix D D ℂ) i =>
        (NativeFine.prepared (D := D) (u i)).conjTranspose *
          (U i * NativeFine.prepared (D := D) (u i)) * W) := by
    funext W i
    rw [NativeFine.fine_zero (zero i) (basis i) (U i) (u i) (hcol i)]
  rw [he]

lemma binary_complete (checks : O → Matrix D D ℂ)
    (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l)
    (hsa : ∀ i, (checks i).conjTranspose = checks i)
    (hid : ∀ i, checks i * checks i = checks i) :
    let K := fun i (b : Fin 2) => if b = 0 then checks i else 1 - checks i
    (∑ κ : O → Fin 2,
      (l.foldl (fun U i => K i (κ i) * U) 1).conjTranspose *
        l.foldl (fun U i => K i (κ i) * U) 1) = (1 : Matrix D D ℂ) := by
  dsimp only
  apply NativeRecord.complete (D := D) (A := fun _ : O => Fin 2) l hn hc
    (fun i (b : Fin 2) => if b = 0 then checks i else 1 - checks i)
  intro i
  simpa only [CompleteInstrument13.bit, LocalChecks13.one_decider] using
    CompleteInstrument13.bit_effect_sum (checks i) (hsa i) (hid i)

#print axioms fine_complete
#print axioms fine_zero
#print axioms binary_complete
end
end NativeSequence
