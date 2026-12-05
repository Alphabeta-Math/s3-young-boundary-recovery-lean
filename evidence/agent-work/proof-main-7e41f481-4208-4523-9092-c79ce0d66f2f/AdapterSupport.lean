
/- Instance adapters are proved with symbolic matrix dimensions, preventing
conversion from evaluating the concrete physical configuration enumeration. -/
namespace FourierAdapter
lemma mul {A B C : Type} (d e : Fintype B)
    {P P' : Matrix A B Complex} {Q Q' : Matrix B C Complex}
    (hP : P=P') (hQ : Q=Q') :
    (letI : Fintype B := d; (P*Q : Matrix A C Complex)) =
      (letI : Fintype B := e; (P'*Q' : Matrix A C Complex)) := by
  cases hP
  cases hQ
  cases Subsingleton.elim d e
  rfl
lemma mulVec {A B : Type} (d e : Fintype B)
    {P P' : Matrix A B Complex} {v v' : B → Complex}
    (hP : P=P') (hv : v=v') :
    (letI : Fintype B := d; P.mulVec v) =
      (letI : Fintype B := e; P'.mulVec v') := by
  cases hP
  cases hv
  cases Subsingleton.elim d e
  rfl
lemma norm {A : Type} (d e : Fintype A) {v v' : A → Complex}
    (hv : v=v') :
    (letI : Fintype A := d; FourierExample.normSq v) =
      (letI : Fintype A := e; FourierExample.normSq v') := by
  cases hv
  cases Subsingleton.elim d e
  rfl
lemma sum_norm {R A : Type} (d e : Fintype A)
    {S S' : Finset R} {v v' : R → A → Complex}
    (hS : S=S') (hv : v=v') :
    (letI : Fintype A := d; ∑ r ∈ S, FourierExample.normSq (v r)) =
      (letI : Fintype A := e; ∑ r ∈ S', FourierExample.normSq (v' r)) := by
  cases hS
  cases hv
  cases Subsingleton.elim d e
  rfl
lemma norm_canonical {A : Type} [Finite A] (d : Fintype A) (v : A → Complex) :
    (letI : Fintype A := d; FourierExample.normSq v) =
      (letI : Fintype A := Fintype.ofFinite A; FourierExample.normSq v) :=
  norm d _ rfl
end FourierAdapter
