
 theorem RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation :
∀ (n : Nat),
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap (0 : Fin 3) (1 : Fin 3)
let H : Subgroup G := Subgroup.zpowers a
let rowFailure : (Q : Subgroup G) → Q → Prop := fun Q aQ =>
  letI : Fintype Q := Fintype.ofFinite Q
  let C := Fin (n + 1) → Q
  let holonomy : C → Q := fun x => List.prod (List.ofFn x)
  let amplitude : Complex :=
    ((Real.sqrt ((Fintype.card Q : Real) ^ n) : Real) : Complex)⁻¹
  let V : Matrix C Q Complex := fun x g =>
    if holonomy x = g then amplitude else 0
  let R : Matrix Q Q Complex := fun h g => if h = g * aQ then 1 else 0
  let T : Matrix C C Complex := fun x y =>
    if x = Function.update y (Fin.last n) (y (Fin.last n) * aQ) then 1 else 0
  let supported : Finset (Fin (n + 1)) → Matrix C C Complex → Prop :=
    fun S A => ∃ B : Matrix
        ({i : Fin (n + 1) // i ∈ S} → Q)
        ({i : Fin (n + 1) // i ∈ S} → Q) Complex,
      ∀ x y : C,
        A x y = if (∀ i : Fin (n + 1), i ∉ S → x i = y i)
          then B (fun i => x (Subtype.val i)) (fun i => y (Subtype.val i)) else 0
  let weight : Matrix C C Complex → Nat := fun A =>
    sInf {k : Nat | ∃ S : Finset (Fin (n + 1)), supported S A ∧ Finset.card S = k}
  Matrix.conjTranspose V * V = (1 : Matrix Q Q Complex) ∧
  Matrix.conjTranspose T * T = (1 : Matrix C C Complex) ∧
  T * Matrix.conjTranspose T = (1 : Matrix C C Complex) ∧
  supported {Fin.last n} T ∧
  weight T = 1 ∧
  T * V = V * R ∧
  Matrix.conjTranspose V * T * V = R ∧
  ¬ ∃ c : Complex, Matrix.conjTranspose V * T * V = c • (1 : Matrix Q Q Complex)
rowFailure (⊤ : Subgroup G) ⟨a, Subgroup.mem_top a⟩ ∧
rowFailure H ⟨a, Subgroup.mem_zpowers a⟩ := by
  classical
  intro n
  dsimp only
  have ha : (Equiv.swap (0 : Fin 3) (1 : Fin 3)) ≠ (1 : Equiv.Perm (Fin 3)) := by
    intro h
    have hh := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) h
    norm_num at hh
  constructor
  · letI : Fintype ↥(⊤ : Subgroup (Equiv.Perm (Fin 3))) := Fintype.ofFinite _
    exact RowWitness.row_failure n _ (fun h => ha (congrArg Subtype.val h))
  · letI : Fintype ↥(Subgroup.zpowers (Equiv.swap (0 : Fin 3) (1 : Fin 3))) := Fintype.ofFinite _
    exact RowWitness.row_failure n _ (fun h => ha (congrArg Subtype.val h))

#print axioms RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation
