# Project

## YoungSubgroupHasNoSubnormalChain: No subnormal chain from the nonnormal maximal Young subgroup

Main result; compiled and axiom-checked.

### Article

Section 1, unnumbered subgroup obstruction — exact quotation from the matching article TeX:
“Here $H=\langle(12)\rangle$ is maximal proper in $S_3$ and not normal,
so it admits no subnormal chain to $S_3$. This rules out that particular
sufficient construction, not every parallel protocol.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Section 1, unnumbered subgroup obstruction; p. 1; matching TeX english/s3-young-boundary-recovery.tex, line 62. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=1)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article §1, p. 1, subgroup obstruction, with Definition 2.1 conventions on p. 2: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=1. Checked the PDF and matching TeX. The report at input.defectReport contains no defect or correction for this endpoint. Fin 3 labels 0,1,2 represent article labels 1,2,3; permutation multiplication composes right to left. IsCoatom expresses maximal properness. The conclusion excludes subnormal chains, without excluding arbitrary parallel protocols. No owner amendment applies. The type elaborated successfully through the required shared compilation slot. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem YoungSubgroupHasNoSubnormalChain : let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure ({Equiv.swap (0 : Fin 3) (1 : Fin 3)} : Set (Equiv.Perm (Fin 3))); IsCoatom H ∧ ¬ Subgroup.Normal H ∧ ¬ Subgroup.IsSubnormal H
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibSubnormalProperNormal, MathlibSwap (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/YoungSubgroupHasNoSubnormalChain.json), [proof](Proofs/YoungSubgroupHasNoSubnormalChain.lean), [compilation evidence](evidence/YoungSubgroupHasNoSubnormalChain-compile.json).

## RightCosetPartitionAndPhasePreservingBranch: Example 2.2: Right cosets and retained relative phase

Main result; compiled and axiom-checked.

### Article

Example 2.2 — exact quotation from the matching article TeX:
“The cosets are $H=\{e,a\}$, $Hb=\{b,ab\}$ and
$Hc=\{c,ac\}$, where $ab=(123)$, $ba=(132)$ and $ba=ac$.
Thus $K_b(\alpha|b\rangle+\beta|ab\rangle)
=\alpha|e\rangle+\beta|a\rangle$. In particular its relative phase is retained.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 2.2; p. 2; matching TeX english/diagram-maps.tex, line 32. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article Example 2.2, p. 2, with Definition 2.1 conventions; read the matching english/diagram-maps.tex, lines 15–39, at revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/diagram-maps.tex#L15 . Checked input.defectReport (https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md) through the local repository copy: no statement defect or correction is reported for this example. The matching TeX supplies the article text; no unresolved source-access or missing-correction issue was encountered. No portal replacement or owner amendment applies. Article labels 1,2,3 are relabeled 0,1,2 in Fin 3; the Young blocks become {0,1} and {2}. Equiv.Perm multiplication composes right to left. Finset H indexes the actual subgroup basis; EuclideanSpace gives its standard orthonormal metric. J is the matrix-defined basis inclusion and K its genuine complex Hilbert adjoint, restricted to R. The cycle equalities are written by their actions on all three points; the final equality quantifies over arbitrary complex amplitudes without a normalization assumption. The returned type elaborated successfully using the required shared compilation slot with specific existing Mathlib imports; no theorem proof is claimed. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem RightCosetPartitionAndPhasePreservingBranch : let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let eH : {g : G // g ∈ H} := ⟨1, Finset.mem_insert_self 1 {a}⟩
let aH : {g : G // g ∈ H} :=
  ⟨a, Finset.mem_insert_of_mem (Finset.mem_singleton_self a)⟩
let bR : {r : G // r ∈ R} :=
  ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})⟩
let J : {r : G // r ∈ R} → LinearMap (RingHom.id Complex) (EuclideanSpace Complex {g : G // g ∈ H})
    (EuclideanSpace Complex G) := fun r =>
  Matrix.toEuclideanLin (fun (g : G) (h : {g : G // g ∈ H}) => if g = Subtype.val h * Subtype.val r then (1 : Complex) else 0)
let K := fun r : {r : G // r ∈ R} => LinearMap.adjoint (J r)
rightCoset 1 = H ∧
rightCoset b = {b, a * b} ∧
rightCoset c = {c, a * c} ∧
(a * b) 0 = 1 ∧ (a * b) 1 = 2 ∧ (a * b) 2 = 0 ∧
(b * a) 0 = 2 ∧ (b * a) 2 = 1 ∧ (b * a) 1 = 0 ∧
b * a = a * c ∧
∀ α β : Complex,
  K bR (α • EuclideanSpace.single b (1 : Complex) + β • EuclideanSpace.single (a * b) (1 : Complex)) =
    α • EuclideanSpace.single eH (1 : Complex) + β • EuclideanSpace.single aH (1 : Complex)
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibSwap, MathlibEuclideanMatrixAdjoint (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RightCosetPartitionAndPhasePreservingBranch.json), [proof](Proofs/RightCosetPartitionAndPhasePreservingBranch.lean), [compilation evidence](evidence/RightCosetPartitionAndPhasePreservingBranch-compile.json).

## ActualParabolicSpecialization: Proposition 2.3: Actual parabolic specialization

Main result; compiled and axiom-checked.

### Article

Proposition 2.3 — exact quotation from the matching article TeX:
“The ordered-block intersection matrix
$\bigl(|A_i\cap\sigma A_j|\bigr)_{ij}$ takes exactly the two values
\[
 \sigma=e:\begin{pmatrix}2&0\\0&1\end{pmatrix},\qquad
 \sigma=b:\begin{pmatrix}1&1\\1&0\end{pmatrix}.
\]
They classify $H\backslash G/H$ and have intersections
$L_0=H\cap eHe^{-1}=H$ and $L_1=H\cap bHb^{-1}=\{e\}$.
The two double cosets have sizes $2$ and $4$.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Proposition 2.3; p. 2; matching TeX english/diagram-maps.tex, line 39. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article Proposition 2.3, p. 2, with the ordered blocks and right-to-left permutation convention of Definition 2.1. Read matching english/diagram-maps.tex, lines 15–52: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/diagram-maps.tex#L39 . The inspected local TeX has no changes from that article revision. Checked input.defectReport, https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md, through the local repository copy at revision 0e90797214ee17b7ce8c1efbeed87474aef3e146: no statement defect or correction is reported for Proposition 2.3. Its distinction between two double-coset sectors and three right-coset outcomes is preserved. No inaccessible required source, missing correction, portal replacement or material owner amendment applies. The article points 1,2,3 are relabeled 0,1,2 in Fin 3; matrix rows and columns follow the ordered blocks {0,1},{2}. Equiv.Perm multiplication composes right to left. D is the actual Mathlib double coset HσH, and L is H intersected with σHσ⁻¹. Equality of matrices is equivalent to equality of double cosets; the displayed representative evaluations ensure that both matrix values occur. Set.ncard counts the finite double cosets. The endpoint contains no Hilbert-space claim, so orthonormal-basis and Kraus conventions require no extra parameters. The exact type elaborated successfully as ActualParabolicSpecialization : Prop in TranslationCheck.lean through the required shared compilation slot, using existing specific Mathlib imports and no upstream rebuild. This checks the translation type, not a proof of the theorem. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem ActualParabolicSpecialization : let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Finset G := {1, a}
let A : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {0, 1} else {2}
let M : G → Matrix (Fin 2) (Fin 2) Nat := fun σ i j =>
  Finset.card (A i ∩ Finset.image (fun x => σ x) (A j))
let M₀ : Matrix (Fin 2) (Fin 2) Nat := !![2, 0; 0, 1]
let M₁ : Matrix (Fin 2) (Fin 2) Nat := !![1, 1; 1, 0]
let D : G → Set G := fun σ => DoubleCoset.doubleCoset σ (H : Set G) (H : Set G)
let L : G → Finset G := fun σ =>
  H ∩ Finset.image (fun h => σ * h * σ⁻¹) H
M 1 = M₀ ∧
M b = M₁ ∧
(∀ σ : G, M σ = M₀ ∨ M σ = M₁) ∧
(∀ σ τ : G, M σ = M τ ↔ D σ = D τ) ∧
L 1 = H ∧
L b = {1} ∧
Set.ncard (D 1) = 2 ∧
Set.ncard (D b) = 4
```

Immediate internal dependencies: RightCosetPartitionAndPhasePreservingBranch.

Existing repository dependencies: none.

Immediate external dependencies: OwnerParabolicRepresentatives, OwnerParabolicIntersections, MathlibDoubleCosetMembership, MathlibFiniteSetCardinality (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ActualParabolicSpecialization.json), [proof](Proofs/ActualParabolicSpecialization.lean), [compilation evidence](evidence/ActualParabolicSpecialization-compile.json).

## ParabolicCellStabilizerEvaluation: Example 2.4: Parabolic cell stabilizers for the two representatives

Main result; compiled and axiom-checked.

### Article

Example 2.4 — exact quotation from the matching article TeX:
“For $\sigma=b$, the four cells are respectively
$\{1\},\{2\},\{3\},\varnothing$. Their symmetric groups are trivial,
so the common block stabilizer is trivial. For $\sigma=e$, the cell
$\{1,2\}$ contributes exactly $\langle(12)\rangle$.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 2.4; p. 2; matching TeX english/diagram-maps.tex, line 50. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article Example 2.4, p. 2, with Definition 2.1 and the common block stabilizer convention of Proposition 2.3: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=2 ; matching english/diagram-maps.tex lines 15–55 at the same revision. Read the local PDF page using PyMuPDF and the matching TeX; the TeX has no diff from the cited revision. Checked input.defectReport through its local counterpart source/status-and-corrections.md at repository HEAD 4c352659188cf56c9bc7a2b71f6d269a22e49a74: no statement defect or correction is reported for Example 2.4. Also inspected the relevant parabolic-cell discussion in research/diagram-bridge/REPORT.md. No unresolved source-access limitation or missing correction was found. No portal replacement or material owner amendment applies. Article point labels 1,2,3 and block indices 1,2 become 0,1,2 and 0,1 respectively; cells are listed in row-major order. Equiv.Perm multiplication composes right to left. Each cell symmetric group is embedded in the actual ambient S3 by extending permutations as the identity outside the cell, using MonoidHom.range of Equiv.Perm.ofSubtype. H is generated by a, with its exact carrier {1,a} included explicitly. L is the actual subgroup intersection H intersected with sigma H sigma inverse; the joins identify the common block stabilizer with the groups contributed by the intersection cells for the two specified representatives only. The identity cell contributes exactly H, and each of the four b-cell groups, including the empty-cell group, is trivial. The orthonormal group-basis and Kraus conventions have no occurrence in this purely group-theoretic endpoint. No individual proof steps or general external parabolic theorem are translated. EndpointCheck.lean elaborated this exact expression as ParabolicCellStabilizerEvaluation : Prop with Mathlib.GroupTheory.Perm.Subgroup and Mathlib.Algebra.Group.Subgroup.ZPowers.Basic through the prescribed shared compilation slot (compiler exit 0). Existing compiled Mathlib outputs were used without rebuilding upstream; this validates the statement type, not a proof of the theorem. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem ParabolicCellStabilizerEvaluation : let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let A : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {0, 1} else {2}
let cell : G → Fin 2 → Fin 2 → Finset (Fin 3) :=
  fun σ i j => A i ∩ Finset.image (fun x => σ x) (A j)
let blockSym : Finset (Fin 3) → Subgroup G := fun S =>
  MonoidHom.range (Equiv.Perm.ofSubtype (p := fun x => x ∈ S))
let H : Subgroup G := Subgroup.zpowers a
let L : G → Subgroup G := fun σ =>
  H ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj σ)) H
(∀ g : G, g ∈ H ↔ g = 1 ∨ g = a) ∧
cell b 0 0 = {0} ∧
cell b 0 1 = {1} ∧
cell b 1 0 = {2} ∧
cell b 1 1 = ∅ ∧
(∀ i j : Fin 2, blockSym (cell b i j) = (⊥ : Subgroup G)) ∧
(⨆ i : Fin 2, ⨆ j : Fin 2, blockSym (cell b i j)) = L b ∧
L b = (⊥ : Subgroup G) ∧
cell 1 0 0 = {0, 1} ∧
blockSym (cell 1 0 0) = H ∧
(⨆ i : Fin 2, ⨆ j : Fin 2, blockSym (cell 1 i j)) = L 1 ∧
L 1 = H
```

Immediate internal dependencies: ActualParabolicSpecialization.

Existing repository dependencies: none.

Immediate external dependencies: OwnerParabolicIntersections, MathlibPermSubtypeSupport (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ParabolicCellStabilizerEvaluation.json), [proof](Proofs/ParabolicCellStabilizerEvaluation.lean), [compilation evidence](evidence/ParabolicCellStabilizerEvaluation-compile.json).

## EvaluatedMackeyInclusionAndProjectionMaps: Theorem 2.5: Evaluated Mackey inclusion and projection maps

Main result; compiled and axiom-checked.

### Article

Theorem 2.5 — exact quotation from the matching article TeX:
“As an $(H,H)$-bimodule, $M=\mathbb C[G]$ has the decomposition
\[
 M_0=\mathbb C[H]\otimes_{\mathbb C[H]}\mathbb C[H]
       \simeq\mathbb C[H],\qquad
 M_1=\mathbb C[H]\otimes_{\mathbb C}\mathbb C[H],\qquad
 M\simeq M_0\oplus M_1.
\]
Xiao's inclusion and projection diagrams evaluate to
\begin{align*}
 \iota_0([k\otimes h])&=kh,&
 p_0(g)&=\begin{cases}[g\otimes e],&g\in H,\\0,&g\notin H,\end{cases}\\
 \iota_1(k\otimes h)&=kbh,&
 p_1(g)&=\sum_{\substack{u\in H\\gu^{-1}b^{-1}\in H}}
                 (gu^{-1}b^{-1})\otimes u.
\end{align*}
They satisfy $p_i\iota_j=\delta_{ij}$ and
$\iota_0p_0+\iota_1p_1=\mathrm{id}_M$.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Theorem 2.5; p. 3; matching TeX english/diagram-maps.tex, line 68. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article Theorem 2.5, p. 3, with Definition 2.1 conventions: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=3 ; matching english/diagram-maps.tex, lines 68–86. Read the local PDF page with PyMuPDF and the matching TeX. Both files match evidence/english-freeze.json and have no diff from the cited revision. Checked input.defectReport via local source/status-and-corrections.md at repository HEAD 4c352659188cf56c9bc7a2b71f6d269a22e49a74, and the relevant research/diagram-bridge/REPORT.md and ENGLISH_REVIEW.md passages: no statement defect or correction is reported for this exact theorem. No inaccessible required source or missing correction remains. Retain the article endpoint; no portal substitution or material owner amendment applies. Fin 3 labels 0,1,2 represent article labels 1,2,3; Equiv.Perm multiplication composes right to left. H is the subgroup generated by a, with its exact carrier {1,a} asserted in the conclusion; T is the top subgroup, a typed copy of G required by the owner API. Finsupp supplies complex group-basis coordinates. The selected endpoint is algebraic; its basis coordinates retain the article's orthonormal group-basis convention without adding the later Hilbert-normalization theorem. B0 is the actual balanced H-by-H biset quotient over H, and B1 is the actual quotient over the trivial subgroup; their free complex modules realize the two balanced tensor summands. E0 gives [k,h] mapped to kh, and E1 identifies the trivial-balanced summand with the ordinary tensor product's product basis. The inclusions and projections are evaluations of MackeyDiagrams.Diagram.mixedMultiplication and MackeyDiagrams.Diagram.mixedProjection with ordinary embeddings, representatives 1 and b, and intermediate groups H and bottom. The finite-fiber witnesses are constructed locally from finiteness, not assumed. mixedProduct and mixedPair transport the mixed ambient biset to the actual G basis. The p1 sum retains every u in H and exactly the condition g*u inverse*b inverse in H, with no change in factor order or scalar normalization. All four diagonal/off-diagonal composite identities and the sum-of-projectors identity are stated as linear-map equalities. The finite direct sum is represented by the product M0 × M1; E and its inverse are specified by the actual projections and inclusions, and its exterior H actions are explicitly intertwined. The owner biset convention acts by left multiplication and inverse right multiplication, so (s,t inverse) represents the physical right action by t. No proof steps, six-vector example, Hilbert-isometry endpoint, or circuit claim are translated. Actual owner reuse is the existing compatible closure of Alphabeta-Math/mackey-bimodule-diagrams-lean at e365e037251b6961dd46aad7dd37066d28745dcf, staged from fused-antisymmetrizer-centrality-lean at 80fb1c49de5f4b758a01ebb2adb0f638b4cfe81f, as recorded in evidence/owner-closure-staging.json and research/diagram-bridge/SUPPLIERS.md. That source has no general declared repository license; the ledger records explicit owner authorization, with no inferred relicensing. Installed mathlib is 048fffa1dbcd080d3058fab41d8c188168595c22 under Apache-2.0. EndpointCheck.lean elaborated this exact expression as Prop under the internal declaration name EvaluatedMackeyInclusionAndProjectionMaps using the prescribed shared-slot Lean v4.36.0-rc2 compiler and existing compiled imports. The compiler exited successfully and reported only propext, Classical.choice, and Quot.sound; no upstream rebuild occurred. This checks the translated statement and its local definitions, not a proof of the theorem. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem EvaluatedMackeyInclusionAndProjectionMaps : let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Subgroup G := Subgroup.zpowers a
let T : Subgroup G := ⊤
let inc : MackeyDiagrams.ConjEmbedding H T :=
  { toHom :=
      { toFun := fun h => ⟨h.val, Subgroup.mem_top h.val⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let idH := MackeyDiagrams.ConjEmbedding.id H
let tr : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup G) H :=
  { toHom := 1
    hasRepresentative := ⟨1, fun h => by
      have hh : (h : G) = 1 := h.property
      simp [hh]⟩ }
let d0 := MackeyDiagrams.Dot.id (inc.comp idH)
let d1 : MackeyDiagrams.Dot (inc.comp tr) (inc.comp tr) :=
  { element := ⟨b, Subgroup.mem_top b⟩
    intertwines := by
      intro h
      have hh : h = 1 := Subsingleton.elim h 1
      subst h
      simp }
let X := (MackeyDiagrams.Biset.restriction inc).tensor
  (MackeyDiagrams.Biset.induction inc)
let B0 := (MackeyDiagrams.Biset.induction idH).tensor
  (MackeyDiagrams.Biset.restriction idH)
let B1 := (MackeyDiagrams.Biset.induction tr).tensor
  (MackeyDiagrams.Biset.restriction tr)
letI : Fintype H := Fintype.ofFinite H
letI : Finite B0.carrier := by
  change Finite (Quotient _)
  infer_instance
letI : Finite B1.carrier := by
  change Finite (Quotient _)
  infer_instance
let M := Finsupp G Complex
let M0 := Finsupp B0.carrier Complex
let M1 := Finsupp B1.carrier Complex
let toG := Finsupp.lmapDomain Complex Complex
  (fun x : X.carrier => (MackeyDiagrams.Generator.mixedProduct inc inc x).val)
let fromG := Finsupp.lmapDomain Complex Complex
  (fun g : G => MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T))
let finite0 : ∀ z : X.carrier, Set.Finite
    {w : B0.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc idH idH d0 w = z} := fun _ => Set.toFinite _
let finite1 : ∀ z : X.carrier, Set.Finite
    {w : B1.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc tr tr d1 w = z} := fun _ => Set.toFinite _
let i0 : M0 →ₗ[Complex] M := toG.comp
  (MackeyDiagrams.Diagram.mixedMultiplication inc inc idH idH d0).eval.toLinearMap
let i1 : M1 →ₗ[Complex] M := toG.comp
  (MackeyDiagrams.Diagram.mixedMultiplication inc inc tr tr d1).eval.toLinearMap
let p0 : M →ₗ[Complex] M0 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc idH idH d0 finite0).eval.toLinearMap.comp fromG
let p1 : M →ₗ[Complex] M1 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc tr tr d1 finite1).eval.toLinearMap.comp fromG
let ketG : G → M := fun g => Finsupp.single g (1 : Complex)
let ket0 : H → H → M0 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction idH).pair
    (MackeyDiagrams.Biset.restriction idH) k h) (1 : Complex)
let ket1 : H → H → M1 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction tr).pair
    (MackeyDiagrams.Biset.restriction tr) k h) (1 : Complex)
(∀ g : G, g ∈ H ↔ g = 1 ∨ g = a) ∧
(∃ E0 : M0 ≃ₗ[Complex] Finsupp H Complex,
  ∀ k h : H, E0 (ket0 k h) = Finsupp.single (k * h) (1 : Complex)) ∧
(∃ E1 : M1 ≃ₗ[Complex] Finsupp (H × H) Complex,
  ∀ k h : H, E1 (ket1 k h) = Finsupp.single (k, h) (1 : Complex)) ∧
(∀ k h : H, i0 (ket0 k h) = ketG ((k : G) * (h : G))) ∧
(∀ g : G, p0 (ketG g) =
  if hg : g ∈ H then ket0 ⟨g, hg⟩ 1 else 0) ∧
(∀ k h : H, i1 (ket1 k h) = ketG ((k : G) * b * (h : G))) ∧
(∀ g : G, p1 (ketG g) =
  Finset.sum (Finset.univ : Finset H) (fun u : H =>
    if hk : g * (u : G)⁻¹ * b⁻¹ ∈ H
    then ket1 ⟨g * (u : G)⁻¹ * b⁻¹, hk⟩ u else 0)) ∧
p0.comp i0 = LinearMap.id ∧
p1.comp i1 = LinearMap.id ∧
p0.comp i1 = 0 ∧
p1.comp i0 = 0 ∧
i0.comp p0 + i1.comp p1 = LinearMap.id ∧
(∃ E : M ≃ₗ[Complex] (M0 × M1),
  (∀ v : M, E v = (p0 v, p1 v)) ∧
  (∀ (v0 : M0) (v1 : M1), E.symm (v0, v1) = i0 v0 + i1 v1) ∧
  (∀ (s t : H) (v : M),
    E (Finsupp.mapDomain (fun g : G => (s : G) * g * (t : G)) v) =
      (B0.actLinear Complex (s, t⁻¹) (E v).1,
       B1.actLinear Complex (s, t⁻¹) (E v).2)))
```

Immediate internal dependencies: ActualParabolicSpecialization, ParabolicCellStabilizerEvaluation.

Existing repository dependencies: none.

Immediate external dependencies: OwnerMixedMultiplication, OwnerMixedProjection, OwnerMixedInjectivity, OwnerMixedSupport, OwnerMackeyDiagonal, OwnerMackeyOffDiagonal, OwnerMackeyPartition, OwnerMackeyDirectSum, OwnerBalancedPairBalance, OwnerAmbientMixedEquiv (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/EvaluatedMackeyInclusionAndProjectionMaps.json), [proof](Proofs/EvaluatedMackeyInclusionAndProjectionMaps.lean), [compilation evidence](evidence/EvaluatedMackeyInclusionAndProjectionMaps-compile.json).

## FullSixVectorMackeyEvaluation: Example 2.6: The full six-vector evaluation

Main result; compiled and axiom-checked.

### Article

Example 2.6 — exact quotation from the matching article TeX:
“Identifying $M_0$ with $\mathbb C[H]$, the complete table is
\[
\begin{array}{c|c|c|c}
 g&p_0(g)&p_1(g)&(r,K_r|g\rangle)\\\hline
 e&e&0&(e,|e\rangle)\\
 a&a&0&(e,|a\rangle)\\
 b&0&e\otimes e&(b,|e\rangle)\\
 ab&0&a\otimes e&(b,|a\rangle)\\
 ba&0&e\otimes a&(c,|a\rangle)\\
 c=aba&0&a\otimes a&(c,|e\rangle)
\end{array}
\]
The four-dimensional Mackey sector therefore contains two distinct
two-dimensional logical coset outcomes.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Theorem 2.5, p. 3:
“As an $(H,H)$-bimodule, $M=\mathbb C[G]$ has the decomposition
\[
 M_0=\mathbb C[H]\otimes_{\mathbb C[H]}\mathbb C[H]
       \simeq\mathbb C[H],\qquad
 M_1=\mathbb C[H]\otimes_{\mathbb C}\mathbb C[H],\qquad
 M\simeq M_0\oplus M_1.
\]
Xiao's inclusion and projection diagrams evaluate to
\begin{align*}
 \iota_0([k\otimes h])&=kh,&
 p_0(g)&=\begin{cases}[g\otimes e],&g\in H,\\0,&g\notin H,\end{cases}\\
 \iota_1(k\otimes h)&=kbh,&
 p_1(g)&=\sum_{\substack{u\in H\\gu^{-1}b^{-1}\in H}}
                 (gu^{-1}b^{-1})\otimes u.
\end{align*}
They satisfy $p_i\iota_j=\delta_{ij}$ and
$\iota_0p_0+\iota_1p_1=\mathrm{id}_M$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 2.6; p. 3; matching TeX english/diagram-maps.tex, line 87. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article Example 2.6, PDF p. 3, with Definition 2.1 and the balanced-summand identifications of Theorem 2.5: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=3 ; matching english/diagram-maps.tex lines 87–105. Read the local PDF page with PyMuPDF and the matching TeX, including the required conventions and map definitions. The PDF and TeX hashes match evidence/english-freeze.json, and neither file differs from the cited revision. Checked input.defectReport through its complete local counterpart source/status-and-corrections.md at repository HEAD 5838db5ec57250a8a710c5373972b48db0d59924, and the relevant research/diagram-bridge/REPORT.md and ENGLISH_REVIEW.md passages. No statement defect or correction is reported for this exact example. The report's distinction between two Mackey sectors and three right-coset outcomes is preserved. No inaccessible required source or missing correction remains. The article endpoint is retained; no portal replacement or material owner amendment applies.

Article permutation labels 1,2,3 become Fin 3 labels 0,1,2; Equiv.Perm multiplication composes right to left. H is the actual subgroup generated by a, and its carrier {1,a} is stated explicitly. The ordered Young blocks are therefore {0,1} and {2}. R is exactly {1,b,c}, c is the transposition (0,2), and c=a*b*a is included. M0 and M1 are the free complex modules on the actual balanced biset quotients over H and the trivial subgroup, respectively, using the same local constructions as the prerequisite EvaluatedMackeyInclusionAndProjectionMaps. p0 and p1 are actual evaluations of MackeyDiagrams.Diagram.mixedProjection, transported from the mixed ambient biset by mixedPair. Their finite-fiber witnesses follow locally from finiteness and are not assumptions. E0 and E1 specify the canonical identifications [k,h]↦kh and [k,h]↦(k,h), so the six displayed rows have exactly the article's C[H] and tensor-product coordinates. Finsupp.single with coefficient one represents the article's quotient-basis ket, with the standard orthonormal basis convention; no additional Hilbert-orbit normalization factor is introduced.

J is the basis inclusion |h⟩↦|hr⟩ in standard orthonormal EuclideanSpace coordinates, and K is its genuine complex Hilbert adjoint. The row predicate states both Mackey projections, the selected representative, the retained ket, and zero output for every other representative in R. It preserves the ba row's c outcome and retained a, and the c row's retained identity. Vb and Vc are the spans in M1 of the two pairs of tensor-basis vectors assigned to those two outcomes. Their dimensions two, disjointness and sum equal to M1, together with dimension four of M1 and b≠c, express the final sentence about the nonidentity Mackey sector. Only the selected table and its dimensional conclusion are translated; no individual proof steps, general refinement theorem, circuit implementation, code distance, decoder correctness or fault-tolerance claim is added. This respects the physical-scope conventions in input.request without amending the article.

Actual owner supplier use includes MackeyDiagrams.ConjEmbedding, Dot, Biset.induction, Biset.restriction, Biset.tensor, Biset.pair, Generator.mixedPair, Generator.mixedMultiplicationBasis and Diagram.mixedProjection with its evaluation. The compiled closure is from Alphabeta-Math/mackey-bimodule-diagrams-lean at e365e037251b6961dd46aad7dd37066d28745dcf, staged from fused-antisymmetrizer-centrality-lean at 80fb1c49de5f4b758a01ebb2adb0f638b4cfe81f, as recorded in evidence/owner-closure-staging.json and research/diagram-bridge/SUPPLIERS.md. vendor/mackey-core/README.md records explicit owner authorization; upstream has no general declared repository license, and no blanket relicensing is inferred. Mathlib pin 048fffa1dbcd080d3058fab41d8c188168595c22 is under Apache-2.0.

EndpointCheck.lean elaborated this exact expression as FullSixVectorMackeyEvaluation : Prop using Mathlib.GroupTheory.Perm.Finite, Mathlib.Algebra.Group.Subgroup.ZPowers.Basic, Mathlib.Analysis.InnerProductSpace.Adjoint, Mathlib.LinearAlgebra.Dimension.Finrank, MackeyDiagrams.LinearDots and MackeyDiagrams.MackeyDirectSum. The prescribed shared-slot Lean v4.36.0-rc2 command exited 0, with a 180-second compiler timeout placed after slot acquisition. The declaration's axiom audit reports only propext, Classical.choice and Quot.sound. Existing compiled outputs were used without rebuilding upstream. This checks the statement and its local definitions, not a proof of the theorem. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem FullSixVectorMackeyEvaluation : let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Subgroup G := Subgroup.zpowers a
let T : Subgroup G := ⊤
let inc : MackeyDiagrams.ConjEmbedding H T :=
  { toHom :=
      { toFun := fun h => ⟨h.val, Subgroup.mem_top h.val⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let idH := MackeyDiagrams.ConjEmbedding.id H
let tr : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup G) H :=
  { toHom := 1
    hasRepresentative := ⟨1, fun h => by
      have hh : (h : G) = 1 := h.property
      simp [hh]⟩ }
let d0 := MackeyDiagrams.Dot.id (inc.comp idH)
let d1 : MackeyDiagrams.Dot (inc.comp tr) (inc.comp tr) :=
  { element := ⟨b, Subgroup.mem_top b⟩
    intertwines := by
      intro h
      have hh : h = 1 := Subsingleton.elim h 1
      subst h
      simp }
let X := (MackeyDiagrams.Biset.restriction inc).tensor
  (MackeyDiagrams.Biset.induction inc)
let B0 := (MackeyDiagrams.Biset.induction idH).tensor
  (MackeyDiagrams.Biset.restriction idH)
let B1 := (MackeyDiagrams.Biset.induction tr).tensor
  (MackeyDiagrams.Biset.restriction tr)
letI : Fintype H := Fintype.ofFinite H
letI : Finite B0.carrier := by
  change Finite (Quotient _)
  infer_instance
letI : Finite B1.carrier := by
  change Finite (Quotient _)
  infer_instance
let M := Finsupp G Complex
let M0 := Finsupp B0.carrier Complex
let M1 := Finsupp B1.carrier Complex
let fromG := Finsupp.lmapDomain Complex Complex
  (fun g : G => MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T))
let finite0 : ∀ z : X.carrier, Set.Finite
    {w : B0.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc idH idH d0 w = z} := fun _ => Set.toFinite _
let finite1 : ∀ z : X.carrier, Set.Finite
    {w : B1.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc tr tr d1 w = z} := fun _ => Set.toFinite _
let p0 : M →ₗ[Complex] M0 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc idH idH d0 finite0).eval.toLinearMap.comp fromG
let p1 : M →ₗ[Complex] M1 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc tr tr d1 finite1).eval.toLinearMap.comp fromG
let ketG : G → M := fun g => Finsupp.single g (1 : Complex)
let ket0 : H → H → M0 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction idH).pair
    (MackeyDiagrams.Biset.restriction idH) k h) (1 : Complex)
let ket1 : H → H → M1 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction tr).pair
    (MackeyDiagrams.Biset.restriction tr) k h) (1 : Complex)
let eH : H := 1
let aH : H := ⟨a, Subgroup.mem_zpowers a⟩
let R : Finset G := {1, b, c}
let J : G → LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex H) (EuclideanSpace Complex G) := fun r =>
  Matrix.toEuclideanLin (fun (g : G) (h : H) =>
    if g = (h : G) * r then (1 : Complex) else 0)
let K : G → LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex G) (EuclideanSpace Complex H) :=
  fun r => LinearMap.adjoint (J r)
let Vb : Submodule Complex M1 :=
  Submodule.span Complex ({ket1 eH eH, ket1 aH eH} : Set M1)
let Vc : Submodule Complex M1 :=
  Submodule.span Complex ({ket1 eH aH, ket1 aH aH} : Set M1)
(∀ g : G, g ∈ H ↔ g = 1 ∨ g = a) ∧
c = a * b * a ∧
(∃ (E0 : M0 ≃ₗ[Complex] Finsupp H Complex)
    (E1 : M1 ≃ₗ[Complex] Finsupp (H × H) Complex),
  (∀ k h : H, E0 (ket0 k h) = Finsupp.single (k * h) (1 : Complex)) ∧
  (∀ k h : H, E1 (ket1 k h) = Finsupp.single (k, h) (1 : Complex)) ∧
  (let row : G → Finsupp H Complex → Finsupp (H × H) Complex → G → H → Prop :=
    fun g v0 v1 r h =>
      E0 (p0 (ketG g)) = v0 ∧
      E1 (p1 (ketG g)) = v1 ∧
      r ∈ R ∧
      K r (EuclideanSpace.single g (1 : Complex)) =
        EuclideanSpace.single h (1 : Complex) ∧
      (∀ s : G, s ∈ R → s ≠ r →
        K s (EuclideanSpace.single g (1 : Complex)) = 0)
   row 1 (Finsupp.single eH (1 : Complex)) 0 1 eH ∧
   row a (Finsupp.single aH (1 : Complex)) 0 1 aH ∧
   row b 0 (Finsupp.single (eH, eH) (1 : Complex)) b eH ∧
   row (a * b) 0 (Finsupp.single (aH, eH) (1 : Complex)) b aH ∧
   row (b * a) 0 (Finsupp.single (eH, aH) (1 : Complex)) c aH ∧
   row c 0 (Finsupp.single (aH, aH) (1 : Complex)) c eH)) ∧
b ≠ c ∧
Module.finrank Complex M1 = 4 ∧
Module.finrank Complex Vb = 2 ∧
Module.finrank Complex Vc = 2 ∧
Disjoint Vb Vc ∧
Vb ⊔ Vc = ⊤
```

Immediate internal dependencies: EvaluatedMackeyInclusionAndProjectionMaps, RightCosetPartitionAndPhasePreservingBranch.

Existing repository dependencies: none.

Immediate external dependencies: MathlibEuclideanMatrixAdjoint, MathlibIndependentSpanDimension, MathlibIndependentDisjointSlices (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FullSixVectorMackeyEvaluation.json), [proof](Proofs/FullSixVectorMackeyEvaluation.lean), [compilation evidence](evidence/FullSixVectorMackeyEvaluation-compile.json).

## IdentitySectorOrbitNormalization: Example 2.8: Identity-sector normalized orbit and physical inclusion

Main result; compiled and axiom-checked.

### Article

Example 2.8 — exact quotation from the matching article TeX:
“For the identity sector,
$|[e,e]\rangle=(|e,e\rangle+|a,a\rangle)/\sqrt2$ and
$m_e|[e,e]\rangle=\sqrt2|e\rangle$. Its physical inclusion has factor
$1/\sqrt2$. The nonidentity sector has $L=1$ and no such factor.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 2.7, p. 3:
“For representative $\sigma$, put $L=H\cap\sigma H\sigma^{-1}$,
$\lambda(\ell)=\ell$ and $\mu(\ell)=\sigma^{-1}\ell\sigma$,
so the balanced relation uses these two embeddings into $H$.
Give the balanced quotient classes $[k,h]$ their orthonormal basis metric.
Alternatively, realize such a class inside the ordinary tensor Hilbert space
by the normalized orbit vector
\[
 |[k,h]\rangle=\frac1{\sqrt{|L|}}\sum_{\ell\in L}
 |k\lambda(\ell)^{-1}\rangle\otimes|\mu(\ell)h\rangle.
\]
For the latter realization, physical inclusion into $\mathbb C[G]$ is
$m_\sigma/\sqrt{|L|}$, where
$m_\sigma(|k\rangle\otimes|h\rangle)=|k\sigma h\rangle$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 2.8; p. 3; matching TeX english/diagram-maps.tex, line 128. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article Example 2.8, p. 3, with Definitions 2.1 and 2.7: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=3 and matching english/diagram-maps.tex, lines 113–133. Read the PDF page and matching TeX locally; those files have no diff from the cited article revision. Checked the local counterpart of input.defectReport, source/status-and-corrections.md, at repository HEAD 0e90797214ee17b7ce8c1efbeed87474aef3e146: no statement defect or correction is reported for this endpoint. No missing correction or unresolved source-access limitation was found. The article endpoint is retained, with no portal substitution or owner amendment. Fin 3 uses labels 0,1,2 for article labels 1,2,3; Equiv.Perm multiplication composes right to left. H is generated by the specified transposition, with its exact two-element carrier included in the conclusion. L is exactly the intersection expressed by membership and conjugation, and lam/mu retain the explicit embeddings. EuclideanSpace Complex (H × H) realizes the ordinary tensor register in its orthonormal product coordinates. The normalized orbit, multiplication map, and physical inclusion are defined locally, preserving the identity-sector 1/sqrt(2) factor and the nonidentity representative b with trivial L and factor one. Only this example and its defining conventions are translated; no general Mackey isometry or circuit claim is asserted. The type expression elaborated successfully as a Prop using Mathlib.Analysis.InnerProductSpace.PiL2, Mathlib.GroupTheory.Perm.Basic, and Mathlib.Algebra.Group.Subgroup.ZPowers.Basic through the required shared-slot compiler. This is a type check, not a proof of the theorem. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem IdentitySectorOrbitNormalization : let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Subgroup G := Subgroup.zpowers a
letI : Fintype H := Fintype.ofFinite H
letI : DecidableEq H := Classical.decEq H
let L : G → Type := fun σ => {ℓ : G // ℓ ∈ H ∧ σ⁻¹ * ℓ * σ ∈ H}
let lam : (σ : G) → L σ → H := fun _ ℓ => ⟨ℓ.val, ℓ.property.1⟩
let mu : (σ : G) → L σ → H := fun σ ℓ => ⟨σ⁻¹ * ℓ.val * σ, ℓ.property.2⟩
let ketHH : H × H → EuclideanSpace Complex (H × H) :=
  fun p => EuclideanSpace.single p (1 : Complex)
let ketG : G → EuclideanSpace Complex G :=
  fun g => EuclideanSpace.single g (1 : Complex)
let orbit : G → H → H → EuclideanSpace Complex (H × H) :=
  fun σ k h =>
    letI : Fintype (L σ) := Fintype.ofFinite (L σ)
    ((Real.sqrt (Fintype.card (L σ) : Real) : Complex)⁻¹) •
      Finset.sum Finset.univ (fun ℓ : L σ =>
        ketHH (k * (lam σ ℓ)⁻¹, mu σ ℓ * h))
let m : G → (EuclideanSpace Complex (H × H) →ₗ[Complex] EuclideanSpace Complex G) :=
  fun σ => Matrix.toEuclideanLin
    (fun g (p : H × H) => if g = (p.1 : G) * σ * (p.2 : G) then (1 : Complex) else 0)
let physical : G → (EuclideanSpace Complex (H × H) →ₗ[Complex] EuclideanSpace Complex G) :=
  fun σ =>
    letI : Fintype (L σ) := Fintype.ofFinite (L σ)
    ((Real.sqrt (Fintype.card (L σ) : Real) : Complex)⁻¹) • m σ
let aH : H := ⟨a, Subgroup.mem_zpowers a⟩
(∀ g : G, g ∈ H ↔ g = 1 ∨ g = a) ∧
(∀ ℓ : G, (ℓ ∈ H ∧ (1 : G)⁻¹ * ℓ * 1 ∈ H) ↔ ℓ ∈ H) ∧
(∀ ℓ : G, (ℓ ∈ H ∧ b⁻¹ * ℓ * b ∈ H) ↔ ℓ = 1) ∧
Nat.card (L 1) = 2 ∧ Nat.card (L b) = 1 ∧
orbit 1 1 1 = ((Real.sqrt 2 : Complex)⁻¹) • (ketHH (1, 1) + ketHH (aH, aH)) ∧
‖orbit 1 1 1‖ = 1 ∧
m 1 (orbit 1 1 1) = (Real.sqrt 2 : Complex) • ketG 1 ∧
physical 1 = ((Real.sqrt 2 : Complex)⁻¹) • m 1 ∧
physical 1 (orbit 1 1 1) = ketG 1 ∧
physical b = m b ∧
(∀ k h : H, orbit b k h = ketHH (k, h) ∧
  physical b (orbit b k h) = ketG ((k : G) * b * (h : G)))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixAdjointProduct, MathlibFiniteCyclicSubgroupEnumeration, MathlibEuclideanBasisInner (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/IdentitySectorOrbitNormalization.json), [proof](Proofs/IdentitySectorOrbitNormalization.lean), [compilation evidence](evidence/IdentitySectorOrbitNormalization-compile.json).

## BalancedSummandHilbertIsometries: Balanced-summand inclusion isometries and unitary Mackey decomposition

Main result; compiled and axiom-checked.

### Article

Section 2.1, unnumbered Hilbert-normalization result — exact quotation from the matching article TeX:
“The normalization follows because all $|L|$ summands have the same
multiplication image. With the quotient-basis metric, $\iota_i$ is already
an isometry, $p_i=\iota_i^\dagger$, and $(p_0,p_1)$ is unitary.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Theorem 2.5, p. 3:
“As an $(H,H)$-bimodule, $M=\mathbb C[G]$ has the decomposition
\[
 M_0=\mathbb C[H]\otimes_{\mathbb C[H]}\mathbb C[H]
       \simeq\mathbb C[H],\qquad
 M_1=\mathbb C[H]\otimes_{\mathbb C}\mathbb C[H],\qquad
 M\simeq M_0\oplus M_1.
\]
Xiao's inclusion and projection diagrams evaluate to
\begin{align*}
 \iota_0([k\otimes h])&=kh,&
 p_0(g)&=\begin{cases}[g\otimes e],&g\in H,\\0,&g\notin H,\end{cases}\\
 \iota_1(k\otimes h)&=kbh,&
 p_1(g)&=\sum_{\substack{u\in H\\gu^{-1}b^{-1}\in H}}
                 (gu^{-1}b^{-1})\otimes u.
\end{align*}
They satisfy $p_i\iota_j=\delta_{ij}$ and
$\iota_0p_0+\iota_1p_1=\mathrm{id}_M$.”

Hypotheses/conventions — Definition 2.7, p. 3:
“For representative $\sigma$, put $L=H\cap\sigma H\sigma^{-1}$,
$\lambda(\ell)=\ell$ and $\mu(\ell)=\sigma^{-1}\ell\sigma$,
so the balanced relation uses these two embeddings into $H$.
Give the balanced quotient classes $[k,h]$ their orthonormal basis metric.
Alternatively, realize such a class inside the ordinary tensor Hilbert space
by the normalized orbit vector
\[
 |[k,h]\rangle=\frac1{\sqrt{|L|}}\sum_{\ell\in L}
 |k\lambda(\ell)^{-1}\rangle\otimes|\mu(\ell)h\rangle.
\]
For the latter realization, physical inclusion into $\mathbb C[G]$ is
$m_\sigma/\sqrt{|L|}$, where
$m_\sigma(|k\rangle\otimes|h\rangle)=|k\sigma h\rangle$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Section 2.1, unnumbered Hilbert-normalization result; p. 3; matching TeX english/diagram-maps.tex, line 134. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article, Section 2.1, unnumbered Hilbert-normalization endpoint, p. 3, immediately after Example 2.8, with Definitions 2.1 and 2.7 and the maps of Theorem 2.5: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=3 ; matching english/diagram-maps.tex, lines 113–136. Read the local PDF page and matching TeX. Both hashes match evidence/english-freeze.json and both files have no diff from the cited revision. Checked input.defectReport through its complete local counterpart source/status-and-corrections.md at repository HEAD 5838db5ec57250a8a710c5373972b48db0d59924, together with research/diagram-bridge/REPORT.md and ENGLISH_REVIEW.md. No statement defect is reported for this endpoint. The historical review request to define the balanced embeddings is already incorporated in the frozen article and recorded in evidence/english-freeze.json; no missing correction or unresolved required-source access remains. Retain the article endpoint. No portal substitution or material owner amendment applies.

Fin 3 labels 0,1,2 represent article points 1,2,3, and permutation multiplication composes right to left. H is the subgroup generated by the specified transposition, hence exactly {e,a}. B0 and B1 are the actual balanced biset quotient bases over H and the trivial subgroup, respectively, with the identity embeddings in the first sector and the unique trivial embeddings in the b sector. These are precisely the two specializations of the article's lambda and mu. The complex free modules use those quotient classes as basis vectors. Their Hilbert realizations are EuclideanSpace Complex B0.carrier and EuclideanSpace Complex B1.carrier, so each quotient class is orthonormal as required. i0,i1,p0,p1 are evaluations of the owner's typed inclusion/projection diagrams, transported through mixedProduct and mixedPair to the actual G basis. Finite-fiber witnesses are constructed locally, not added as hypotheses. I0,I1,P0,P1 are their matrices in these bases, with entries obtained by applying the actual evaluated maps to basis vectors. The two Isometry assertions refer to the corresponding complex linear maps between Euclidean spaces; Matrix.conjTranspose is their Hilbert adjoint, including coefficient conjugation. U stacks the actual projection matrices using Sum B0.carrier B1.carrier as the orthonormal basis of the orthogonal direct sum. Both U-adjoint-times-U and U-times-U-adjoint identities express precisely that (p0,p1) is unitary. There is no extra square-root scaling in this quotient-basis metric. The alternative normalized-orbit realization in an ordinary tensor space specifies an equivalent metric convention; its separate Example 2.8 is not translated again. Only the selected three conclusions and their defining objects are translated, with no proof steps or additional prerequisite IDs. The owner request's distinctions between ideal coherence, microscopic implementation, encoded distance and circuit fault distance are preserved: this endpoint asserts Hilbert properties of the Mackey maps and no circuit or noise claim.

Actual supplier use: MackeyDiagrams.ConjEmbedding, Dot, Biset.induction, Biset.restriction, Biset.tensor, Generator.mixedProduct, Generator.mixedPair, Generator.mixedMultiplicationBasis, Diagram.mixedMultiplication, Diagram.mixedProjection and Diagram.eval from the compatible source closure of Alphabeta-Math/mackey-bimodule-diagrams-lean at e365e037251b6961dd46aad7dd37066d28745dcf. vendor/mackey-core/README.md records explicit owner authorization and retained attribution; upstream declares no general repository license, and no blanket MIT/Apache license is inferred. Mathlib pin is 048fffa1dbcd080d3058fab41d8c188168595c22, under Apache-2.0. EndpointCheck.lean elaborated the returned expression as BalancedSummandHilbertIsometries : Prop with MackeyDiagrams.Diagram, Mathlib.GroupTheory.Perm.Basic, Mathlib.Algebra.Group.Subgroup.ZPowers.Basic and Mathlib.Analysis.InnerProductSpace.PiL2. The prescribed shared-slot Lean v4.36.0-rc2 check exited 0, with its 180-second compiler timeout starting after slot acquisition, using existing compiled outputs without an upstream rebuild. The statement declaration uses only propext, Classical.choice and Quot.sound. This is verification of the statement expression and its local definitions, not a proof of the theorem. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem BalancedSummandHilbertIsometries : let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Subgroup G := Subgroup.zpowers a
let T : Subgroup G := ⊤
let inc : MackeyDiagrams.ConjEmbedding H T :=
  { toHom :=
      { toFun := fun h => ⟨h.val, Subgroup.mem_top h.val⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let idH := MackeyDiagrams.ConjEmbedding.id H
let tr : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup G) H :=
  { toHom := 1
    hasRepresentative := ⟨1, fun h => by
      have hh : (h : G) = 1 := h.property
      simp [hh]⟩ }
let d0 := MackeyDiagrams.Dot.id (inc.comp idH)
let d1 : MackeyDiagrams.Dot (inc.comp tr) (inc.comp tr) :=
  { element := ⟨b, Subgroup.mem_top b⟩
    intertwines := by
      intro h
      have hh : h = 1 := Subsingleton.elim h 1
      subst h
      simp }
let X := (MackeyDiagrams.Biset.restriction inc).tensor
  (MackeyDiagrams.Biset.induction inc)
let B0 := (MackeyDiagrams.Biset.induction idH).tensor
  (MackeyDiagrams.Biset.restriction idH)
let B1 := (MackeyDiagrams.Biset.induction tr).tensor
  (MackeyDiagrams.Biset.restriction tr)
letI : Fintype H := Fintype.ofFinite H
letI : Finite B0.carrier := by
  change Finite (Quotient _)
  infer_instance
letI : Finite B1.carrier := by
  change Finite (Quotient _)
  infer_instance
letI : Fintype B0.carrier := Fintype.ofFinite B0.carrier
letI : Fintype B1.carrier := Fintype.ofFinite B1.carrier
letI : DecidableEq B0.carrier := Classical.decEq B0.carrier
letI : DecidableEq B1.carrier := Classical.decEq B1.carrier
let M := Finsupp G Complex
let M0 := Finsupp B0.carrier Complex
let M1 := Finsupp B1.carrier Complex
let toG := Finsupp.lmapDomain Complex Complex
  (fun x : X.carrier => (MackeyDiagrams.Generator.mixedProduct inc inc x).val)
let fromG := Finsupp.lmapDomain Complex Complex
  (fun g : G => MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T))
let finite0 : ∀ z : X.carrier, Set.Finite
    {w : B0.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc idH idH d0 w = z} := fun _ => Set.toFinite _
let finite1 : ∀ z : X.carrier, Set.Finite
    {w : B1.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc tr tr d1 w = z} := fun _ => Set.toFinite _
let i0 : M0 →ₗ[Complex] M := toG.comp
  (MackeyDiagrams.Diagram.mixedMultiplication inc inc idH idH d0).eval.toLinearMap
let i1 : M1 →ₗ[Complex] M := toG.comp
  (MackeyDiagrams.Diagram.mixedMultiplication inc inc tr tr d1).eval.toLinearMap
let p0 : M →ₗ[Complex] M0 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc idH idH d0 finite0).eval.toLinearMap.comp fromG
let p1 : M →ₗ[Complex] M1 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc tr tr d1 finite1).eval.toLinearMap.comp fromG
let I0 : Matrix G B0.carrier Complex :=
  fun g w => i0 (Finsupp.single w (1 : Complex)) g
let I1 : Matrix G B1.carrier Complex :=
  fun g w => i1 (Finsupp.single w (1 : Complex)) g
let P0 : Matrix B0.carrier G Complex :=
  fun w g => p0 (Finsupp.single g (1 : Complex)) w
let P1 : Matrix B1.carrier G Complex :=
  fun w g => p1 (Finsupp.single g (1 : Complex)) w
let U : Matrix (Sum B0.carrier B1.carrier) G Complex :=
  fun w g => Sum.elim (fun w0 => P0 w0 g) (fun w1 => P1 w1 g) w
Isometry (Matrix.toEuclideanLin I0) ∧
Isometry (Matrix.toEuclideanLin I1) ∧
P0 = Matrix.conjTranspose I0 ∧
P1 = Matrix.conjTranspose I1 ∧
Matrix.conjTranspose U * U = 1 ∧
U * Matrix.conjTranspose U = 1
```

Immediate internal dependencies: EvaluatedMackeyInclusionAndProjectionMaps, IdentitySectorOrbitNormalization.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixAdjointProduct, OwnerMixedMultiplication, OwnerMixedProjection, OwnerMixedInjectivity, OwnerMixedSupport, OwnerAmbientMixedEquiv, MathlibEuclideanMatrixAdjoint (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/BalancedSummandHilbertIsometries.json), [proof](Proofs/BalancedSummandHilbertIsometries.lean), [compilation evidence](evidence/BalancedSummandHilbertIsometries-compile.json).

## RefinementToTheDesiredInstrument: Theorem 2.9: Refinement to the desired instrument

Main result; compiled and axiom-checked.

### Article

Theorem 2.9 — exact quotation from the matching article TeX:
“Let $R_a|h\rangle=|ha\rangle$. Under the preceding identifications,
\[
 K_e=p_0,\qquad K_b=(\mathrm{id}\otimes\langle e|)p_1,\qquad
 K_c=R_a(\mathrm{id}\otimes\langle a|)p_1.
\]
Writing $P_{Hr}=\sum_{g\in Hr}|g\rangle\langle g|$,
we have $K_r^\dagger K_r=P_{Hr}$,
$\sum_rK_r^\dagger K_r=\mathrm{id}$ and
\[
 W=\sum_{r\in\mathcal R}|r\rangle\otimes K_r:
 \mathbb C[G]\longrightarrow\mathbb C[\mathcal R]\otimes\mathbb C[H]
\]
is unitary. Measuring its first output is the coset instrument.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Theorem 2.5, p. 3:
“As an $(H,H)$-bimodule, $M=\mathbb C[G]$ has the decomposition
\[
 M_0=\mathbb C[H]\otimes_{\mathbb C[H]}\mathbb C[H]
       \simeq\mathbb C[H],\qquad
 M_1=\mathbb C[H]\otimes_{\mathbb C}\mathbb C[H],\qquad
 M\simeq M_0\oplus M_1.
\]
Xiao's inclusion and projection diagrams evaluate to
\begin{align*}
 \iota_0([k\otimes h])&=kh,&
 p_0(g)&=\begin{cases}[g\otimes e],&g\in H,\\0,&g\notin H,\end{cases}\\
 \iota_1(k\otimes h)&=kbh,&
 p_1(g)&=\sum_{\substack{u\in H\\gu^{-1}b^{-1}\in H}}
                 (gu^{-1}b^{-1})\otimes u.
\end{align*}
They satisfy $p_i\iota_j=\delta_{ij}$ and
$\iota_0p_0+\iota_1p_1=\mathrm{id}_M$.”

Hypotheses/conventions — Definition 2.7, p. 3:
“For representative $\sigma$, put $L=H\cap\sigma H\sigma^{-1}$,
$\lambda(\ell)=\ell$ and $\mu(\ell)=\sigma^{-1}\ell\sigma$,
so the balanced relation uses these two embeddings into $H$.
Give the balanced quotient classes $[k,h]$ their orthonormal basis metric.
Alternatively, realize such a class inside the ordinary tensor Hilbert space
by the normalized orbit vector
\[
 |[k,h]\rangle=\frac1{\sqrt{|L|}}\sum_{\ell\in L}
 |k\lambda(\ell)^{-1}\rangle\otimes|\mu(\ell)h\rangle.
\]
For the latter realization, physical inclusion into $\mathbb C[G]$ is
$m_\sigma/\sqrt{|L|}$, where
$m_\sigma(|k\rangle\otimes|h\rangle)=|k\sigma h\rangle$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Theorem 2.9; p. 4; matching TeX english/diagram-maps.tex, line 140. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article Theorem 2.9, “Refinement to the desired instrument,” PDF p. 4: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=4 ; matching english/diagram-maps.tex lines 140–155, with the conventions of Definition 2.1, the evaluated maps of Theorem 2.5 and the quotient-basis Hilbert metric of Definition 2.7. Read the local PDF page using PyMuPDF and the matching TeX, including those defining passages. PDF SHA256 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1 and TeX SHA256 c0549cf225a3e8d86a4178569d4fe324287e805d5ced6c2cce2ed8087950b256 match evidence/english-freeze.json. Git reports no difference in these files from the cited revision.

Checked input.defectReport through its complete local counterpart source/status-and-corrections.md at repository HEAD 5838db5ec57250a8a710c5373972b48db0d59924, SHA256 bea117772d2f65500c17b92d585cbba60a0600ebbf9ae67843f505323837baff. Also read research/formalization-route-notes.md, research/diagram-adjoint-conventions.md, research/diagram-bridge/SUPPLIERS.md and the relevant ENGLISH_REVIEW.md discussion. No statement defect or correction is reported for this theorem. The historical editorial requests to define the balanced embeddings and coset projector are already incorporated in the frozen source. The report's distinction between two Mackey sectors and three right-coset outcomes, including the necessary right-a frame correction, agrees with the selected statement. Retain the article endpoint, with no portal substitution. No required source was inaccessible and no missing correction was found; remote copies were not independently fetched because the pinned local article and TeX were available.

Fin 3 points 0,1,2 represent article points 1,2,3. Equiv.Perm multiplication composes right to left. The three swaps define exactly a,b,c; H is the actual subgroup generated by a, hence {e,a}, the Young subgroup of ordered blocks {0,1} and {2}. R is the subtype of exactly the three representatives in {1,b,c}; each outcome is the right coset Hr. All index sets are finite. Fintype.ofFinite supplies local enumerations without additional hypotheses.

The statement retains the actual evaluated Mackey projections: p0 and p1 are evaluations of MackeyDiagrams.Diagram.mixedProjection for the ordinary inclusion H into G, with identity-sector intersection H and b-sector intersection the trivial subgroup. They are transported from the mixed ambient biset via mixedPair. M0 and M1 are free complex modules on the actual balanced quotient bases B0 and B1. Finite-fiber witnesses are constructed from finiteness, not assumed. The existential linear equivalences E0 and E1 express precisely the preceding identifications [k,h] mapped to kh and [k,h] mapped to (k,h); their actions are specified on every quotient-basis vector, so the theorem cannot choose unrelated projections or identifications. P0 and P1 are matrices of those actual evaluated maps after those identifications. No six-vector table, upstream decomposition proof or individual source proof step is added as a separate endpoint.

J r is exactly the basis inclusion |h> mapped to |hr>. K r is its genuine complex Hilbert adjoint, represented by Matrix.conjTranspose in orthonormal bases, including coefficient conjugation. The matrix Ra sends |k> to |k*aH>, retaining right multiplication. slice u is id tensor <u| under the orthonormal pair-basis identification of C[H] tensor C[H] with C[H x H]. Thus the three asserted matrix equalities are exactly K_e=p0, K_b=(id tensor <e|)p1 and K_c=Ra(id tensor <a|)p1. No square-root factor occurs with the quotient-basis metric. The normalized-orbit realization from Definition 2.7 is an equivalent alternative metric realization, not an extra scaling of these quotient-basis maps.

P r is the sum over h in H of the rank-one basis projectors onto |hr>; right multiplication is injective, so it is exactly the article's sum over g in Hr. The effects identity is asserted for every representative in R and their finite sum equals the actual identity on C[G]. W has rows (r,h) with coefficients K_r(h,g), exactly the orthonormal product-basis realization of the stated sum |r> tensor K_r. Both W-adjoint-times-W and W-times-W-adjoint equal the respective identities, preserving surjectivity as well as isometry.

The last sentence is made explicit as an operator identity for the measurement instrument. Q r is the orthogonal projector |r><r| tensor id on the output product basis. discard r identifies its r-labelled subspace with the retained C[H]. For every input matrix rho, projecting W rho W-adjoint by Q r and discarding that fixed classical label gives exactly K_r rho K_r-adjoint. This includes all density operators and subnormalized states without adding positivity or normalization assumptions to an equality valid for arbitrary operators. The projected first output is measured in the declared representative basis, not a finer group-basis measurement of the retained H system. No postselection normalization is substituted for the instrument's unnormalized branch map.

Owner scope clarification from input.request is preserved: this theorem concerns an ideal coherent finite-dimensional instrument. It does not assert a microscopic circuit implementation, encoded distance, circuit fault distance, noise resilience or decoder correctness. This is the existing owner's explicit physical-scope convention, not a defect in the original article or an amendment of its mathematical statement. No separate owner amendment request ID was supplied or invented.

EndpointCheck.lean elaborated the exact returned expression as RefinementToTheDesiredInstrument : Prop using the existing compiled imports Mathlib.Basic.Complex.Basic, Mathlib.GroupTheory.Perm.Finite, Mathlib.Algebra.Group.Subgroup.ZPowers.Basic, Mathlib.LinearAlgebra.Matrix.ConjTranspose, MackeyDiagrams.LinearDots and MackeyDiagrams.MackeyDirectSum. Every Lean invocation used the prescribed shared compilation-slot wrapper and Lean v4.36.0-rc2 with -j1; each 180-second compiler timeout was started after slot acquisition. The final check exited 0 without warnings and its axiom audit lists only propext, Classical.choice and Quot.sound. Initial checks exposed missing Complex and Fintype G support; the final imports and local finite instance repair these without changing the mathematical statement. There was no memory failure, compiler timeout or slot-wait expiry. No upstream build was performed. This checks the statement and its local defining objects, not a proof of the theorem.

Actual supplier use includes MackeyDiagrams.ConjEmbedding, Dot, Biset.induction, Biset.restriction, Biset.tensor, Biset.pair, Generator.mixedPair, Generator.mixedMultiplicationBasis and Diagram.mixedProjection with its evaluation. The compatible compiled core is from Alphabeta-Math/mackey-bimodule-diagrams-lean at e365e037251b6961dd46aad7dd37066d28745dcf, staged from fused-antisymmetrizer-centrality-lean at 80fb1c49de5f4b758a01ebb2adb0f638b4cfe81f, as recorded in the supplier inventory. vendor/mackey-core/README.md records owner authorization; no general upstream repository license is declared and no blanket license is inferred. Mathlib pin 048fffa1dbcd080d3058fab41d8c188168595c22 is under Apache-2.0. Matrix.conjTranspose, matrix multiplication and finite sums supply the concrete operator language; Matrix.conjTranspose_mul was checked available, without claiming its use in a theorem proof. No physicslib result is used. The selected dependencies and prerequisite plan remain unchanged; the canonical identifications are part of this endpoint and require no new prerequisite ID. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem RefinementToTheDesiredInstrument : let G := Equiv.Perm (Fin 3)
letI : Fintype G := Fintype.ofFinite G
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Subgroup G := Subgroup.zpowers a
let T : Subgroup G := ⊤
let inc : MackeyDiagrams.ConjEmbedding H T :=
  { toHom :=
      { toFun := fun h => ⟨h.val, Subgroup.mem_top h.val⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let idH := MackeyDiagrams.ConjEmbedding.id H
let tr : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup G) H :=
  { toHom := 1
    hasRepresentative := ⟨1, fun h => by
      have hh : (h : G) = 1 := h.property
      simp [hh]⟩ }
let d0 := MackeyDiagrams.Dot.id (inc.comp idH)
let d1 : MackeyDiagrams.Dot (inc.comp tr) (inc.comp tr) :=
  { element := ⟨b, Subgroup.mem_top b⟩
    intertwines := by
      intro h
      have hh : h = 1 := Subsingleton.elim h 1
      subst h
      simp }
let X := (MackeyDiagrams.Biset.restriction inc).tensor
  (MackeyDiagrams.Biset.induction inc)
let B0 := (MackeyDiagrams.Biset.induction idH).tensor
  (MackeyDiagrams.Biset.restriction idH)
let B1 := (MackeyDiagrams.Biset.induction tr).tensor
  (MackeyDiagrams.Biset.restriction tr)
letI : Fintype H := Fintype.ofFinite H
letI : Finite B0.carrier := by
  change Finite (Quotient _)
  infer_instance
letI : Finite B1.carrier := by
  change Finite (Quotient _)
  infer_instance
let M := Finsupp G Complex
let M0 := Finsupp B0.carrier Complex
let M1 := Finsupp B1.carrier Complex
let fromG := Finsupp.lmapDomain Complex Complex
  (fun g : G => MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T))
let finite0 : ∀ z : X.carrier, Set.Finite
    {w : B0.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc idH idH d0 w = z} := fun _ => Set.toFinite _
let finite1 : ∀ z : X.carrier, Set.Finite
    {w : B1.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc tr tr d1 w = z} := fun _ => Set.toFinite _
let p0 : M →ₗ[Complex] M0 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc idH idH d0 finite0).eval.toLinearMap.comp fromG
let p1 : M →ₗ[Complex] M1 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc tr tr d1 finite1).eval.toLinearMap.comp fromG
let ketG : G → M := fun g => Finsupp.single g (1 : Complex)
let ket0 : H → H → M0 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction idH).pair
    (MackeyDiagrams.Biset.restriction idH) k h) (1 : Complex)
let ket1 : H → H → M1 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction tr).pair
    (MackeyDiagrams.Biset.restriction tr) k h) (1 : Complex)
let eH : H := 1
let aH : H := ⟨a, Subgroup.mem_zpowers a⟩
let Rset : Finset G := {1, b, c}
let R := {r : G // r ∈ Rset}
letI : Fintype R := Fintype.ofFinite R
let J : G → Matrix G H Complex := fun r g h =>
  if g = (h : G) * r then 1 else 0
let K : G → Matrix H G Complex := fun r => Matrix.conjTranspose (J r)
let Ra : Matrix H H Complex := fun h k => if h = k * aH then 1 else 0
let slice : H → Matrix H (H × H) Complex := fun u h z =>
  if z = (h, u) then 1 else 0
let P : G → Matrix G G Complex := fun r x y =>
  Finset.sum Finset.univ (fun h : H =>
    if x = (h : G) * r ∧ y = (h : G) * r then (1 : Complex) else 0)
let W : Matrix (R × H) G Complex := fun z g => K z.1.val z.2 g
let Q : R → Matrix (R × H) (R × H) Complex := fun r x y =>
  if x = y ∧ x.1 = r then 1 else 0
let discard : R → Matrix H (R × H) Complex := fun r h z =>
  if z = (r, h) then 1 else 0
(∃ (E0 : LinearEquiv (RingHom.id Complex) M0 (Finsupp H Complex))
    (E1 : LinearEquiv (RingHom.id Complex) M1 (Finsupp (H × H) Complex)),
  (∀ k h : H, E0 (ket0 k h) = Finsupp.single (k * h) (1 : Complex)) ∧
  (∀ k h : H, E1 (ket1 k h) = Finsupp.single (k, h) (1 : Complex)) ∧
  (let P0 : Matrix H G Complex := fun h g => E0 (p0 (ketG g)) h
   let P1 : Matrix (H × H) G Complex := fun z g => E1 (p1 (ketG g)) z
   K 1 = P0 ∧
   K b = slice eH * P1 ∧
   K c = Ra * (slice aH * P1))) ∧
(∀ r : R, Matrix.conjTranspose (K r.val) * K r.val = P r.val) ∧
Finset.sum Finset.univ (fun r : R => Matrix.conjTranspose (K r.val) * K r.val) =
  (1 : Matrix G G Complex) ∧
Matrix.conjTranspose W * W = (1 : Matrix G G Complex) ∧
W * Matrix.conjTranspose W = (1 : Matrix (R × H) (R × H) Complex) ∧
(∀ (r : R) (ρ : Matrix G G Complex),
  discard r * (Q r * (W * ρ * Matrix.conjTranspose W) * Q r) *
      Matrix.conjTranspose (discard r) =
    K r.val * ρ * Matrix.conjTranspose (K r.val))
```

Immediate internal dependencies: FullSixVectorMackeyEvaluation, BalancedSummandHilbertIsometries, FiniteKrausRepresentation, FiniteProjectiveMeasurement.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixAdjointProduct (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RefinementToTheDesiredInstrument.json), [proof](Proofs/RefinementToTheDesiredInstrument.lean), [compilation evidence](evidence/RefinementToTheDesiredInstrument-compile.json).

## NecessaryCosetFrameCorrection: Example 2.10: The necessary frame correction on the c branch

Main result; compiled and axiom-checked.

### Article

Example 2.10 — exact quotation from the matching article TeX:
“$p_1(c)=|a\rangle|a\rangle$; the refinement first selects the second
$|a\rangle$ and then uses $R_a$, giving $K_c|c\rangle=|e\rangle$.
Omitting $R_a$ would give the wrong retained qubit frame.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Theorem 2.5, p. 3:
“As an $(H,H)$-bimodule, $M=\mathbb C[G]$ has the decomposition
\[
 M_0=\mathbb C[H]\otimes_{\mathbb C[H]}\mathbb C[H]
       \simeq\mathbb C[H],\qquad
 M_1=\mathbb C[H]\otimes_{\mathbb C}\mathbb C[H],\qquad
 M\simeq M_0\oplus M_1.
\]
Xiao's inclusion and projection diagrams evaluate to
\begin{align*}
 \iota_0([k\otimes h])&=kh,&
 p_0(g)&=\begin{cases}[g\otimes e],&g\in H,\\0,&g\notin H,\end{cases}\\
 \iota_1(k\otimes h)&=kbh,&
 p_1(g)&=\sum_{\substack{u\in H\\gu^{-1}b^{-1}\in H}}
                 (gu^{-1}b^{-1})\otimes u.
\end{align*}
They satisfy $p_i\iota_j=\delta_{ij}$ and
$\iota_0p_0+\iota_1p_1=\mathrm{id}_M$.”

Hypotheses/conventions — Theorem 2.9, p. 4:
“Let $R_a|h\rangle=|ha\rangle$. Under the preceding identifications,
\[
 K_e=p_0,\qquad K_b=(\mathrm{id}\otimes\langle e|)p_1,\qquad
 K_c=R_a(\mathrm{id}\otimes\langle a|)p_1.
\]
Writing $P_{Hr}=\sum_{g\in Hr}|g\rangle\langle g|$,
we have $K_r^\dagger K_r=P_{Hr}$,
$\sum_rK_r^\dagger K_r=\mathrm{id}$ and
\[
 W=\sum_{r\in\mathcal R}|r\rangle\otimes K_r:
 \mathbb C[G]\longrightarrow\mathbb C[\mathcal R]\otimes\mathbb C[H]
\]
is unitary. Measuring its first output is the coset instrument.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 2.10; p. 4; matching TeX english/diagram-maps.tex, line 155. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article Example 2.10, “The necessary frame correction on the c branch,” PDF p. 4, at https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=4 ; matching english/diagram-maps.tex lines 155–159. Read the local PDF page with PyMuPDF and the matching TeX, including Definition 2.1, Theorem 2.5, Definition 2.7 and Theorem 2.9 for its conventions. The PDF SHA256 is 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1 and matching TeX SHA256 is c0549cf225a3e8d86a4178569d4fe324287e805d5ced6c2cce2ed8087950b256, matching evidence/english-freeze.json. Git diff against the cited frozen revision is empty for these two files.

Checked input.defectReport through its complete local counterpart source/status-and-corrections.md at HEAD baacf5ff0b52741c653a11c00188abc73348791c, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. Also read research/diagram-bridge/ENGLISH_REVIEW.md, research/diagram-adjoint-conventions.md, research/diagram-bridge/SUPPLIERS.md and source/quantum-foundations-direction.md. No statement defect or missing correction is reported for this exact example. The defect report and English review explicitly affirm the necessary frame correction and the table entry p1(c)=a tensor a. Historical editorial clarifications to balanced embeddings and coset projectors are incorporated in the frozen source. Retain the article endpoint; no portal substitution applies. No necessary source was inaccessible: the local frozen PDF, matching TeX and current correction report were available; remote copies were not separately fetched.

Fin 3 indices 0,1,2 represent the article's points 1,2,3; Equiv.Perm multiplication composes right to left. H is the actual subgroup generated by a=(01), hence exactly {e,a}, the Young subgroup for ordered blocks {0,1},{2}. The element b=(12) is the nonidentity Mackey representative and c=(02) is the selected right-coset representative. Only this c-branch example is translated; the complete table, decomposition theorem and global instrument theorem are not restated.

p1 is the actual evaluation of MackeyDiagrams.Diagram.mixedProjection with ordinary inclusion H into G, representative b and trivial intersection subgroup, transported from the mixed ambient biset by Generator.mixedPair. B1 is the actual balanced biset quotient and ket1 k h is its basis vector. Its finite-fiber witnesses are constructed from finiteness, not imposed as hypotheses. The first conjunct asserts the example directly in that quotient basis. E1 expresses the preceding canonical identification with C[H x H]; its action is specified on every quotient-basis vector, so it cannot choose arbitrary coordinates. This basis identification is exactly the ordinary tensor product for the trivial intersection. With the article's orthonormal quotient basis it has no square-root normalization factor.

The transported p1(c) is exactly |a,a>. selected evaluates its second index at aH, the coordinate formula for id tensor <a|, so selected=|a>. Ra has matrix entries specifying right multiplication |k> mapped to |k*aH>, retaining the article's translation side. J r is the actual coset basis inclusion |h> mapped to |hr>, and K r is its genuine complex Hilbert adjoint Matrix.conjTranspose, including coefficient conjugation in the orthonormal bases. output is K_c applied to |c>. The remaining equalities assert that right-a correction of selected equals output and output=|e>; the inequality selected != output gives the stated necessity on this input. These are the contents of the worked endpoint, not translations of its source proof steps. Canonical coordinate identifications and the finite model are local to the expression and introduce no new prerequisite IDs. Existing dependencies FullSixVectorMackeyEvaluation and RefinementToTheDesiredInstrument remain unchanged.

The explicit physical-scope convention of input.request is retained: this is an ideal finite-dimensional branch calculation, without an assertion of microscopic implementation, code distance, circuit fault distance, noise resilience or decoder correctness. The material owner clarification in source/quantum-foundations-direction.md makes the adopted quantum-mechanics postulates explicit and records that its manuscript supplement is not yet in the frozen PDF; it expressly leaves original mathematical endpoints unchanged. No amendment of this example is needed, and no owner amendment request ID was supplied or invented. No Physlib theorem is needed or claimed used for this basis-vector endpoint.

Actual supplier use in the checked expression includes MackeyDiagrams.ConjEmbedding, Dot, Biset.induction, Biset.restriction, Biset.tensor, Biset.pair, Generator.mixedPair, Generator.mixedMultiplicationBasis and Diagram.mixedProjection.eval. The supplier inventory pins Alphabeta-Math/mackey-bimodule-diagrams-lean at e365e037251b6961dd46aad7dd37066d28745dcf, staged from Alphabeta-Math/fused-antisymmetrizer-centrality-lean at 80fb1c49de5f4b758a01ebb2adb0f638b4cfe81f. vendor/mackey-core/README.md records owner-authorized reuse; no general upstream repository license is declared or inferred. Mathlib is pinned to 048fffa1dbcd080d3058fab41d8c188168595c22 under Apache-2.0; its permutation, finite free-module, conjugate-transpose and matrix-vector definitions provide the concrete model.

EndpointCheck.lean elaborated the exact returned type as the proposition NecessaryCosetFrameCorrection using the already compiled specific imports Mathlib.Basic.Complex.Basic, Mathlib.GroupTheory.Perm.Finite, Mathlib.Algebra.Group.Subgroup.ZPowers.Basic, Mathlib.LinearAlgebra.Matrix.ConjTranspose, MackeyDiagrams.LinearDots and MackeyDiagrams.MackeyDirectSum. The single Lean invocation used the prescribed shared-slot wrapper, Lean v4.36.0-rc2, -j1, and a 180-second compiler timeout started after slot acquisition. Exit code 0; the axiom audit lists only propext, Classical.choice and Quot.sound. No sorry, new axiom or native_decide was used. No timeout, memory failure or slot-wait expiry occurred, and no upstream rebuild was performed. This is a statement elaboration check, not a proof of the proposition. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem NecessaryCosetFrameCorrection : let G := Equiv.Perm (Fin 3)
letI : Fintype G := Fintype.ofFinite G
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Subgroup G := Subgroup.zpowers a
let T : Subgroup G := ⊤
let inc : MackeyDiagrams.ConjEmbedding H T :=
  { toHom :=
      { toFun := fun h => ⟨h.val, Subgroup.mem_top h.val⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let tr : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup G) H :=
  { toHom := 1
    hasRepresentative := ⟨1, fun h => by
      have hh : (h : G) = 1 := h.property
      simp [hh]⟩ }
let d1 : MackeyDiagrams.Dot (inc.comp tr) (inc.comp tr) :=
  { element := ⟨b, Subgroup.mem_top b⟩
    intertwines := by
      intro h
      have hh : h = 1 := Subsingleton.elim h 1
      subst h
      simp }
let X := (MackeyDiagrams.Biset.restriction inc).tensor
  (MackeyDiagrams.Biset.induction inc)
let B1 := (MackeyDiagrams.Biset.induction tr).tensor
  (MackeyDiagrams.Biset.restriction tr)
letI : Fintype H := Fintype.ofFinite H
letI : Finite B1.carrier := by
  change Finite (Quotient _)
  infer_instance
let M := Finsupp G Complex
let M1 := Finsupp B1.carrier Complex
let fromG := Finsupp.lmapDomain Complex Complex
  (fun g : G => MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T))
let finite1 : ∀ z : X.carrier, Set.Finite
    {w : B1.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc tr tr d1 w = z} := fun _ => Set.toFinite _
let p1 : LinearMap (RingHom.id Complex) M M1 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc tr tr d1 finite1).eval.toLinearMap.comp fromG
let ketG : G → M := fun g => Finsupp.single g (1 : Complex)
let ket1 : H → H → M1 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction tr).pair
    (MackeyDiagrams.Biset.restriction tr) k h) (1 : Complex)
let eH : H := 1
let aH : H := ⟨a, Subgroup.mem_zpowers a⟩
let ketH : H → H → Complex := fun h k => if k = h then 1 else 0
let J : G → Matrix G H Complex := fun r g h =>
  if g = (h : G) * r then 1 else 0
let K : G → Matrix H G Complex := fun r => Matrix.conjTranspose (J r)
let Ra : Matrix H H Complex := fun h k => if h = k * aH then 1 else 0
p1 (ketG c) = ket1 aH aH ∧
∃ E1 : LinearEquiv (RingHom.id Complex) M1 (Finsupp (H × H) Complex),
  (∀ k h : H, E1 (ket1 k h) = Finsupp.single (k, h) (1 : Complex)) ∧
  (E1 (p1 (ketG c)) = Finsupp.single (aH, aH) (1 : Complex) ∧
   let selected : H → Complex := fun h => E1 (p1 (ketG c)) (h, aH)
   let output : H → Complex := Matrix.mulVec (K c) (fun g => ketG c g)
   selected = ketH aH ∧
   Matrix.mulVec Ra selected = output ∧
   output = ketH eH ∧
   selected ≠ output)
```

Immediate internal dependencies: FullSixVectorMackeyEvaluation, RefinementToTheDesiredInstrument.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/NecessaryCosetFrameCorrection.json), [proof](Proofs/NecessaryCosetFrameCorrection.lean), [compilation evidence](evidence/NecessaryCosetFrameCorrection-compile.json).

## UndecoratedKrausSumIsNotTheCosetUnitary: The undecorated sum of Kraus maps is not the coset unitary

Main result; compiled and axiom-checked.

### Article

Section 2.2, unnumbered result after Theorem 2.9 — exact quotation from the matching article TeX:
“Xiao's finite sums of diagrams and actual direct sums are distinct.
For example,
\[
 (\textstyle\sum_rK_r)(\textstyle\sum_rK_r)^\dagger=3\mathrm{id}.
\]
Replacing
the coherent register $|r\rangle$ by an undecorated sum is not this unitary.
The two Mackey sectors must likewise not be mislabeled as three coset outcomes.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Theorem 2.9, p. 4:
“Let $R_a|h\rangle=|ha\rangle$. Under the preceding identifications,
\[
 K_e=p_0,\qquad K_b=(\mathrm{id}\otimes\langle e|)p_1,\qquad
 K_c=R_a(\mathrm{id}\otimes\langle a|)p_1.
\]
Writing $P_{Hr}=\sum_{g\in Hr}|g\rangle\langle g|$,
we have $K_r^\dagger K_r=P_{Hr}$,
$\sum_rK_r^\dagger K_r=\mathrm{id}$ and
\[
 W=\sum_{r\in\mathcal R}|r\rangle\otimes K_r:
 \mathbb C[G]\longrightarrow\mathbb C[\mathcal R]\otimes\mathbb C[H]
\]
is unitary. Measuring its first output is the coset instrument.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Section 2.2, unnumbered result after Theorem 2.9; p. 4; matching TeX english/diagram-maps.tex, line 167. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article endpoint: Section 2.2, unnumbered paragraph after Theorem 2.9, PDF p. 4, with the conventions and Kraus definitions of Definition 2.1, PDF p. 2. Source: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=4 ; matching english/diagram-maps.tex, lines 167–174. Read pages 2 and 4 of the exact original PDF extracted from that Git revision using PyMuPDF, and the matching local TeX setup and selected paragraph. Original PDF SHA256: 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. The TeX fragment SHA256 is c0549cf225a3e8d86a4178569d4fe324287e805d5ced6c2cce2ed8087950b256; its bytes match the cited revision and evidence/english-freeze.json. The GitHub URLs were not independently fetched; their pinned local source counterparts were accessible.

Checked input.defectReport by reading the complete local source/status-and-corrections.md at repository HEAD baacf5ff0b52741c653a11c00188abc73348791c, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It reports no statement defect or correction for this exact result. Its two-sector/three-outcome distinction agrees with this endpoint. Also read the relevant diagram-bridge English review, formalization route notes, diagram adjoint convention note and source/quantum-foundations-direction.md. The review explicitly confirms that the undecorated sum is correctly distinguished from W. The later quantum-foundations appendix is an owner clarification and leaves this mathematical endpoint unchanged. No inaccessible required source or missing correction affecting this endpoint was found. Retain the article endpoint; no portal substitution applies.

Fin 3 labels 0,1,2 represent article points 1,2,3. Equiv.Perm multiplication composes right to left, and a,b,c are precisely the specified transpositions. H is the subtype of exactly {1,a}, the actual Young subgroup for ordered blocks {0,1} and {2}. R is exactly the finite representative set {1,b,c}, not the set of two Mackey double-coset sectors. Complex coordinate spaces on these finite bases carry the article's orthonormal group-basis metric. J r has output row g and input column h and sends |h> to |h*r>, preserving right multiplication and the outcome convention Hr. K r is defined as Matrix.conjTranspose (J r), the genuine complex Hilbert adjoint including conjugation. There are no arbitrary Kraus-map variables or assumed operator identities.

S is the unweighted finite sum of these three actual maps, all with common source C[G] and target C[H]. Its product S S-adjoint equals three times the identity on C[H], exactly the displayed article equation. The second conjunct expresses the stated failure of unitarity as the negation of the two defining adjoint identities, with the correct source and target identity matrices. This is not an ill-typed equality comparison with W: W has target C[R] tensor C[H], whereas S has discarded the coherent register by summing amplitudes. The theorem translates only the selected endpoint and the concrete objects defining it. The preceding refinement, completeness and W-unitarity theorem is contextual support, not an additional hypothesis or a repeated conclusion. No individual proof steps, six-vector table, new Mackey-sector theorem or additional prerequisite ID is introduced. In particular the summation index remains the three right-coset representatives and is never replaced by a two-element sector index.

The explicit owner convention in input.request is retained: this is an ideal coherent finite-dimensional operator statement, with no microscopic implementation, encoded-distance, circuit-level fault-distance, noise-resilience or decoder-correctness conclusion. The material owner clarification making quantum-mechanics postulates explicit is recorded as a clarification rather than an article defect; it does not amend this mathematical statement. No separate owner-amendment request ID was supplied or invented.

EndpointCheck.lean elaborated the exact returned expression as the Prop-valued declaration UndecoratedKrausSumIsNotTheCosetUnitary, using its internal ID. The check used specific existing compiled imports Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic and Mathlib.LinearAlgebra.Matrix.ConjTranspose. The sole Lean invocation ran through the prescribed compile-with-slot.sh and shared lock, with Lean v4.36.0-rc2, -j1 and a 180-second timeout started after slot acquisition. It exited 0 without warnings, and the declaration's axiom audit lists only propext, Classical.choice and Quot.sound. There was no memory failure, compiler timeout, or slot-wait expiry. No upstream rebuild was performed. This verifies well-formedness of the statement and its defining objects, not a proof of the article result.

Mathlib revision 048fffa1dbcd080d3058fab41d8c188168595c22 is licensed Apache-2.0. Actual statement APIs used include Equiv.Perm, Equiv.swap, Finset.sum, Matrix.conjTranspose, matrix multiplication and complex scalar multiplication. The planned external supplier MathlibMatrixAdjointProduct is exactly Matrix.conjTranspose_mul; its elaborated signature was checked available in the same successful compilation. No use of that theorem in a proof is claimed. RefinementToTheDesiredInstrument remains the existing internal prerequisite; no new prerequisite or correctness assumption was added, and this self-contained statement needs no project prerequisite declaration to elaborate. No physicslib or Xiao theorem is used in this statement check; the article's attribution to Ian Xiao's Alphabeta-Math/mackey-bimodule-diagrams-lean concerns the contextual distinction between finite diagram sums and direct sums, not an additional imported result required here. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem UndecoratedKrausSumIsNotTheCosetUnitary : letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H := {h : G // h ∈ ({1, a} : Finset G)}
let R : Finset G := {1, b, c}
let J : G → Matrix G H Complex := fun r g h =>
  if g = Subtype.val h * r then 1 else 0
let K : G → Matrix H G Complex := fun r => Matrix.conjTranspose (J r)
let S : Matrix H G Complex := Finset.sum R K
S * Matrix.conjTranspose S = (3 : Complex) • (1 : Matrix H H Complex) ∧
¬ (Matrix.conjTranspose S * S = (1 : Matrix G G Complex) ∧
    S * Matrix.conjTranspose S = (1 : Matrix H H Complex))
```

Immediate internal dependencies: RefinementToTheDesiredInstrument.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixAdjointProduct (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/UndecoratedKrausSumIsNotTheCosetUnitary.json), [proof](Proofs/UndecoratedKrausSumIsNotTheCosetUnitary.lean), [compilation evidence](evidence/UndecoratedKrausSumIsNotTheCosetUnitary-compile.json).

## EligibleTrivialSourceDotAndIneligibleSubgroupDot: Example 2.12: Eligibility of b depends on the source boundary

Main result; compiled and axiom-checked.

### Article

Example 2.12 — exact quotation from the matching article TeX:
“The dot $b$ is not eligible on unchanged $H\to G$ labels, since
$ab\ne ba$. It is eligible on $1\to G$, since $C_G(1)=G$.
For the Mackey nonidentity crossing its source is also $L_1=1$, so the
dot inserting $b$ there is legal.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 2.11, p. 4:
“For source embeddings $\alpha,\beta:H\to G$, a group dot $d$ is eligible
when $\alpha(h)d=d\beta(h)$ for every $h\in H$. For unchanged ordinary
labels this means $d\in C_G(H)=H$. A linear dot requires every supported
group element to be individually eligible.

To represent $K_r$, instead use the exterior boundary $(H,1)$ and
\[
 X=\mathsf D_1^{H,G}\otimes_{\mathbb C[G]}\mathsf I_1^{G,1}
       \simeq {}_H\mathbb C[G]_1.
\]
Let $\mathsf D_r:X\to\mathsf I_1^{H,1}$ be the composite: an up-dot
$r^{-1}$ on $\mathsf I_1^{G,1}$, the induction split through $H$, the
trace cap $E_H$ on $\mathsf D_1^{H,G}\otimes\mathsf I_1^{G,H}$, and
the unit identification on $\mathsf I_1^{H,1}$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 2.12; p. 4; matching TeX english/diagram-maps.tex, line 192. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article Example 2.12, PDF p. 4, with Definitions 2.1, 2.7 and 2.11: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=4 ; matching english/diagram-maps.tex, lines 192–197. Read the local PDF page using PyMuPDF and the matching TeX. The PDF and TeX hashes match evidence/english-freeze.json and have no diff from the cited article revision. Checked the complete local counterpart of input.defectReport, source/status-and-corrections.md, at repository HEAD 4c352659188cf56c9bc7a2b71f6d269a22e49a74, together with relevant research/diagram-bridge/REPORT.md and ENGLISH_REVIEW.md passages. No statement defect or correction is reported for this exact example; no inaccessible required source or missing correction remains. The article endpoint is retained without portal substitution or owner amendment. Fin 3 labels 0,1,2 represent article labels 1,2,3, and Equiv.Perm multiplication composes right to left. H is the subgroup generated by a=(12), hence precisely the specified two-element subgroup. whole and trivial realize G and its identity subgroup inside the same ambient group. ordinary S is the unchanged inclusion S→G. The actual Mackey source is L₁=H∩bHb⁻¹; its left and right composite embeddings into G are respectively inclusion and conjugation by b⁻¹. The conclusions retain noncommutation, ineligibility at unchanged H labels, the full centralizer of the trivial subgroup, eligibility at trivial labels, L₁=1, and legality of the nonidentity-crossing dot. Eligibility means existence of an actual MackeyDiagrams.Dot with underlying group element b, so its intertwining field enforces the elementwise owner convention. This group-level example has no amplitude, Kraus-map, or circuit hypothesis; the surrounding orthonormal-basis convention introduces no additional condition here. Only the selected example is translated. Actual supplier use: MackeyDiagrams.Dot, Dot.element, Dot.intertwines, ConjEmbedding and ConjEmbedding.ofConjugator from Alphabeta-Math/mackey-bimodule-diagrams-lean at e365e037251b6961dd46aad7dd37066d28745dcf, reused under the explicit owner authorization recorded in vendor/mackey-core/README.md; upstream declares no general repository license and no blanket MIT/Apache license is inferred. EndpointCheck.lean successfully elaborated this expression as Prop under the internal declaration name EligibleTrivialSourceDotAndIneligibleSubgroupDot and checked the available Dot.intertwines field, importing MackeyDiagrams.Dot, Mathlib.GroupTheory.Perm.Basic and Mathlib.Algebra.Group.Subgroup.ZPowers.Basic. The prescribed shared-slot Lean v4.36.0-rc2 compiler exited 0, with its 180-second compiler timeout placed after slot acquisition, using existing compiled outputs and no upstream rebuild. This verifies the statement type, not a proof of the theorem. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem EligibleTrivialSourceDotAndIneligibleSubgroupDot : let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Subgroup G := Subgroup.zpowers a
let whole : Subgroup G := ⊤
let trivial : Subgroup G := ⊥
let ordinary : (S : Subgroup G) → MackeyDiagrams.ConjEmbedding S whole :=
  fun S => MackeyDiagrams.ConjEmbedding.ofConjugator (1 : G)
    (fun _ => Subgroup.mem_top _)
let L₁ : Subgroup G := H ⊓ Subgroup.map (MulAut.conj b).toMonoidHom H
let crossingRight : MackeyDiagrams.ConjEmbedding L₁ whole :=
  MackeyDiagrams.ConjEmbedding.ofConjugator b⁻¹
    (fun _ => Subgroup.mem_top _)
a * b ≠ b * a ∧
(¬ ∃ d : MackeyDiagrams.Dot (ordinary H) (ordinary H),
  (d.element : G) = b) ∧
Subgroup.centralizer (trivial : Set G) = whole ∧
(∃ d : MackeyDiagrams.Dot (ordinary trivial) (ordinary trivial),
  (d.element : G) = b) ∧
L₁ = trivial ∧
(∃ d : MackeyDiagrams.Dot (ordinary L₁) crossingRight,
  (d.element : G) = b)
```

Immediate internal dependencies: ActualParabolicSpecialization.

Existing repository dependencies: none.

Immediate external dependencies: OwnerDotIntertwining (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/EligibleTrivialSourceDotAndIneligibleSubgroupDot.json), [proof](Proofs/EligibleTrivialSourceDotAndIneligibleSubgroupDot.lean), [compilation evidence](evidence/EligibleTrivialSourceDotAndIneligibleSubgroupDot-compile.json).

## ExactEvaluatedDiagram: Theorem 2.13: Exact evaluated diagram

Main result; compiled and axiom-checked.

### Article

Theorem 2.13 — exact quotation from the matching article TeX:
“The diagram in Figure~\ref{fig:eligible-trace-diagram} is admissible and
\[
 \operatorname{ev}(\mathsf D_r)(g)=E_H(gr^{-1})=K_r|g\rangle.
\]
This is an equality of $(H,1)$-bimodule maps.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 2.11, p. 4:
“For source embeddings $\alpha,\beta:H\to G$, a group dot $d$ is eligible
when $\alpha(h)d=d\beta(h)$ for every $h\in H$. For unchanged ordinary
labels this means $d\in C_G(H)=H$. A linear dot requires every supported
group element to be individually eligible.

To represent $K_r$, instead use the exterior boundary $(H,1)$ and
\[
 X=\mathsf D_1^{H,G}\otimes_{\mathbb C[G]}\mathsf I_1^{G,1}
       \simeq {}_H\mathbb C[G]_1.
\]
Let $\mathsf D_r:X\to\mathsf I_1^{H,1}$ be the composite: an up-dot
$r^{-1}$ on $\mathsf I_1^{G,1}$, the induction split through $H$, the
trace cap $E_H$ on $\mathsf D_1^{H,G}\otimes\mathsf I_1^{G,H}$, and
the unit identification on $\mathsf I_1^{H,1}$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Theorem 2.13; p. 4; matching TeX english/diagram-maps.tex, line 230. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: fig:eligible-trace-diagram = Figure 1 (p. 5).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article Theorem 2.13, PDF p. 4, with Definitions 2.1 and 2.11 and Figure 1 (p. 5): https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=4 ; matching english/diagram-maps.tex, lines 230–236, at the same revision. Read the local PDF page and matching TeX, including the definition and figure of the composite. Their hashes match evidence/english-freeze.json, and neither file differs from the cited article revision. Checked the entire local counterpart of input.defectReport, source/status-and-corrections.md, in the checkout whose HEAD was 5838db5ec57250a8a710c5373972b48db0d59924, and the relevant research/diagram-bridge/REPORT.md, ENGLISH_REVIEW.md and research/diagram-adjoint-conventions.md passages. No statement defect or missing correction is reported for this exact theorem. The same-side adjoint convention note explicitly leaves this diagram endpoint unchanged. No inaccessible required source, portal replacement or material owner amendment applies.

Article point labels 1,2,3 are represented by Fin 3 labels 0,1,2; Equiv.Perm multiplication composes right to left. H is the subgroup generated by the specified transposition a, hence exactly {1,a}; whole and trivial represent G and its identity subgroup within the ambient S3. i and j are ordinary subgroup inclusions, and e is their composite. R is exactly {1,b,c}. EuclideanSpace uses the standard orthonormal group basis. J is independently defined by its basis matrix |h> ↦ |hr>, and K is its genuine complex Hilbert adjoint, with no amplitude normalization assumption.

Admissibility is asserted by existence of an actual MackeyDiagrams.Dot e e with element r inverse, followed by the specified typed Diagram: horizontal trivial-source up-dot, induction split through H, reassociation, trace cap, and left unit. This records the definition of the selected diagram, not steps of its proof. The bottom word is precisely restriction(H,G) tensor induction(G,1), and the top word is induction(H,1), so both exterior boundaries are retained as (H,1). input is the inverse of the standard multiplication identification, sending |g> to [1,g]. E is the linear extension of the supplier subgroup trace. The conclusions state equality of the evaluated linear maps with E after the actual up-dot translation, equality with K under the explicit orthonormal coordinate identifications, the displayed basis formula E_H(gr inverse), and equivariance for both exterior group actions. Linearity extends this equivariance to the complex group algebras. MonoidAlgebra.coeffLinearEquiv and ofCoeff explicitly bridge the current Mathlib group-algebra wrapper and the supplier free modules. No old right H action is retained, and no circuit, noise-resilience or decoder claim is added.

Actual owner-source definitions used include MackeyDiagrams.ConjEmbedding, Dot, Dot.evalUp, Word, Diagram and Diagram.eval, the upDot/splitUp/traceCap/unit constructors, freeLift, and Generator.traceBasis, from Alphabeta-Math/mackey-bimodule-diagrams-lean at e365e037251b6961dd46aad7dd37066d28745dcf. The registered Dot.evalUp_apply, Generator.traceBasis_image and Generator.traceBasis_outside signatures were also checked through the existing compiled imports. Reuse is expressly owner-authorized as recorded in input.request and vendor/mackey-core/README.md; upstream declares no general repository license, and no blanket MIT/Apache license is inferred. EndpointCheck.lean successfully elaborated this exact type under the internal endpoint name ExactEvaluatedDiagram with MackeyDiagrams.Diagram, Mathlib.Analysis.InnerProductSpace.Adjoint, Mathlib.GroupTheory.Perm.Finite and Mathlib.Algebra.Group.Subgroup.ZPowers.Basic. The prescribed shared-slot Lean v4.36.0-rc2 invocation exited 0 with the 180-second compiler timeout inside the acquired slot. Existing compiled outputs were used without rebuilding upstream. This is verification of the statement expression, not a proof of the theorem. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem ExactEvaluatedDiagram : let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Subgroup G := Subgroup.zpowers a
let whole : Subgroup G := ⊤
let trivial : Subgroup G := ⊥
letI : Fintype H := Fintype.ofFinite H
letI : Fintype whole := Fintype.ofFinite whole
let i : MackeyDiagrams.ConjEmbedding H whole :=
  { toHom := Subgroup.inclusion (show H ≤ whole from le_top)
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let j : MackeyDiagrams.ConjEmbedding trivial H :=
  { toHom := Subgroup.inclusion (show trivial ≤ H from bot_le)
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let e := MackeyDiagrams.ConjEmbedding.comp i j
let P := MackeyDiagrams.Word.down i
let Q := MackeyDiagrams.Word.up i
let S := MackeyDiagrams.Word.up j
let X := MackeyDiagrams.Word.tensor P (MackeyDiagrams.Word.up e)
let R : Finset G := {1, b, c}
let toHilbertG : (whole →₀ Complex) →ₗ[Complex] EuclideanSpace Complex whole :=
  MackeyDiagrams.freeLift Complex (fun g => EuclideanSpace.single g (1 : Complex))
let toHilbertH : (H →₀ Complex) →ₗ[Complex] EuclideanSpace Complex H :=
  MackeyDiagrams.freeLift Complex (fun h => EuclideanSpace.single h (1 : Complex))
let input : (whole →₀ Complex) →ₗ[Complex] X.basis.carrier →₀ Complex :=
  MackeyDiagrams.freeLift Complex (fun g =>
    Finsupp.single (MackeyDiagrams.Biset.pair P.basis (MackeyDiagrams.Word.up e).basis 1 g)
      (1 : Complex))
let E : (whole →₀ Complex) →ₗ[Complex] H →₀ Complex :=
  MackeyDiagrams.freeLift Complex (MackeyDiagrams.Generator.traceBasis Complex i)
let J : G → (EuclideanSpace Complex H →ₗ[Complex] EuclideanSpace Complex whole) :=
  fun r => Matrix.toEuclideanLin
    (fun (g : whole) (h : H) => if (g : G) = (h : G) * r then (1 : Complex) else 0)
let K : G → (EuclideanSpace Complex whole →ₗ[Complex] EuclideanSpace Complex H) :=
  fun r => LinearMap.adjoint (𝕜 := Complex)
    (E := EuclideanSpace Complex H) (F := EuclideanSpace Complex whole) (J r)
∀ r : G, r ∈ R →
  ∃ d : MackeyDiagrams.Dot e e, (d.element : G) = r⁻¹ ∧
    let D : MackeyDiagrams.Diagram Complex X S :=
      MackeyDiagrams.Diagram.vertical
        (MackeyDiagrams.Diagram.horizontal (MackeyDiagrams.Diagram.id P)
          (MackeyDiagrams.Diagram.upDot d))
        (MackeyDiagrams.Diagram.vertical
          (MackeyDiagrams.Diagram.horizontal (MackeyDiagrams.Diagram.id P)
            (MackeyDiagrams.Diagram.splitUp i j))
          (MackeyDiagrams.Diagram.vertical
            (MackeyDiagrams.Diagram.unassociate P Q S)
            (MackeyDiagrams.Diagram.vertical
              (MackeyDiagrams.Diagram.horizontal (MackeyDiagrams.Diagram.traceCap i)
                (MackeyDiagrams.Diagram.id S))
              (MackeyDiagrams.Diagram.leftUnit S))))
    let evaluated : (whole →₀ Complex) →ₗ[Complex] H →₀ Complex :=
      (MackeyDiagrams.Diagram.eval D).toLinearMap.comp input
    let translate : (whole →₀ Complex) →ₗ[Complex] whole →₀ Complex :=
      (MonoidAlgebra.coeffLinearEquiv Complex).toLinearMap.comp
        ((MackeyDiagrams.Dot.evalUp Complex d).comp
          (MonoidAlgebra.coeffLinearEquiv Complex).symm.toLinearMap)
    evaluated = E.comp translate ∧
    toHilbertH.comp evaluated = (K r).comp toHilbertG ∧
    (∀ g : whole,
      evaluated (Finsupp.single g (1 : Complex)) =
        MackeyDiagrams.Generator.traceBasis Complex i
          (g * ⟨r⁻¹, Subgroup.mem_top _⟩)) ∧
    (∀ (h : H) (t : trivial) (v : whole →₀ Complex),
      evaluated
        ((MonoidAlgebra.single (i.toHom h) (1 : Complex) *
          MonoidAlgebra.ofCoeff v *
          MonoidAlgebra.single (e.toHom t)⁻¹ (1 : Complex)).coeff) =
        (MonoidAlgebra.single h (1 : Complex) *
          MonoidAlgebra.ofCoeff (evaluated v) *
          MonoidAlgebra.single (j.toHom t)⁻¹ (1 : Complex)).coeff)
```

Immediate internal dependencies: EligibleTrivialSourceDotAndIneligibleSubgroupDot, RightCosetPartitionAndPhasePreservingBranch.

Existing repository dependencies: none.

Immediate external dependencies: OwnerDotUpEvaluation, OwnerTraceOnImage, OwnerTraceOutsideImage, MathlibEuclideanMatrixAdjoint, OwnerDiagramTraceTailImage, OwnerDiagramTraceTailOutside, OwnerDiagramHorizontalBasis, OwnerDiagramUpDotBasis, OwnerTraceBasisEquivariance (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ExactEvaluatedDiagram.json), [proof](Proofs/ExactEvaluatedDiagram.lean), [compilation evidence](evidence/ExactEvaluatedDiagram-compile.json).

## EvaluatedTraceCompositeOnTheCosetC: Example 2.14: Evaluation of the c trace composite on three basis elements

Main result; compiled and axiom-checked.

### Article

Example 2.14 — exact quotation from the matching article TeX:
“For $r=c$, $\operatorname{ev}(\mathsf D_c)(c)=e$ and
$\operatorname{ev}(\mathsf D_c)(ba)=a$, since $ba=ac$;
$\operatorname{ev}(\mathsf D_c)(b)=0$ since $bc\notin H$.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 2.11, p. 4:
“For source embeddings $\alpha,\beta:H\to G$, a group dot $d$ is eligible
when $\alpha(h)d=d\beta(h)$ for every $h\in H$. For unchanged ordinary
labels this means $d\in C_G(H)=H$. A linear dot requires every supported
group element to be individually eligible.

To represent $K_r$, instead use the exterior boundary $(H,1)$ and
\[
 X=\mathsf D_1^{H,G}\otimes_{\mathbb C[G]}\mathsf I_1^{G,1}
       \simeq {}_H\mathbb C[G]_1.
\]
Let $\mathsf D_r:X\to\mathsf I_1^{H,1}$ be the composite: an up-dot
$r^{-1}$ on $\mathsf I_1^{G,1}$, the induction split through $H$, the
trace cap $E_H$ on $\mathsf D_1^{H,G}\otimes\mathsf I_1^{G,H}$, and
the unit identification on $\mathsf I_1^{H,1}$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 2.14; p. 4; matching TeX english/diagram-maps.tex, line 237. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=4)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article Example 2.14, PDF p. 4, with Definitions 2.1 and 2.11 and the diagram of Figure 1: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=4 ; matching english/diagram-maps.tex, lines 237-241. Read PDF page 4 using PyMuPDF and the matching TeX, including the defining composite and conventions. Local PDF and TeX hashes match evidence/english-freeze.json; git diff confirms both are unchanged from the cited revision. Checked the complete local counterpart of input.defectReport, source/status-and-corrections.md, at checkout HEAD 5838db5ec57250a8a710c5373972b48db0d59924, together with the relevant research/diagram-bridge/ENGLISH_REVIEW.md and research/diagram-adjoint-conventions.md. No statement defect or missing correction is reported for this exact result. The adjoint convention note explicitly leaves the evaluated trace-composite endpoint unchanged. No required source was inaccessible. The original article endpoint is retained; no portal substitution or material owner amendment applies.

G is the actual permutation group on three points. Fin 3 labels 0,1,2 represent article labels 1,2,3, and multiplication composes permutations right to left. The subgroup generated by a is exactly the article H={e,a}; whole and trivial represent the full and identity subgroups in this ambient group. Finitely supported complex functions implement the complex group-basis spaces with their standard orthonormal delta bases. Finsupp.single h 1 denotes |h>, so the first output is the identity basis vector, whereas the third output is the zero vector.

i and j are the ordinary subgroup inclusions, e is their composite, and d is the actual eligible up-dot with element c inverse and trivial source. D is precisely the typed up-dot, induction split through H, reassociation, trace cap, and left unit composite from Definition 2.11. Its exterior boundary is (H,1). input sends |g> to [1,g] under the canonical multiplication identification. evaluated is the actual supplier diagram evaluation in these coordinates; it is not independently redefined as a desired Kraus matrix or trace formula. The conjunction states only the selected example's three evaluations, on c, ba and b. The explanatory 'since' calculations are proof reasons, not additional translated endpoints. The construction of D records its definition, not proof steps of Example 2.14. No additional prerequisite IDs or physical fault-tolerance assertions are introduced.

Actual reused owner declarations include MackeyDiagrams.ConjEmbedding, ConjEmbedding.comp, Dot, Word, Diagram, Diagram.eval, its upDot/splitUp/traceCap/unassociate/leftUnit constructors, freeLift and Biset.pair. Their source is Alphabeta-Math/mackey-bimodule-diagrams-lean at e365e037251b6961dd46aad7dd37066d28745dcf. Reuse is owner-authorized by input.request and recorded in vendor/mackey-core/README.md; upstream declares no general repository license, and no blanket license is inferred. Mathlib at 048fffa1dbcd080d3058fab41d8c188168595c22 supplies permutations, subgroups, complex coefficients and finitely supported linear maps under Apache-2.0.

EndpointCheck.lean successfully elaborated this exact expression as EvaluatedTraceCompositeOnTheCosetC : Prop, importing MackeyDiagrams.Diagram, Mathlib.GroupTheory.Perm.Finite, Mathlib.Algebra.Group.Subgroup.ZPowers.Basic and Mathlib.Basic.Complex.Basic. Every Lean check used the prescribed shared compilation-slot wrapper with Lean v4.36.0-rc2 and -j1; the 180-second compiler timeout began after slot acquisition. The final check exited 0 without warnings. Existing compiled outputs were used without rebuilding upstream. This verifies the statement expression, not a proof of the theorem. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem EvaluatedTraceCompositeOnTheCosetC : let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Subgroup G := Subgroup.zpowers a
let whole : Subgroup G := ⊤
let trivial : Subgroup G := ⊥
let i : MackeyDiagrams.ConjEmbedding H whole :=
  { toHom := Subgroup.inclusion (show H ≤ whole from le_top)
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let j : MackeyDiagrams.ConjEmbedding trivial H :=
  { toHom := Subgroup.inclusion (show trivial ≤ H from bot_le)
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let e := MackeyDiagrams.ConjEmbedding.comp i j
let P := MackeyDiagrams.Word.down i
let Q := MackeyDiagrams.Word.up i
let S := MackeyDiagrams.Word.up j
let X := MackeyDiagrams.Word.tensor P (MackeyDiagrams.Word.up e)
let d : MackeyDiagrams.Dot e e :=
  { element := ⟨c⁻¹, Subgroup.mem_top _⟩
    intertwines := fun t => by
      have ht : t = 1 := Subsingleton.elim _ _
      simp only [ht, map_one, one_mul, mul_one] }
let D : MackeyDiagrams.Diagram Complex X S :=
  MackeyDiagrams.Diagram.vertical
    (MackeyDiagrams.Diagram.horizontal (MackeyDiagrams.Diagram.id P)
      (MackeyDiagrams.Diagram.upDot d))
    (MackeyDiagrams.Diagram.vertical
      (MackeyDiagrams.Diagram.horizontal (MackeyDiagrams.Diagram.id P)
        (MackeyDiagrams.Diagram.splitUp i j))
      (MackeyDiagrams.Diagram.vertical
        (MackeyDiagrams.Diagram.unassociate P Q S)
        (MackeyDiagrams.Diagram.vertical
          (MackeyDiagrams.Diagram.horizontal (MackeyDiagrams.Diagram.traceCap i)
            (MackeyDiagrams.Diagram.id S))
          (MackeyDiagrams.Diagram.leftUnit S))))
let input : (whole →₀ Complex) →ₗ[Complex] X.basis.carrier →₀ Complex :=
  MackeyDiagrams.freeLift Complex (fun g =>
    Finsupp.single (MackeyDiagrams.Biset.pair P.basis (MackeyDiagrams.Word.up e).basis 1 g)
      (1 : Complex))
let evaluated : (whole →₀ Complex) →ₗ[Complex] H →₀ Complex :=
  (MackeyDiagrams.Diagram.eval D).toLinearMap.comp input
evaluated (Finsupp.single ⟨c, Subgroup.mem_top _⟩ (1 : Complex)) =
    Finsupp.single (1 : H) (1 : Complex) ∧
evaluated (Finsupp.single ⟨b * a, Subgroup.mem_top _⟩ (1 : Complex)) =
    Finsupp.single (⟨a, Subgroup.mem_zpowers a⟩ : H) (1 : Complex) ∧
evaluated (Finsupp.single ⟨b, Subgroup.mem_top _⟩ (1 : Complex)) = 0
```

Immediate internal dependencies: ExactEvaluatedDiagram.

Existing repository dependencies: none.

Immediate external dependencies: OwnerTraceOnImage, OwnerTraceOutsideImage, OwnerDotExtensionality, MathlibPermutationFixedPointPowers (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/EvaluatedTraceCompositeOnTheCosetC.json), [proof](Proofs/EvaluatedTraceCompositeOnTheCosetC.lean), [compilation evidence](evidence/EvaluatedTraceCompositeOnTheCosetC-compile.json).

## DiagramDualAndHilbertAdjointDifferForComplexDots: Complex diagram duality and Hilbert adjoints

Main result; compiled and axiom-checked.

### Article

Section 2.2, unnumbered duality qualification — exact quotation from the matching article TeX:
“For complex linear dots, Xiao's downward dual replaces $d$ by $d^{-1}$
\emph{without} conjugating coefficients. A Hilbert adjoint also conjugates
coefficients. The group-element dots here have real coefficient one, so
inverse translation is their adjoint; the two notions must not be conflated
for a general linear combination.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 2.11, p. 4:
“For source embeddings $\alpha,\beta:H\to G$, a group dot $d$ is eligible
when $\alpha(h)d=d\beta(h)$ for every $h\in H$. For unchanged ordinary
labels this means $d\in C_G(H)=H$. A linear dot requires every supported
group element to be individually eligible.

To represent $K_r$, instead use the exterior boundary $(H,1)$ and
\[
 X=\mathsf D_1^{H,G}\otimes_{\mathbb C[G]}\mathsf I_1^{G,1}
       \simeq {}_H\mathbb C[G]_1.
\]
Let $\mathsf D_r:X\to\mathsf I_1^{H,1}$ be the composite: an up-dot
$r^{-1}$ on $\mathsf I_1^{G,1}$, the induction split through $H$, the
trace cap $E_H$ on $\mathsf D_1^{H,G}\otimes\mathsf I_1^{G,H}$, and
the unit identification on $\mathsf I_1^{H,1}$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Section 2.2, unnumbered duality qualification; p. 5; matching TeX english/diagram-maps.tex, line 252. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article endpoint: Section 2.2, unnumbered duality qualification, PDF p. 5, matching english/diagram-maps.tex lines 252–257, at revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1 (https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=5). Read the local PDF page and matching TeX; both file hashes match evidence/english-freeze.json. Checked input.defectReport via the local source/status-and-corrections.md: its complex-duality entry confirms the qualification and reports no defect requiring replacement. Also checked the relevant diagram-bridge REPORT.md and ENGLISH_REVIEW.md passages. No inaccessible source or missing correction remains for this endpoint; no portal substitution or owner amendment is used. G is the actual S3, with the standard right-to-left Equiv.Perm multiplication. Universal subgroup/embedding parameters include the article's H={e,(12)} and the trivial source without imposing eligibility on an entire sum: Finsupp (MackeyDiagrams.Dot α β) Complex requires every supported element to be individually eligible. Matrices have output row y and input column x in the orthonormal group basis. L_d and R_d are explicitly distinguished left and right translations. The checked owner downward evaluation is left translation by d inverse with the original coefficients; its upward evaluation is right translation by d. The left forward operator is the corresponding sum of L_d, not a silent identification with the upward diagram. For both translation conventions, the Hilbert adjoint is the conjugate transpose and conjugates coefficients. The coefficient-one identities and an explicit coefficient-i discrepancy state precisely the article's equality and nonidentification claims. No right-coset or physical-Kraus endpoint is added. EndpointCheck.lean successfully elaborates this type under the internal endpoint ID using the prescribed shared compilation slot and existing compiled imports, without an upstream rebuild; this is a statement check, not a proof of the theorem. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem DiagramDualAndHilbertAdjointDifferForComplexDots : let G := Equiv.Perm (Fin 3)
∀ (K S : Subgroup G) (α β : MackeyDiagrams.ConjEmbedding S K),
  let L : K → Matrix K K Complex :=
    fun d y x => Finsupp.single (d * x) (1 : Complex) y
  let R : K → Matrix K K Complex :=
    fun d y x => Finsupp.single (x * d) (1 : Complex) y
  let forward : Finsupp (MackeyDiagrams.Dot α β) Complex → Matrix K K Complex :=
    fun z => Finset.sum z.support (fun d => z d • L d.element)
  let down : Finsupp (MackeyDiagrams.Dot α β) Complex → Matrix K K Complex :=
    fun z y x =>
      ((MackeyDiagrams.Diagram.linearDownDot z).eval.toLinearMap
        (Finsupp.single x (1 : Complex))) y
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    down z = Finset.sum z.support (fun d => z d • L d.element⁻¹)) ∧
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    Matrix.conjTranspose (forward z) =
      Finset.sum z.support (fun d => Star.star (z d) • L d.element⁻¹)) ∧
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    (fun y x =>
      ((MackeyDiagrams.Diagram.linearUpDot z).eval.toLinearMap
        (Finsupp.single x (1 : Complex))) y) =
      Finset.sum z.support (fun d => z d • R d.element)) ∧
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    Matrix.conjTranspose (Finset.sum z.support (fun d => z d • R d.element)) =
      Finset.sum z.support (fun d => Star.star (z d) • R d.element⁻¹)) ∧
  (∀ d : MackeyDiagrams.Dot α β,
    down (Finsupp.single d (1 : Complex)) =
      Matrix.conjTranspose (forward (Finsupp.single d (1 : Complex)))) ∧
  (∀ d : MackeyDiagrams.Dot α β,
    down (Finsupp.single d Complex.I) ≠
      Matrix.conjTranspose (forward (Finsupp.single d Complex.I))) ∧
  (∀ d : K,
    Matrix.conjTranspose (L d) = L d⁻¹ ∧
    Matrix.conjTranspose (R d) = R d⁻¹)
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: OwnerLinearDownEvaluation, MathlibMatrixAdjointProduct, OwnerLinearUpEvaluation (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/DiagramDualAndHilbertAdjointDifferForComplexDots.json), [proof](Proofs/DiagramDualAndHilbertAdjointDifferForComplexDots.lean), [compilation evidence](evidence/DiagramDualAndHilbertAdjointDifferForComplexDots-compile.json).

## ExplicitFlatBasisConfiguration: Example 3.2: A flat basis configuration of row holonomy b

Main result; compiled and axiom-checked.

### Article

Example 3.2 — exact quotation from the matching article TeX:
“If $g=b$ and all six internal potentials are $e$, each horizontal
row is $(b,e,e)$ and every vertical edge is $e$. Every plaquette is
flat and every horizontal row has ordered holonomy $b$. This is one
basis configuration, not an encoded protected state: an encoded state
will uniformly sum its permitted gauge orbit.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 3.2; p. 6; matching TeX english/physical-construction.tex, line 54. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=6)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article Example 3.2, p. 6, with Definition 3.1 and the six oriented face words immediately following the example: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=6 . Read that PDF page and the matching english/physical-construction.tex, lines 18–80, locally; these files have no diff from the cited revision. Checked the local counterpart of input.defectReport, source/status-and-corrections.md, at repository HEAD 0e90797214ee17b7ce8c1efbeed87474aef3e146, and the relevant construction review and graph/formalization reports. No statement defect or correction is reported for this exact example. No unresolved source-access limitation or missing correction was encountered. The article endpoint is retained; no portal replacement or owner amendment applies. Fin 3 relabels permutation points 1,2,3 as 0,1,2, so b is Equiv.swap 1 2; Equiv.Perm multiplication composes right to left. E has exactly the nine oriented horizontal and four oriented vertical edge labels. For internal columns, Fin 2 indices 0,1 denote article columns 1,2. Q retains all six G-valued potentials; q₀ fixes all six to identity. The local z is the displayed potential formula with left boundary g and right boundary identity. Fin.castSucc and Fin.succ give adjacent row indices without cyclic wraparound. The conclusions cover all thirteen labels, all six actual oriented flux words, and all three ordered row holonomies. The object z b q₀ is a single configuration indexing the orthonormal product group basis. The article’s distinction from an encoded state is preserved by this representation: it does not form a uniform gauge-orbit superposition or assert protected-code membership, encoded distance, or fault tolerance. This follows the physical-scope conventions in input.request without amending the article. The returned type elaborated successfully as Prop in TranslationCheck.lean, using Mathlib.GroupTheory.Perm.Basic and Mathlib.Data.Fin.Basic through the required shared compilation slot. This was a type check only, not a proof of the theorem; no upstream rebuild was performed. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem ExplicitFlatBasisConfiguration : let G := Equiv.Perm (Fin 3)
let b : G := Equiv.swap 1 2
let Q := Fin 2 × Fin 3 → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let z : G → Q → E → G := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let q₀ : Q := fun _ => 1
let h : Fin 3 → Fin 3 → G := fun x y => z b q₀ (Sum.inl (x, y))
let v : Fin 2 → Fin 2 → G := fun x y => z b q₀ (Sum.inr (x, y))
(∀ y : Fin 3, h 0 y = b ∧ h 1 y = 1 ∧ h 2 y = 1) ∧
(∀ x y : Fin 2, v x y = 1) ∧
(∀ y : Fin 2,
  h 0 (Fin.castSucc y) * v 0 y * (h 0 (Fin.succ y))⁻¹ = 1 ∧
  h 1 (Fin.castSucc y) * v 1 y * (h 1 (Fin.succ y))⁻¹ * (v 0 y)⁻¹ = 1 ∧
  h 2 (Fin.castSucc y) * (h 2 (Fin.succ y))⁻¹ * (v 1 y)⁻¹ = 1) ∧
(∀ y : Fin 3, h 0 y * h 1 y * h 2 y = b)
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ExplicitFlatBasisConfiguration.json), [proof](Proofs/ExplicitFlatBasisConfiguration.lean), [compilation evidence](evidence/ExplicitFlatBasisConfiguration-compile.json).

## EndpointOrbitSizesAndAmplitudes: Example 3.4: Endpoint orbit sizes, amplitudes, and mixed-code interpretation

Main result; compiled and axiom-checked.

### Article

Example 3.4 — exact quotation from the matching article TeX:
“The input $V_G|e\rangle$ has $6^6=46656$ distinct basis
configurations, each with amplitude $1/216$. The output $V_M|e\rangle$
has $2^2 6^4=5184$ distinct configurations, each with amplitude $1/72$.
Its top three horizontal edges lie in $H$; its four lower gauge
potentials still range over $S_3$. This is a planar mixed code carrying
one protected qubit, not a homogeneous $D(H)$ patch and not a qubit
placed on one physical edge.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 3.4; p. 7; matching TeX english/physical-construction.tex, line 127. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=7)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article Example 3.4, PDF p. 7, with Definition 2.1 and Definitions 3.1 and 3.3: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=7 ; matching english/physical-construction.tex, lines 127–134. Read the local PDF page and matching TeX. Their SHA256 hashes match evidence/english-freeze.json, and both have no diff from that article revision. Checked input.defectReport through its complete local counterpart source/status-and-corrections.md at repository HEAD 4c352659188cf56c9bc7a2b71f6d269a22e49a74: no statement defect or missing correction is reported for this exact example. The construction review confirms the orbit counts, normalizations and mixed potential domains. No required source was inaccessible. The article endpoint is retained; no portal substitution or owner amendment applies.

G is the actual S3; Equiv.Perm multiplication composes right to left, and article points 1,2,3 become Fin 3 points 0,1,2. Thus a is (12) and H is exactly {e,a}. Configuration retains all nine horizontal and four vertical edge labels. The vertical first index and potential first index 0,1 represent article columns 1,2; row indices are unchanged. z implements u_source times inverse u_target with left boundary g and right boundary identity. Finsupp Configuration Complex represents the full complex group-basis space with its orthonormal basis; sparse sums do not replace it with an orbit-only physical space. VG and VM are exactly the normalized encodings of Definition 3.3. Their support cardinalities count distinct physical configurations, and their support coefficients are the asserted complex amplitudes. mixedTuples restricts precisely the two top potentials. The independent lower/top assignment clause preserves all four unrestricted S3 potentials and both independently chosen H top potentials. Top physical membership is asserted for all three top edges. A supported configuration with a lower horizontal label outside H makes the nonhomogeneous interpretation explicit.

The output logical index is H itself, with cardinality two and orthonormal encoded columns, expressing one encoded qubit including arbitrary complex superpositions. The final clause states that every arbitrary single-edge operator compresses to a scalar on this qubit; its kernel is A on the selected physical edge and identity on every other edge. This expresses the protection and exclusion of a qubit localized on one physical edge in the example. It does not introduce an exact-distance assertion, a recovery circuit, a decoder assumption or a noisy fault-tolerance claim. No local-check characterization, individual proof steps or additional prerequisite IDs are translated. The displayed sparse inner products use conjugation on the bra coefficients.

EndpointCheck.lean successfully elaborated this exact expression as EndpointOrbitSizesAndAmplitudes : Prop using Mathlib.GroupTheory.Perm.Fin, Mathlib.LinearAlgebra.Finsupp.Defs and Mathlib.Basic.Complex.Basic through the prescribed shared compilation slot, with a 180-second timeout started inside the acquired slot and compiler exit 0. Existing build outputs were used without rebuilding upstream. This validates the statement expression, not a proof of the theorem. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem EndpointOrbitSizesAndAmplitudes : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Set G := {1, a}
let Logical := {h : G // h ∈ H}
let Q := Fin 2 → Fin 3 → G
let Configuration := (Fin 3 → Fin 3 → G) × (Fin 2 → Fin 2 → G)
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let label : Configuration → Edge → G := fun w f =>
  match f with
  | Sum.inl p => w.1 p.1 p.2
  | Sum.inr p => w.2 p.1 p.2
let z : G → Q → Configuration := fun g q =>
  ((fun x y =>
      if x = 0 then g * (q 0 y)⁻¹
      else if x = 1 then q 0 y * (q 1 y)⁻¹
      else q 1 y),
   (fun x y => q x (Fin.castSucc y) * (q x (Fin.succ y))⁻¹))
let inputTuples : Finset Q := Finset.univ
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q x 2 ∈ H) inputTuples
let VG : G → Finsupp Configuration Complex := fun g =>
  (1 / 216 : Complex) •
    Finset.sum inputTuples (fun q => Finsupp.single (z g q) (1 : Complex))
let VM : Logical → Finsupp Configuration Complex := fun h =>
  (1 / 72 : Complex) •
    Finset.sum mixedTuples (fun q => Finsupp.single (z h.val q) (1 : Complex))
let eH : Logical := ⟨1, Or.inl rfl⟩
Finset.card (VG 1).support = 6 ^ 6 ∧
(6 : Nat) ^ 6 = 46656 ∧
(∀ w ∈ (VG 1).support, VG 1 w = (1 / 216 : Complex)) ∧
Finset.card (VM eH).support = 2 ^ 2 * 6 ^ 4 ∧
(2 : Nat) ^ 2 * 6 ^ 4 = 5184 ∧
(∀ w ∈ (VM eH).support, VM eH w = (1 / 72 : Complex)) ∧
(∀ (w : Configuration), w ∈ (VM eH).support →
  ∀ x : Fin 3, w.1 x 2 ∈ H) ∧
(∀ (lower : Fin 2 → Fin 2 → G) (top : Fin 2 → Logical),
  ∃ q ∈ mixedTuples,
    (∀ x y : Fin 2, q x (Fin.castSucc y) = lower x y) ∧
    (∀ x : Fin 2, q x 2 = (top x).val)) ∧
(∃ w ∈ (VM eH).support, w.1 0 0 ∉ H) ∧
Fintype.card Logical = 2 ∧
(∀ i j : Logical,
  Finset.sum (VM i).support
    (fun w => Star.star (VM i w) * VM j w) =
      if i = j then (1 : Complex) else 0) ∧
(∀ (f : Edge) (A : G → G → Complex), ∃ c : Complex,
  ∀ i j : Logical,
    Finset.sum (VM i).support (fun w =>
      Finset.sum (VM j).support (fun w' =>
        Star.star (VM i w) *
          (if ∀ f' : Edge, f' ≠ f → label w f' = label w' f'
           then A (label w f) (label w' f) else 0) * VM j w')) =
      if i = j then c else 0)
```

Immediate internal dependencies: UniqueFlatPotentialReconstruction, TwoEdgeErasureGraphProperties.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/EndpointOrbitSizesAndAmplitudes.json), [proof](Proofs/EndpointOrbitSizesAndAmplitudes.lean), [compilation evidence](evidence/EndpointOrbitSizesAndAmplitudes-compile.json).

## LocalChecksSpecifyExactlyTheEndpointCodes: Theorem 3.5: The local checks specify exactly the endpoint codes

Main result; compiled and axiom-checked.

### Article

Theorem 3.5 — exact quotation from the matching article TeX:
“\label{thm:range13}
The operators in each of the two check lists are commuting orthogonal
projectors. Their common ranges are respectively
$\operatorname{im}V_G$ and $\operatorname{im}V_M$.
Both encodings are isometries.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Theorem 3.5; p. 7; matching TeX english/physical-construction.tex, line 137. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=7)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article endpoint: Theorem 3.5, “The local checks specify exactly the endpoint codes,” PDF p. 7, with Definition 2.1, Definition 3.1, the six oriented face words and Definition 3.3. Source: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=7 ; matching english/physical-construction.tex, lines 18–83, 108–125 and 137–143. Read the complete selected quotation in context.json, the matching local TeX setup and endpoint, and the local PDF page 7 using PyMuPDF. The local PDF SHA256 is 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1 and the TeX fragment SHA256 is 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280; both match evidence/english-freeze.json and git diff --exit-code confirms no changes from the cited revision. The GitHub URLs were not independently fetched; the exact matching local sources were accessible.

Checked input.defectReport through its complete local counterpart source/status-and-corrections.md at repository HEAD baacf5ff0b52741c653a11c00188abc73348791c, file SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It reports no statement defect or correction for this exact theorem. Read research/construction/ENGLISH_REVIEW.md, research/formalization-route-notes.md and source/quantum-foundations-direction.md. The construction review expressly confirms the endpoint theorem and all fifteen output projectors. The physical-foundation clarification is recorded as an owner clarification, not an article defect; it says existing mathematical endpoints remain unchanged. Its additional foundation text is not yet in the frozen PDF and is separate from this theorem. No missing correction affecting this endpoint was identified. The article statement is retained without portal substitution. No mathematical owner amendment applies and no amendment request ID was supplied or invented. The scope conventions in input.request are preserved: this theorem concerns ideal code projectors, their ranges and encoding isometries; it asserts no microscopic protocol correctness, encoded-distance bound, circuit-level fault distance, noise resilience or decoder correctness.

G is the actual S3, represented by Equiv.Perm (Fin 3), whose multiplication composes permutations right to left. Article point labels 1,2,3 correspond to 0,1,2, so a is exactly (12) and H is exactly {e,a}. The other named coset representatives do not occur in this endpoint's checks or encodings. E indexes all nine horizontal and four vertical oriented edges, and C is the complete configuration set E → G. V indexes the six internal vertices. Internal column indices 0,1 represent article columns 1,2; horizontal columns and row indices retain their original values. Fin.castSucc and Fin.succ select adjacent rows for precisely y=0,1. z retains left-boundary potential g, right-boundary identity, and all six internal potentials with the article's noncommutative multiplication order.

Matrices are symbolic functions of two basis configurations, not executable dense arrays or restricted orbit spaces. Complex coordinate functions on the finite set C are exactly the full thirteen-edge Hilbert space in its orthonormal group basis. Matrix.mulVec is the actual complex-linear action. src and tgt record internal edge endpoints; action multiplies outgoing labels on the left and incoming labels on the right by the inverse, including incident vertical edges. avg has matrix entry |J|⁻¹ times the sum over s in J of the indicator that the output configuration is action v s applied to the input configuration. This is the actual subgroup average, with row/output and column/input ordering fixed. B gives the six diagonal identity-flux projectors using all three exact oriented words for both adjacent row pairs. membership gives the three diagonal top-edge H constraints. I indexes precisely six faces and six vertices. O adds the three memberships; outputChecks uses H only at the two row-2 vertices and G at all four others. No projector or commutation identity is assumed.

VG and VM are the actual encoding matrices, with coefficients 1/216 and 1/72. VG sums over all G^6 potentials. mixedTuples restricts exactly the two top potentials to H and leaves the four lower potentials unrestricted. VM's logical index M is the actual two-element subgroup H. The expression asserts, separately for each check list, that every check is self-adjoint and idempotent and that every ordered pair commutes. “Orthogonal projector” thus means self-adjoint idempotent; pairwise commutation retains the article's meaning. The two common-range conclusions are explicit equivalences for every physical vector between membership in every individual check's actual image and membership in the actual encoding image. Neither fixed-point conditions nor range assumptions replace these conclusions. The final Gram identities VG†VG=I and VM†VM=I express both isometries in the stipulated orthonormal bases. Matrix.conjTranspose is the genuine complex Hilbert adjoint, including conjugation; it also represents that same adjoint under the first-argument-linear convention. Only the selected theorem's endpoint and required setup are translated, without reconstruction, orbit or other individual proof steps as extra conclusions.

The declaration checked was LocalChecksSpecifyExactlyTheEndpointCodes, its internal ID. Existing planned prerequisites remain unchanged; no new prerequisite ID, correctness hypothesis, helper obligation or axiom is introduced. They are potential proof suppliers rather than additional assumptions of this theorem. This self-contained statement does not need their declarations to elaborate. EndpointCheck.lean successfully elaborated the exact returned expression as Prop using the specific existing compiled imports Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic and Mathlib.LinearAlgebra.Matrix.ConjTranspose. Every Lean invocation used the prescribed compile-with-slot.sh wrapper, supplied compilation lock, Lean v4.36.0-rc2, -j1 and a 180-second compiler timeout beginning after slot acquisition. The final run exited 0 without warnings and its declaration axiom audit reports only propext, Classical.choice and Quot.sound. No memory failure, compiler timeout or slot-wait expiry occurred. All finite sums, configuration types and filtered potential domains remained symbolic. No upstream rebuild was performed. This verifies the statement expression, not a proof of Theorem 3.5. Mathlib's checked revision is 048fffa1dbcd080d3058fab41d8c188168595c22, licensed Apache-2.0; actual APIs used include Equiv.Perm, Equiv.swap, Finset.sum, Finset.filter, Matrix.conjTranspose, matrix multiplication, Matrix.mulVec and Set.range. No physicslib or Mackey-diagram theorem is claimed as a supplier for this statement check. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem LocalChecksSpecifyExactlyTheEndpointCodes : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
let B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
let avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
let membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
let inputChecks : I → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl p => B p
  | Sum.inr v => avg v Finset.univ
let outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix C G Complex := fun c g =>
  (1 / 216 : Complex) *
    Finset.sum Finset.univ (fun q : Q => if c = z g q then 1 else 0)
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let orthogonalProjector : Matrix C C Complex → Prop := fun P =>
  Matrix.conjTranspose P = P ∧ P * P = P
(∀ i : I, orthogonalProjector (inputChecks i)) ∧
(∀ i j : I,
  inputChecks i * inputChecks j =
    inputChecks j * inputChecks i) ∧
(∀ i : O, orthogonalProjector (outputChecks i)) ∧
(∀ i j : O,
  outputChecks i * outputChecks j =
    outputChecks j * outputChecks i) ∧
(∀ ψ : C → Complex,
  (∀ i : I, ψ ∈ Set.range (Matrix.mulVec (inputChecks i))) ↔
    ψ ∈ Set.range (Matrix.mulVec VG)) ∧
(∀ ψ : C → Complex,
  (∀ i : O, ψ ∈ Set.range (Matrix.mulVec (outputChecks i))) ↔
    ψ ∈ Set.range (Matrix.mulVec VM)) ∧
Matrix.conjTranspose VG * VG = (1 : Matrix G G Complex) ∧
Matrix.conjTranspose VM * VM = (1 : Matrix M M Complex)
```

Immediate internal dependencies: UniqueFlatPotentialReconstruction, VertexGaugePotentialActionAndEndpointOrbits, EndpointOrbitSizesAndAmplitudes, QuantumCodeEncoding, FiniteProjectiveMeasurement.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixAdjointProduct (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/LocalChecksSpecifyExactlyTheEndpointCodes.json), [proof](Proofs/LocalChecksSpecifyExactlyTheEndpointCodes.lean), [compilation evidence](evidence/LocalChecksSpecifyExactlyTheEndpointCodes-compile.json).

## TopVertexPotentialUpdate: Example 3.6: Top-vertex physical actions and their potential update

Main result; compiled and axiom-checked.

### Article

Example 3.6 — exact quotation from the matching article TeX:
“At the top-left gauge vertex $(1,2)$ the three physical actions are
\[
 h_{0,2}\mapsto h_{0,2}s^{-1},\qquad
 h_{1,2}\mapsto s h_{1,2},\qquad
 v_{1,1}\mapsto v_{1,1}s^{-1}.
\]
They are exactly the potential update $q_{1,2}\mapsto s q_{1,2}$.
For $s\in H$ this preserves each adjacent top-edge membership
constraint. This is why the output uses the $H$ average at that
vertex, rather than the $G$ average.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 3.6; p. 7; matching TeX english/physical-construction.tex, line 144. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=7)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article Example 3.6, p. 7, with the oriented patch and vertex-action conventions of Definition 3.1 and Section 3.1: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=7 ; matching english/physical-construction.tex, lines 144–155. Read the PDF page and matching TeX locally; both files have no diff from the cited revision. Checked the complete local counterpart of input.defectReport, source/status-and-corrections.md, at repository HEAD 0e90797214ee17b7ce8c1efbeed87474aef3e146, and the relevant research and formalization notes. No statement defect or correction is reported for this example; no unresolved source-access or missing-correction issue was encountered. The article endpoint is retained, with no portal substitution or owner amendment. Equiv.Perm multiplication is right-to-left composition; permutation labels 0,1,2 correspond to article labels 1,2,3, so a is the specified (12). H is exactly {e,a}. Q indexes the six internal potentials: its first coordinate 0,1 denotes article x=1,2, and its second coordinate is the unchanged height y=0,1,2. C retains all nine horizontal and four vertical labels. Its horizontal coordinates are the article (x,y); its vertical first coordinate 0,1 denotes article x=1,2, while its vertical second coordinate is the unchanged y=0,1. z includes the fixed left boundary potential g and right boundary potential e through the displayed article edge formulas. A specifies exactly the two incoming right-inverse actions and the one outgoing left action, leaving all ten other edges fixed. The first conjunct asserts equality of entire edge configurations under the single potential update, for arbitrary g, q and s. The second preserves each adjacent top membership predicate in both directions for s in H, including its complement, as required for the stated H-average convention. These are group-basis actions; the example requires no additional amplitude or normalization hypothesis. Only this endpoint is translated; no proof steps, general orbit theorem, or circuit fault claim are included. The exact type expression elaborated successfully as Prop with Mathlib.GroupTheory.Perm.Basic and Mathlib.Data.Set.Insert through the required shared-slot Lean v4.36.0-rc2 compiler (180-second timeout inside the acquired slot, exit 0), using existing build outputs. This checks the statement type, not a theorem proof. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem TopVertexPotentialUpdate : let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Set G := {1, a}
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let z : G → Q → C := fun g q =>
  (fun p =>
    if p.1 = 0 then g * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
let A : G → C → C := fun s w =>
  (fun p =>
    if p = (0, 2) then w.1 p * s⁻¹
    else if p = (1, 2) then s * w.1 p
    else w.1 p,
   fun p => if p = (0, 1) then w.2 p * s⁻¹ else w.2 p)
(∀ (g : G) (q : Q) (s : G),
  z g (Function.update q (0, 2) (s * q (0, 2))) = A s (z g q)) ∧
(∀ (s : G), s ∈ H → ∀ (w : C),
  ((A s w).1 (0, 2) ∈ H ↔ w.1 (0, 2) ∈ H) ∧
  ((A s w).1 (1, 2) ∈ H ↔ w.1 (1, 2) ∈ H))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibSwap-7e054e998594 (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/TopVertexPotentialUpdate.json), [proof](Proofs/TopVertexPotentialUpdate.lean), [compilation evidence](evidence/TopVertexPotentialUpdate-compile.json).

## UniqueFlatPotentialReconstruction: Every flat configuration has unique logical and gauge potentials

Main result; compiled and axiom-checked.

### Article

Theorem 3.5 proof, unnumbered potential-reconstruction result — exact quotation from the matching article TeX:
“Every configuration in \eqref{eq:potential-labels13} is flat by
cancellation in \eqref{eq:flat-words13}. Conversely, in a flat
configuration set $q_{2,y}=h_{2,y}$ and
$q_{1,y}=h_{1,y}h_{2,y}$. The right triangular relation gives
$v_{2,y}=q_{2,y}q_{2,y+1}^{-1}$; the middle quadrilateral relation
then gives $v_{1,y}=q_{1,y}q_{1,y+1}^{-1}$. Write
$g_y=h_{0,y}q_{1,y}$. The left triangular relation makes
$g_y=g_{y+1}$, so the common value $g$ produces exactly
\eqref{eq:potential-labels13}. This also proves uniqueness of $g,q$.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Theorem 3.5 proof, unnumbered potential-reconstruction result; p. 7; matching TeX english/physical-construction.tex, line 168. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: eq:potential-labels13 = equation (1) (p. 6); eq:flat-words13 = equation (4), with the complete flatness list (2)–(4) (p. 6).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=7)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article endpoint: the unnumbered flat-potential reconstruction result in the proof of Theorem 3.5, PDF p. 7, with Definition 3.1 and equations (1)–(4), pp. 5–6. Source: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=7 ; matching english/physical-construction.tex, especially lines 168–177. Read the local PDF page and matching TeX; their hashes match evidence/english-freeze.json, and both files have no diff from the cited article revision. Checked input.defectReport through its local counterpart source/status-and-corrections.md at repository HEAD 0e90797214ee17b7ce8c1efbeed87474aef3e146: no statement defect or correction is reported for this exact endpoint. The construction review also confirms the six oriented flatness relations and unique potential parametrization. No inaccessible source or missing correction remains. The article endpoint is retained; no portal substitution or owner amendment applies. G is the actual S3, represented by Equiv.Perm (Fin 3) with right-to-left composition; permutation labels 0,1,2 correspond to article labels 1,2,3. A Configuration consists of all nine horizontal labels h[x,y] and four vertical labels v[x+1,y]; the Potential index x=0,1 corresponds to article internal columns 1,2. Horizontal indices and row indices retain their article values. Fin.castSucc y and Fin.succ y select adjacent rows y and y+1 for precisely y=0,1. The locally defined z includes the fixed left-boundary potential g and right-boundary identity, and flat states exactly the two left triangular, two middle quadrilateral and two right triangular identity words, preserving their noncommutative order. The first conjunct states flatness for every logical/gauge potential assignment; the second states existence and joint uniqueness of g and all six potentials for every flat configuration. No subgroup-membership restriction or gauge-invariance hypothesis is imposed on this unrestricted reconstruction result. The surrounding Hilbert-space, subgroup, encoding and check-operator conventions do not add hypotheses to this configuration-level endpoint. Only the endpoint is translated; its reconstruction proof steps and the other conclusions of Theorem 3.5 are not added. EndpointCheck.lean successfully elaborated this type as Prop under the internal declaration name UniqueFlatPotentialReconstruction, importing only Mathlib.GroupTheory.Perm.Basic and using the required shared compilation-slot wrapper with the supplied Lean v4.36.0-rc2 environment. The compiler exited successfully; no upstream rebuild was performed. This verifies the statement expression, not a proof of the theorem. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem UniqueFlatPotentialReconstruction : let G := Equiv.Perm (Fin 3)
let Potential := Fin 2 → Fin 3 → G
let Configuration := (Fin 3 → Fin 3 → G) × (Fin 2 → Fin 2 → G)
let z : G × Potential → Configuration := fun p =>
  ( (fun x y =>
      if x = 0 then p.1 * (p.2 0 y)⁻¹
      else if x = 1 then p.2 0 y * (p.2 1 y)⁻¹
      else p.2 1 y),
    (fun x y => p.2 x (Fin.castSucc y) * (p.2 x (Fin.succ y))⁻¹) )
let flat : Configuration → Prop := fun cfg =>
  ∀ y : Fin 2,
    cfg.1 0 (Fin.castSucc y) * cfg.2 0 y * (cfg.1 0 (Fin.succ y))⁻¹ = 1 ∧
    cfg.1 1 (Fin.castSucc y) * cfg.2 1 y * (cfg.1 1 (Fin.succ y))⁻¹ *
      (cfg.2 0 y)⁻¹ = 1 ∧
    cfg.1 2 (Fin.castSucc y) * (cfg.1 2 (Fin.succ y))⁻¹ *
      (cfg.2 1 y)⁻¹ = 1
(∀ p : G × Potential, flat (z p)) ∧
(∀ cfg : Configuration, flat cfg → ExistsUnique (fun p : G × Potential => z p = cfg))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/UniqueFlatPotentialReconstruction.json), [proof](Proofs/UniqueFlatPotentialReconstruction.lean), [compilation evidence](evidence/UniqueFlatPotentialReconstruction-compile.json).

## VertexGaugePotentialActionAndEndpointOrbits: Vertex gauge actions update one potential and give the stated free transitive endpoint orbits

Main result; compiled and axiom-checked.

### Article

Theorem 3.5 proof, unnumbered potential-action and gauge-orbit result — exact quotation from the matching article TeX:
“A vertex permutation replaces $q_v$ by $s q_v$ and leaves all other
potentials and $g$ fixed. For a fixed $g$, the input gauge group
$G^6$ therefore acts freely and transitively on its potential tuples.
The invariant vectors are exactly the uniform sums
\eqref{eq:VG13}. For the output, the top membership constraints imply
$q_{2,2}=h_{2,2}\in H$,
$q_{1,2}=h_{1,2}h_{2,2}\in H$, and
$g=h_{0,2}h_{1,2}h_{2,2}\in H$.
Conversely these three conditions imply all top memberships. For
fixed $h=g\in H$, the permitted gauge group $H^2\times G^4$ acts
freely and transitively on exactly those tuples, so its invariant
vectors are exactly \eqref{eq:VM13}. Distinct tuples give distinct
orthogonal basis configurations, and distinct $g$ have distinct row
holonomies. The stated normalizations make both encodings
isometric and prove the two common-range statements.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Theorem 3.5 proof, unnumbered potential-action and gauge-orbit result; p. 7; matching TeX english/physical-construction.tex, line 178. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: eq:VG13 = equation (5) (p. 6); eq:VM13 = equation (6) (p. 6).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=7)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article endpoint: the unnumbered vertex-potential-action and endpoint-orbit result in the proof of Theorem 3.5, PDF p. 7, with Definitions 2.1, 3.1 and 3.3 and equations (1), (4), (5), (6). Source: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=7 ; matching english/physical-construction.tex, lines 178–195. Read the local PDF page and matching TeX. Both files match evidence/english-freeze.json hashes and have no diff from the cited article revision. Checked the complete local counterpart of input.defectReport, source/status-and-corrections.md, at repository HEAD 5838db5ec57250a8a710c5373972b48db0d59924, and the endpoint discussion in research/construction/ENGLISH_REVIEW.md and research/formalization-route-notes.md. No statement defect or correction is reported for this exact result. No inaccessible required source or missing correction remains. The article endpoint is retained; no portal substitution or material owner amendment applies.

G is the actual S3, with right-to-left permutation composition; point labels 0,1,2 correspond to article labels 1,2,3. H is precisely {e,(12)}. V indexes the six internal vertices, with column indices 0,1 representing article columns 1,2 and unchanged row indices 0,1,2. E consists of all nine horizontal and four vertical oriented edges. Vertical column indices are shifted the same way. z includes the left boundary g and right boundary identity. src and tgt record internal endpoints only; boundary vertices are never acted upon. A is the actual outgoing-left/incoming-right-inverse edge action, including all incident vertical edges. Function.update expresses the single changed potential, retaining every other potential and g.

The pointwise product act represents G^6. permitted restricts precisely the two top potentials to H, leaving the four lower potentials arbitrary in G; its subtype is the actual H^2 × G^4 gauge group and potential domain. Unique existence of a multiplier for every ordered pair expresses free transitivity, with output-domain closure included. The top-edge membership equivalence retains all three constraints and the restriction g in H. Complex-valued functions on the finite configuration set represent the full physical Hilbert space, with the displayed Hermitian inner product and delta-function orthonormal group basis. The invariant-vector clauses are per fixed logical sector, with explicit orbit support and arbitrary complex scalar multiples of the normalized uniform sums. Orthogonality is asserted for every pair of potential/logical assignments; every row holonomy equals g. bG and bM retain the exact amplitudes 1/216 and 1/72; VG and VM extend them by complex linear combinations. Preservation of the displayed inner products states both isometries. The two concluding common-range statements use support on the six actual identity-flux words, support on all three top memberships for the output, and fixed points of the exact subgroup averages. avg uses the inverse permutation on amplitudes and normalization 1/|J|; its top output groups are H and its other groups are G. Thus no encoding, orbit, invariance or range conclusion is assumed as a hypothesis. Only this selected endpoint and its concluding normalization/range assertions are translated; the preceding reconstruction and projector-commutation proof steps are not additional assertions. No circuit-level noise or decoder conclusion is introduced, consistently with input.request.

TranslationCheck.lean successfully elaborated this exact expression as VertexGaugePotentialActionAndEndpointOrbits : Prop, importing Mathlib.GroupTheory.Perm.Fin and Mathlib.Basic.Complex.Basic. The prescribed shared compilation-slot wrapper ran Lean v4.36.0-rc2 with -j1 and a 180-second timeout started after slot acquisition; the final check exited 0 without warnings. All sums, intervals and filters remained symbolic. Existing compiled outputs were used, with no upstream rebuild. The actual Mathlib snapshot is 048fffa1dbcd080d3058fab41d8c188168595c22, licensed Apache-2.0; its permutation, finite-sum and complex-number infrastructure is used here. This endpoint requires no external Mackey-diagram declaration. This validates the statement expression, not a theorem proof. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem VertexGaugePotentialActionAndEndpointOrbits : let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let permitted : Q → Prop := fun q => ∀ x : Fin 2, q (x, 2) ∈ H
let QH : Finset Q := Finset.filter permitted Finset.univ
let M := {h : G // h ∈ H}
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y) else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let A : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let act : Q → Q → Q := fun t q v => t v * q v
let allowed : V → G → Prop := fun v s => v.2 = 2 → s ∈ H
let top : C → Prop := fun c => ∀ x : Fin 3, c (Sum.inl (x, 2)) ∈ H
let flat : C → Prop := fun c => ∀ y : Fin 2,
  c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹ = 1 ∧
  c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹ = 1 ∧
  c (Sum.inl (2, Fin.castSucc y)) * (c (Sum.inl (2, Fin.succ y)))⁻¹ *
      (c (Sum.inr (1, y)))⁻¹ = 1
let ket : C → C → Complex := fun c d => if c = d then 1 else 0
let innerC : (C → Complex) → (C → Complex) → Complex := fun ψ φ =>
  Finset.sum Finset.univ (fun c => star (ψ c) * φ c)
let bG : G → C → Complex := fun g c =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Q => ket (z g q) c)
let bM : M → C → Complex := fun h c =>
  (1 / 72 : Complex) * Finset.sum QH (fun q => ket (z (Subtype.val h) q) c)
let VG : (G → Complex) → C → Complex := fun f c =>
  Finset.sum Finset.univ (fun g => f g * bG g c)
let VM : (M → Complex) → C → Complex := fun f c =>
  Finset.sum Finset.univ (fun h => f h * bM h c)
let avg : V → Finset G → (C → Complex) → C → Complex := fun v J ψ c =>
  (Finset.card J : Complex)⁻¹ * Finset.sum J (fun s => ψ (A v s⁻¹ c))
let inputFixed : (C → Complex) → Prop := fun ψ =>
  (∀ c, ¬ flat c → ψ c = 0) ∧ ∀ v, avg v Finset.univ ψ = ψ
let outputFixed : (C → Complex) → Prop := fun ψ =>
  (∀ c, ¬ flat c → ψ c = 0) ∧
  (∀ c, ¬ top c → ψ c = 0) ∧
  ∀ v, avg v (if v.2 = 2 then H else Finset.univ) ψ = ψ
(∀ (g : G) (q : Q) (v : V) (s : G),
  A v s (z g q) = z g (Function.update q v (s * q v))) ∧
(∀ q r : Q, ExistsUnique (fun t : Q => act t q = r)) ∧
(∀ (g : G) (q : Q), top (z g q) ↔ g ∈ H ∧ permitted q) ∧
(∀ t q : Q, permitted t → permitted q → permitted (act t q)) ∧
(∀ q r : Q, permitted q → permitted r →
  ExistsUnique (fun t : {t : Q // permitted t} => act (Subtype.val t) q = r)) ∧
(∀ (g : G) (ψ : C → Complex),
  ((∀ c, (¬ ∃ q : Q, z g q = c) → ψ c = 0) ∧
    ∀ (v : V) (s : G) (c : C), ψ (A v s c) = ψ c) ↔
  ∃ α : Complex, ψ = fun c => α * bG g c) ∧
(∀ (h : M) (ψ : C → Complex),
  ((∀ c, (¬ ∃ q : Q, permitted q ∧ z (Subtype.val h) q = c) → ψ c = 0) ∧
    ∀ (v : V) (s : G), allowed v s → ∀ c : C, ψ (A v s c) = ψ c) ↔
  ∃ α : Complex, ψ = fun c => α * bM h c) ∧
(∀ (g g' : G) (q q' : Q),
  innerC (ket (z g q)) (ket (z g' q')) =
    if g = g' ∧ q = q' then 1 else 0) ∧
(∀ (g : G) (q : Q) (y : Fin 3),
  z g q (Sum.inl (0, y)) * z g q (Sum.inl (1, y)) *
    z g q (Sum.inl (2, y)) = g) ∧
(∀ f k : G → Complex,
  innerC (VG f) (VG k) = Finset.sum Finset.univ (fun g => star (f g) * k g)) ∧
(∀ f k : M → Complex,
  innerC (VM f) (VM k) = Finset.sum Finset.univ (fun h => star (f h) * k h)) ∧
(∀ ψ : C → Complex, inputFixed ψ ↔ ∃ f : G → Complex, VG f = ψ) ∧
(∀ ψ : C → Complex, outputFixed ψ ↔ ∃ f : M → Complex, VM f = ψ)
```

Immediate internal dependencies: UniqueFlatPotentialReconstruction, TopVertexPotentialUpdate, EndpointOrbitSizesAndAmplitudes.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/VertexGaugePotentialActionAndEndpointOrbits.json), [proof](Proofs/VertexGaugePotentialActionAndEndpointOrbits.lean), [compilation evidence](evidence/VertexGaugePotentialActionAndEndpointOrbits-compile.json).

## TopEdgeProjectorScalarCompression: Example 3.8: Top-edge rank-one projector compression in both codes

Main result; compiled and axiom-checked.

### Article

Example 3.8 — exact quotation from the matching article TeX:
“The rank-one edge projector $|e\rangle\langle e|$ on a top horizontal
edge compresses to $I/6$ for $V_G$ and $I/2$ for $V_M$: every input
potential is uniform in $G$, while the two top output potentials and
the logical value lie in $H$, giving a uniform top label in $H$.
Detectability concerns logical independence of this probability, rather
than equality of these two physical probabilities for different codes.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.7, p. 7:
“An operator has support in an edge set $S$ if it is an arbitrary linear
operator on those tensor factors and identity on the other factors.
For an isometric encoding $V$, an operator is detectable when
$V^*OV$ is a scalar multiple of identity. The quantum distance is the
least size of a support of a nondetectable operator. Arbitrary unknown
one-edge noise means the linear span of all operators supported on any
one edge; its correction requires the Knill--Laflamme condition for all
pairs of such errors.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 3.8; p. 7; matching TeX english/physical-construction.tex, line 205. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=7)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article endpoint: Example 3.8, p. 7, Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=7 ; matching english/physical-construction.tex:205-212, with Definitions 2.1, 3.1, 3.3 and 3.7. Read the supplied selected quotation, the matching local TeX setup and endpoint, and page 7 of both the frozen PDF recovered directly from that git revision and the current local PDF using PyMuPDF. The frozen PDF SHA256 is 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. The TeX fragment SHA256 is 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280; git diff --exit-code confirms it is unchanged from the cited revision. The current nineteen-page PDF SHA256 is 4d54bd712558e2e97f8333baf36cae5c9d1f00522d5ccd60341d1c445f05b4ee, matching evidence/english-current.json. Its foundation appendix leaves this endpoint unchanged. Remote GitHub URLs were not independently fetched; the corresponding local sources were accessible.

Checked input.defectReport through its complete local counterpart source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It reports no statement defect or correction for this exact example. Read the relevant construction review, research/formalization-route-notes.md, source/quantum-foundations-direction.md and evidence/owner-quantum-foundations-extension.json. The reported correlated-marginal concern affects a product-uniform shortcut for two-edge marginals, not this one-edge compression statement. The resource-primitive clarification concerns a different endpoint. No missing correction affecting Example 3.8 was identified. The article endpoint is retained; item.portal is null.

The owner clarification in input.request and source/quantum-foundations-direction.md makes the finite-dimensional quantum model explicit and preserves all existing mathematical endpoints. It is not an article defect or an amendment to this example. No amendment request ID for this endpoint was supplied or invented. The orthonormal group basis, tensor composition and complex Hilbert adjoint are retained. This endpoint concerns ideal code compression and logical independence of an edge-outcome probability. It makes no claim about microscopic protocol correctness, encoded distance, circuit-level fault distance, noisy verification, noise resilience or decoder correctness.

G is the actual S_3 represented by Equiv.Perm (Fin 3), with right-to-left composition. Article point labels 1,2,3 correspond to 0,1,2, so a=Equiv.swap 0 1 is exactly (12) and H={e,a}. M is precisely this two-element subgroup as a type. Q contains all six internal potentials: internal column indices 0,1 represent article columns 1,2, and row indices remain 0,1,2. E contains all nine horizontal and four vertical oriented edges, and C=E→G is the full physical configuration basis. z preserves the exact noncommutative edge formula u_source*u_target inverse, left boundary g and right boundary identity. The orthonormal coordinate Hilbert space on C is the complete thirteen-edge tensor product, not an orbit-only or top-row substitute.

VG and VM are the actual encoding matrices, with amplitudes 1/216 and 1/72. VG sums over all G^6 potentials. mixedTuples restricts exactly the two row-2 potentials to H, leaving the other four unrestricted; VM also restricts the logical input to H. These definitions match the registered LocalChecksSpecifyExactlyTheEndpointCodes translation. The neighboring check lists, reconstruction and distance assertions are not extra conclusions or hypotheses here. The named coset representatives and branch maps do not occur in this selected endpoint.

For each of the three top horizontal edges x, P x has matrix entries δ(c,d) times the indicator c(h_x,2)=e. Thus P x is exactly the local rank-one edge projector tensored with identity on every other edge; it is not rank one on the entire lattice. Matrix.conjTranspose is the genuine complex Hilbert adjoint, and the two displayed matrix equations assert VG†(P x)VG=I/6 and VM†(P x)VM=I/2 on their respective logical spaces. Scalar multiples of the full logical identity retain logical independence, including zero off-diagonal logical entries, and retain the distinct physical probabilities for the two codes. The article's uniformity explanation is not translated into separate proof-step assertions. No normalization hypothesis is needed for these linear-operator identities.

EndpointCheck.lean successfully elaborated the exact returned expression as the proposition TopEdgeProjectorScalarCompression, using its internal ID as the declaration name. The shared-slot invocation used precisely the required compile-with-slot.sh wrapper and lock, Lean v4.36.0-rc2, -j1 and a 180-second compiler timeout starting after slot acquisition. It exited 0 without warnings; #print axioms reports only propext, Classical.choice and Quot.sound. This validates the statement expression, not a proof of Example 3.8; value is null. No memory failure, compiler timeout or slot-wait expiry occurred. All matrix indices, finite sums and the filtered potential domain remained symbolic. Existing compiled outputs were used without an upstream rebuild. Specific imports were Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic and Mathlib.LinearAlgebra.Matrix.ConjTranspose. Mathlib's checked revision is 048fffa1dbcd080d3058fab41d8c188168595c22, licensed Apache-2.0; actual APIs used include Equiv.Perm, Equiv.swap, Finset.filter, Finset.sum, Matrix.conjTranspose, matrix multiplication and scalar multiplication. No physicslib or external Mackey-diagram theorem is used or claimed as a supplier for this statement check. The planned dependency LocalChecksSpecifyExactlyTheEndpointCodes remains unchanged; no new prerequisite ID, correctness assumption, sorry, native_decide or axiom is introduced. No rejection reasons were supplied in context.feedback. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem TopEdgeProjectorScalarCompression : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let Q := (Fin 2 × Fin 3) → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix C G Complex := fun c g =>
  (1 / 216 : Complex) *
    Finset.sum Finset.univ (fun q : Q => if c = z g q then 1 else 0)
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let P : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) = 1 then 1 else 0
∀ x : Fin 3,
  Matrix.conjTranspose VG * (P x * VG) =
    (1 / 6 : Complex) • (1 : Matrix G G Complex) ∧
  Matrix.conjTranspose VM * (P x * VM) =
    (1 / 2 : Complex) • (1 : Matrix M M Complex)
```

Immediate internal dependencies: LocalChecksSpecifyExactlyTheEndpointCodes, EndpointOrbitSizesAndAmplitudes.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/TopEdgeProjectorScalarCompression.json), [proof](Proofs/TopEdgeProjectorScalarCompression.lean), [compilation evidence](evidence/TopEdgeProjectorScalarCompression-compile.json).

## BothEndpointCodesHaveQuantumDistanceThree: Theorem 3.9: Both endpoint codes have quantum distance three

Main result; compiled and axiom-checked.

### Article

Theorem 3.9 — exact quotation from the matching article TeX:
“\label{thm:distance13}
For every operator $O$ supported on at most two data edges, there
are scalars $\lambda_O,\mu_O$ such that
\[
 V_G^*OV_G=\lambda_O I_{\mathbb C[G]},\qquad
 V_M^*OV_M=\mu_O I_{\mathbb C[H]}.
\]
Consequently each code corrects arbitrary unknown one-edge errors,
and each has distance exactly three.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.7, p. 7:
“An operator has support in an edge set $S$ if it is an arbitrary linear
operator on those tensor factors and identity on the other factors.
For an isometric encoding $V$, an operator is detectable when
$V^*OV$ is a scalar multiple of identity. The quantum distance is the
least size of a support of a nondetectable operator. Arbitrary unknown
one-edge noise means the linear span of all operators supported on any
one edge; its correction requires the Knill--Laflamme condition for all
pairs of such errors.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Theorem 3.9; p. 8; matching TeX english/physical-construction.tex, line 214. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=8)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Theorem 3.9, “Both endpoint codes have quantum distance three,” p. 8 of Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), matching english/physical-construction.tex, thm:distance13, lines 214–225. Source: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=8 . Read the pinned original PDF pages 2, 6, 7 and 8 and the matching TeX setup, encodings, edge-support definition and selected theorem. The original PDF and TeX were extracted read-only from the cited local Git revision; their SHA256 values are respectively 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1 and 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280, matching evidence/english-freeze.json. The current physical-construction.tex is byte-identical to that frozen source. The later foundation appendix does not amend this original endpoint. The GitHub URLs were not separately fetched; the exact original local sources were accessible.

Checked input.defectReport through the complete local source/status-and-corrections.md at observed repository HEAD 3e795560f6f8f48f5e6e447a7302380754f433e8, file SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It reports no statement defect or correction for this exact theorem. Its mixed-code marginal qualification rejects a product-marginal shortcut and retains logical independence; it does not change Theorem 3.9. Also read the applicable distance section of research/construction/ENGLISH_REVIEW.md, research/formalization-route-notes.md and research/diagram-adjoint-conventions.md. The review confirms all three endpoint conclusions, including genuine error correction. No required source was inaccessible and no missing correction was identified. The article endpoint is retained; item.portal is null, so no Alphabeta portal substitution applies.

The expression uses the actual finite physical configuration basis, rather than arbitrary encodings assumed to satisfy compression or recovery. G is Equiv.Perm (Fin 3), with right-to-left permutation composition; a swaps 0 and 1, representing the printed (12). H={1,a}, and M is its actual subtype, the logical basis of the mixed code. Edge is the disjoint sum of nine horizontal and four vertical edges. The potential-column indices 0 and 1 represent printed internal columns 1 and 2; horizontal indices and row labels retain their printed values. The z formulas retain the common left-boundary value g, right-boundary identity, all six internal potentials, and the orientation u_source*u_target inverse. VG and VM have exactly the printed coefficients 1/216 and 1/72. VG sums every G^6 potential tuple; VM restricts precisely the two top potentials to H, with the other four unrestricted. Matrix rows are output configurations and columns are input basis labels. These orbit encodings are the endpoint codes identified by the existing LocalChecksSpecifyExactlyTheEndpointCodes prerequisite, whose isometry and local-check conclusions are not added here as assumed hypotheses.

The supported predicate is exactly Definition 3.7 in orthonormal configuration coordinates: an arbitrary matrix A on the selected factors and identity on every complementary factor. In particular its diagonal coefficients are independent of complementary labels, as well as its off-diagonal complementary coefficients vanishing. It permits arbitrary complex, non-diagonal and non-Hermitian operators. The first conjunct retains the simultaneous scalar-compression conclusions for every support of cardinality at most two, with independent complex scalars for the two actual encodings. All adjoints are Matrix.conjTranspose, including complex coefficient conjugation; no diagram dual replaces a Hilbert adjoint.

oneEdgeErrors is the full complex linear span of operators supported on at most one edge, as stipulated in Definition 3.7. It permits unknown locations and coherent sums across locations. correctsOneEdge specifies actual correction, rather than stopping at a Knill–Laflamme condition: it asserts existence of a finite physical recovery Kraus family D, normalized by sum_j D_j adjoint*D_j=I on the entire physical space. Thus D defines a completely positive trace-preserving map on all physical operators. This same family is chosen before the error channel, and works for every finite Kraus family E with each E_i in the stipulated error span and sum_i E_i adjoint*E_i=I. The double-sum identity is exactly recovery(error(V*rho*V adjoint))=V*rho*V adjoint for every logical matrix rho. These are the defining input conditions of an arbitrary noise channel in the error class, not assumptions of recovery correctness or decoder correctness. Quantifying every complex logical matrix expresses the linear-superoperator identity; its restriction to positive trace-one matrices is the physical density-state conclusion. Separate recovery families are asserted for the two codes. No measurement record, circuit implementation or fault-tolerance property is imposed on these existential recovery channels.

distance is the infimum in Nat of the cardinalities of supports of nondetectable physical operators, precisely the least-support definition in Definition 3.7. It uses the actual compression map for each encoding and asserts equality to three for each code, retaining the upper bound as well as the two-edge detectability lower bound. The logical dimensions here are six and two, so no one-dimensional-code convention is needed. The selected theorem's endpoint and necessary definitions alone are translated: no connectivity cases, potential bijections, sign-witness calculation, marginal-count example or other individual proof steps are appended as conclusions.

Applied the explicit owner conventions in input.request. This is an encoded quantum-distance theorem and an ideal exact error-correction existence statement. It assumes neither noise resilience nor a correct implemented decoder and asserts no circuit-level fault distance or noisy circuit fault tolerance. Read the material owner clarification source/quantum-foundations-direction.md, SHA256 9c5a9d405e19c5655845ea43f214cd641fe4ad63ce412819b8583e1ba7425a5a: the finite-dimensional quantum-mechanics postulates are explicitly adopted in the added foundation appendix while original mathematical endpoints remain unchanged. The mathematical Kraus identities here introduce no new physical axiom. This clarification is not a defect in the article and does not mathematically amend Theorem 3.9; no owner amendment request ID was supplied or invented.

EndpointCheck.lean successfully elaborated the exact returned expression as the Prop-valued declaration BothEndpointCodesHaveQuantumDistanceThree, using the internal prerequisite ID. The final shared-slot check exited 0 without warnings, and its declaration axiom audit lists only propext, Classical.choice and Quot.sound. This validates the statement expression, not a proof of Theorem 3.9; value is null. Every Lean check used the prescribed compile-with-slot.sh wrapper, /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, Lean v4.36.0-rc2, -j1, and timeout --kill-after=8s 180s starting after slot acquisition. An initial reserved-token binder spelling was repaired without changing the statement. No memory failure, compiler timeout or slot-wait expiry occurred. The final expression contains no sorry, new axiom or native_decide. All finite configuration domains, potential sums and filters remain symbolic; no full configuration enumeration or upstream rebuild was performed. Specific imports were Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic, Mathlib.LinearAlgebra.Matrix.ConjTranspose and Mathlib.LinearAlgebra.Span.Basic. The checked installed Mathlib pin is 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. Actual APIs include Equiv.Perm, Equiv.swap, Finset.filter, Finset.sum, Submodule.span, Matrix.conjTranspose, matrix multiplication and sInf. No compiled declaration for the planned distance/recovery prerequisites was available on the supplied project path; this self-contained statement check requires no unproved prerequisite result. No Physlib or Xiao theorem is used or claimed as a proof supplier here. Existing planned prerequisites are unchanged and no new prerequisite IDs or correctness hypotheses are introduced. context.feedback contains no rejection reasons. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem BothEndpointCodesHaveQuantumDistanceThree : letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let Potential := Fin 2 × Fin 3 → G
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Operator := Matrix Configuration Configuration Complex
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if out = z g q then 1 else 0)
let VM : Matrix Configuration M Complex := fun out h =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if out = z (Subtype.val h) q then 1 else 0)
let supported : Finset Edge → Operator → Prop := fun S O =>
  ∃ A : Matrix ({f : Edge // f ∈ S} → G) ({f : Edge // f ∈ S} → G) Complex,
    ∀ out inp : Configuration,
      O out inp =
        if ∀ f : Edge, f ∉ S → out f = inp f
        then A (fun f => out (Subtype.val f)) (fun f => inp (Subtype.val f))
        else 0
let oneEdgeErrors : Submodule Complex Operator :=
  Submodule.span Complex {O : Operator | ∃ S : Finset Edge,
    Finset.card S ≤ 1 ∧ supported S O}
let detectable := fun (L : Type) [Fintype L] [DecidableEq L]
    (V : Matrix Configuration L Complex) (O : Operator) =>
  ∃ c : Complex, Matrix.conjTranspose V * O * V = c • (1 : Matrix L L Complex)
let distance := fun (L : Type) [Fintype L] [DecidableEq L]
    (V : Matrix Configuration L Complex) =>
  sInf {k : Nat | ∃ (S : Finset Edge) (O : Operator),
    Finset.card S = k ∧ supported S O ∧ ¬ detectable L V O}
let correctsOneEdge := fun (L : Type) [Fintype L] [DecidableEq L]
    (V : Matrix Configuration L Complex) =>
  ∃ (k : Nat) (D : Fin k → Operator),
    Finset.sum Finset.univ (fun j : Fin k =>
      Matrix.conjTranspose (D j) * D j) = (1 : Operator) ∧
    ∀ (m : Nat) (E : Fin m → Operator),
      (∀ i : Fin m, E i ∈ oneEdgeErrors) →
      Finset.sum Finset.univ (fun i : Fin m =>
        Matrix.conjTranspose (E i) * E i) = (1 : Operator) →
      ∀ ρ : Matrix L L Complex,
        Finset.sum Finset.univ (fun j : Fin k =>
          Finset.sum Finset.univ (fun i : Fin m =>
            (D j * (E i * V)) * ρ * Matrix.conjTranspose (D j * (E i * V)))) =
            V * ρ * Matrix.conjTranspose V
(∀ (S : Finset Edge) (O : Operator),
  Finset.card S ≤ 2 → supported S O →
  ∃ lambda mu : Complex,
    Matrix.conjTranspose VG * O * VG = lambda • (1 : Matrix G G Complex) ∧
    Matrix.conjTranspose VM * O * VM = mu • (1 : Matrix M M Complex)) ∧
correctsOneEdge G VG ∧ correctsOneEdge M VM ∧
distance G VG = 3 ∧ distance M VM = 3
```

Immediate internal dependencies: LocalChecksSpecifyExactlyTheEndpointCodes, TwoEdgeErasureGraphProperties, WeightThreeLogicalSignOperator, QuantumCodeDistance, KnillLaflammeSyndromeRecovery, EndpointOrbitSizesAndAmplitudes, UniqueFlatPotentialReconstruction, LocalOperatorSupport.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixUnitBasis (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/BothEndpointCodesHaveQuantumDistanceThree.json), [proof](Proofs/BothEndpointCodesHaveQuantumDistanceThree.lean), [compilation evidence](evidence/BothEndpointCodesHaveQuantumDistanceThree-compile.json).

## CorrelatedTwoEdgeMarginalDoesNotRevealTheQubit: Example 3.10: A genuine correlation that does not reveal the qubit

Main result; compiled and axiom-checked.

### Article

Example 3.10 — exact quotation from the matching article TeX:
“Take the two edges $h_{0,1}$ and $v_{1,1}$. In the output their
labels $x,y$ satisfy
\[
 xy=(h q_{1,1}^{-1})(q_{1,1}q_{1,2}^{-1})
   =h q_{1,2}^{-1}\in H.
\]
For either logical value $h=e$ or $h=a$, each of the twelve pairs
$(x,y)\in G^2$ with $xy\in H$ occurs exactly $432$ times in the
$5184$-term orbit: determine $q_{1,1}=x^{-1}h$ and
$q_{1,2}=y^{-1}q_{1,1}\in H$, choose $q_{2,2}\in H$ in two ways,
and choose the other three unrestricted $G$ potentials in $6^3$ ways. Thus the two-edge marginal is
$\frac1{12}\sum_{xy\in H}|x,y\rangle\langle x,y|$.
It is independent of $h$ but is not a product of two maximally mixed
$G$ edges. A product-marginal argument would be incorrect.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 3.10; p. 8; matching TeX english/physical-construction.tex, line 225. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=8)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Example 3.10, “A genuine correlation that does not reveal the qubit,” p. 8 of Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=8 ; matching english/physical-construction.tex:225–241. Read this endpoint in both the frozen PDF retrieved from the local Git object and the current canonical PDF, together with the matching TeX and Definitions 2.1, 3.1 and 3.3 for conventions. Frozen PDF SHA256: 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. Current PDF SHA256: 4d54bd712558e2e97f8333baf36cae5c9d1f00522d5ccd60341d1c445f05b4ee. Their page-8 extracted texts are identical; the physical-construction.tex file is unchanged from that frozen revision, with SHA256 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280. The current PDF adds the owner-requested foundation appendix without changing this endpoint.

Checked the complete input.defectReport via its local counterpart source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567, at local repository HEAD 3e795560f6f8f48f5e6e447a7302380754f433e8. Also read research/construction/ENGLISH_REVIEW.md and research/formalization-route-notes.md, and consulted the relevant construction-report findings. The report explicitly retains the fact that mixed-code two-edge marginals need not be products. The independent English review affirms this exact example and its twelve pairs, multiplicity 432 and probability 1/12. Historical correction of an earlier candidate product-marginal argument is already incorporated in the original frozen article; it is not a defect in Example 3.10. No statement defect or missing correction for this endpoint is reported. Retain the article statement; item.portal is null and no portal substitution applies. All necessary sources were accessible through local snapshots; remote URLs were not separately fetched. PDF reading used PyMuPDF because pdftotext was unavailable.

G is exactly Equiv.Perm (Fin 3), whose multiplication composes right to left. Lean labels 0,1,2 represent article points 1,2,3, and a is the transposition (12). H is exactly {e,a}; quantification over h with h in H retains precisely the two logical basis values in the example. Internal x-index 0 represents article column 1 and index 1 represents column 2. Horizontal edge indices retain the article's 0,1,2. E contains the nine horizontal and four vertical oriented edges; z is the article's complete thirteen-edge potential configuration with left boundary h, right boundary e, and label u_source*u_target inverse. Thus f₀ is h_{0,1}, f₁ is v_{1,1}, labels h q=(h*q_{1,1} inverse, q_{1,1}*q_{1,2} inverse), and q (0,2) is q_{1,2}. mixedTuples preserves both top H constraints and all four unrestricted G potentials. These are the same concrete configuration and orbit conventions as LocalChecksSpecifyExactlyTheEndpointCodes, the supplied prerequisite; no replacement abstract code is assumed.

rho is the actual reduced matrix of V_M|h><h|V_M adjoint, expanded directly from V_M|h>=(1/72) sum over mixedTuples |z(h,q)>. The double sum traces out exactly the other eleven edges: their labels must agree, while the two retained labels specify the row and column independently. The coefficient includes complex conjugation through Star.star and the exact amplitude 1/72. This definition retains coherent off-diagonal contributions until they are proved to vanish; it does not define the marginal to be a classical frequency distribution. Consequently rho h=marginal asserts the full operator equality, including every off-diagonal entry. marginal is precisely (1/12) sum over xy in H |x,y><x,y| in the stipulated orthonormal group basis. productMixed is explicitly (I_G/6) tensor (I_G/6). The inequality states the source's nonproduct conclusion. Orbit size 5184, allowed-pair count 12, exact multiplicity 432 for allowed pairs and zero otherwise, the label-product relation, and independence of h are all conclusions. Only this example's endpoint is translated; its counting proof steps and the neighboring general distance theorem are not restated.

Material owner clarification: input.request and source/quantum-foundations-direction.md require explicit adopted quantum-mechanical conventions. Here the physical interpretation uses orthonormal tensor group bases, the pure-state outer product and partial trace in finite-dimensional quantum mechanics. These are the adopted physical model; the resulting finite sums are ordinary mathematics. This is a reduced-state assertion, with no assertion of microscopic circuit implementation, encoded distance, circuit fault distance, noise resilience or decoder correctness. The owner clarification leaves the original mathematical endpoint unchanged and is not an article defect or an owner amendment of this example. No amendment request ID was supplied or invented. No rejection reasons were supplied in context.feedback.

EndpointCheck.lean defines CorrelatedTwoEdgeMarginalDoesNotRevealTheQubit as exactly this proposition. It elaborated successfully using the required shared compilation-slot wrapper, Lean v4.36.0-rc2, -j1, and timeout --kill-after=8s 180s placed after slot acquisition. Exit code 0; #print axioms reports only propext, Classical.choice and Quot.sound. This checks the statement expression, not a proof of its conclusions; value is null. No compiler timeout, slot-wait expiry, memory failure, sorry, new axiom, native_decide, new prerequisite ID or upstream rebuild occurred. Specific imports used were Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic and Mathlib.Data.Matrix.Basic, through existing compiled outputs. Mathlib pin: 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0; actual APIs include Equiv.Perm, Equiv.swap, Finset.filter/card/sum, Matrix and Star.star. Finite filters and sums remain symbolic. No physicslib or external Mackey-diagram result is used or claimed as a supplier for this endpoint. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem CorrelatedTwoEdgeMarginalDoesNotRevealTheQubit : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let Q := Fin 2 × Fin 3 → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let P := G × G
let z : G → Q → C := fun h q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then h * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let f₀ : E := Sum.inl (0, 1)
let f₁ : E := Sum.inr (0, 1)
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let labels : G → Q → P := fun h q => (z h q f₀, z h q f₁)
let allowed : Finset P :=
  Finset.filter (fun p => p.1 * p.2 ∈ H) Finset.univ
let rho : G → Matrix P P Complex := fun h p p' =>
  (1 / 72 : Complex) * Star.star (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q =>
      Finset.sum mixedTuples (fun q' =>
        if labels h q = p ∧ labels h q' = p' ∧
            (∀ e : E, e ≠ f₀ → e ≠ f₁ → z h q e = z h q' e)
        then (1 : Complex) else 0))
let marginal : Matrix P P Complex := fun p p' =>
  if p = p' ∧ p.1 * p.2 ∈ H then (1 / 12 : Complex) else 0
let productMixed : Matrix P P Complex := fun p p' =>
  (if p.1 = p'.1 then (1 / 6 : Complex) else 0) *
    (if p.2 = p'.2 then (1 / 6 : Complex) else 0)
Finset.card mixedTuples = 5184 ∧
Finset.card allowed = 12 ∧
(∀ h : G, h ∈ H → ∀ q ∈ mixedTuples,
  (labels h q).1 * (labels h q).2 = h * (q (0, 2))⁻¹ ∧
    (labels h q).1 * (labels h q).2 ∈ H) ∧
(∀ h : G, h ∈ H → ∀ p : P,
  Finset.card (Finset.filter (fun q => labels h q = p) mixedTuples) =
    if p.1 * p.2 ∈ H then 432 else 0) ∧
(∀ h : G, h ∈ H → rho h = marginal) ∧
(∀ h h' : G, h ∈ H → h' ∈ H → rho h = rho h') ∧
marginal ≠ productMixed
```

Immediate internal dependencies: LocalChecksSpecifyExactlyTheEndpointCodes, EndpointOrbitSizesAndAmplitudes, UniqueFlatPotentialReconstruction, TwoEdgeErasureGraphProperties.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/CorrelatedTwoEdgeMarginalDoesNotRevealTheQubit.json), [proof](Proofs/CorrelatedTwoEdgeMarginalDoesNotRevealTheQubit.lean), [compilation evidence](evidence/CorrelatedTwoEdgeMarginalDoesNotRevealTheQubit-compile.json).

## TwoEdgeErasureGraphProperties: Deleting at most two edges leaves the patch connected and removes no two-edge logical path

Main result; compiled and axiom-checked.

### Article

Theorem 3.9 proof, unnumbered small-support graph result — exact quotation from the matching article TeX:
“Collapse all left rough boundary vertices to $L$ and all right rough
vertices to $R$, retaining the six internal vertices and thirteen
edges. Let $S$ contain at most two edges. The complement of $S$ is
connected, as follows. If at most one horizontal edge has been
removed from each row, every remaining row segment reaches $L$ or
$R$, and an intact row connects $L$ to $R$. Such an intact row
exists because there are three rows and at most two removals. If
instead two horizontal edges were removed from a single row, both
other rows and all vertical edges are intact. The intact rows
connect $L$ and $R$, and any isolated middle segment of the damaged
row joins one of them by a vertical edge. This exhausts all cases.
Also $S$ contains no $L$--$R$ path: the shortest such path has three
edges, whereas $|S|\leq2$.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Theorem 3.9 proof, unnumbered small-support graph result; p. 8; matching TeX english/physical-construction.tex, line 242. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=8)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article endpoint: the unnumbered small-support graph result in the proof of Theorem 3.9, PDF p. 8, with the patch of Definition 3.1, pp. 5–6. Source: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=8 ; matching english/physical-construction.tex, lines 242–255. Read the local PDF page and matching TeX, including the patch definition. The PDF and TeX SHA256 hashes match evidence/english-freeze.json, and neither file differs from the cited article revision. Checked the complete local counterpart of input.defectReport, source/status-and-corrections.md, at repository HEAD 5838db5ec57250a8a710c5373972b48db0d59924, together with the relevant distance-proof passages in research/construction/ENGLISH_REVIEW.md and research/formalization-route-notes.md. No statement defect or correction is reported for this exact result. No required source was inaccessible and no missing correction was found. Retain the article endpoint; no portal substitution or material owner amendment applies.

Vertex contains exactly the two collapsed rough-boundary vertices L and R and the six internal vertices. Sum.inl 0 and Sum.inl 1 are L and R. Sum.inr (x,y) represents article vertex (x+1,y), so internal column indices 0,1 represent article columns 1,2; rows are unchanged. Edge contains all nine horizontal edges and four vertical edges. Sum.inl (x,y) is h_(x,y), and Sum.inr (x,y) is v_(x+1,y). src and tgt retain the article orientations and collapse all three left endpoints to L and all three right endpoints to R. SimpleGraph.fromRel takes the undirected graph of the displayed oriented incidence relation; the actual incidence list has no loops or repeated unordered edges, so no physical edge is lost. graph T retains all eight vertices and precisely the edges indexed by T. Finset.univ \ S deletes edges only. The hypothesis is exactly that S contains at most two distinct edges. The conclusion asserts connectivity of the complement and absence of any L–R walk in the S-only graph, equivalent to absence of an L–R path. It states no row-case proof steps or potential-configuration consequences. The supporting shortest-path observation is not translated as an additional endpoint. The group, permutation, orthonormal-basis and noise conventions impose no further hypotheses on this purely graph-theoretic result; no distance, recovery or circuit-level claim is added. No new prerequisite IDs are introduced.

EndpointCheck.lean successfully elaborated this exact expression as TwoEdgeErasureGraphProperties : Prop with the specific existing import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected. The prescribed shared-slot wrapper invoked Lean v4.36.0-rc2 with -j1 and a 180-second timeout started after slot acquisition; compiler exit was 0, with only propext, Classical.choice and Quot.sound reported. This validates the translated type, not a proof of the theorem. Existing compiled outputs were used without an upstream rebuild. Mathlib snapshot 048fffa1dbcd080d3058fab41d8c188168595c22 (Apache-2.0) supplies finite graph connectivity and reachability. This endpoint requires no external Mackey-diagram declaration. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem TwoEdgeErasureGraphProperties : let Vertex := Sum (Fin 2) (Fin 2 × Fin 3)
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let L : Vertex := Sum.inl 0
let R : Vertex := Sum.inl 1
let src : Edge → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
      if x = 0 then L
      else if x = 1 then Sum.inr (0, y)
      else Sum.inr (1, y)
  | Sum.inr (x, y) => Sum.inr (x, Fin.castSucc y)
let tgt : Edge → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
      if x = 0 then Sum.inr (0, y)
      else if x = 1 then Sum.inr (1, y)
      else R
  | Sum.inr (x, y) => Sum.inr (x, Fin.succ y)
let graph : Finset Edge → SimpleGraph Vertex := fun T =>
  SimpleGraph.fromRel (fun u v => ∃ e ∈ T, src e = u ∧ tgt e = v)
∀ S : Finset Edge, Finset.card S ≤ 2 →
  SimpleGraph.Connected (graph (Finset.univ \ S)) ∧
  ¬ SimpleGraph.Reachable (graph S) L R
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/TwoEdgeErasureGraphProperties.json), [proof](Proofs/TwoEdgeErasureGraphProperties.lean), [compilation evidence](evidence/TwoEdgeErasureGraphProperties-compile.json).

## WeightThreeLogicalSignOperator: A non-scalar weight-three logical sign operator on both endpoint codes

Main result; compiled and axiom-checked.

### Article

Theorem 3.9 proof, unnumbered explicit logical-operator witness — exact quotation from the matching article TeX:
“To see the distance is at most
three, apply the diagonal single-edge sign operator
$Z|x\rangle=\operatorname{sgn}(x)|x\rangle$ to all three top
horizontal edges. Their product acts by
$\operatorname{sgn}(g)$, since row holonomy is $g$. This is a
non-scalar logical operator for either code, of weight three.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.7, p. 7:
“An operator has support in an edge set $S$ if it is an arbitrary linear
operator on those tensor factors and identity on the other factors.
For an isometric encoding $V$, an operator is detectable when
$V^*OV$ is a scalar multiple of identity. The quantum distance is the
least size of a support of a nondetectable operator. Arbitrary unknown
one-edge noise means the linear span of all operators supported on any
one edge; its correction requires the Knill--Laflamme condition for all
pairs of such errors.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Theorem 3.9 proof, unnumbered explicit logical-operator witness; p. 8; matching TeX english/physical-construction.tex, line 284. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=8)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article endpoint: the explicit logical-sign witness in the proof of Theorem 3.9, “Both endpoint codes have quantum distance three,” PDF p. 8, matching english/physical-construction.tex lines 284–288. Source: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=8 . Read that original PDF page with PyMuPDF, together with its conventions on p. 2, patch and encoding definitions on pp. 5–7, and edge-support Definition 3.7 on p. 7. Read the matching local TeX definitions and selected paragraph. The original PDF was extracted directly from the cited Git revision into the temporary workspace; its SHA256 is 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. The matching physical-construction.tex SHA256 is 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280; its current bytes equal the frozen revision and evidence/english-freeze.json. The current PDF contains a later foundation appendix, so no equality between its bytes and the original frozen PDF is claimed.

Checked input.defectReport through its complete local counterpart source/status-and-corrections.md at repository HEAD 3e795560f6f8f48f5e6e447a7302380754f433e8; report SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It reports no statement defect or missing correction for this exact witness. Also read the distance section of research/construction/ENGLISH_REVIEW.md and research/formalization-route-notes.md: the review expressly confirms the top-edge sign product and its non-scalar logical action. The correlated-marginal correction concerns a different argument and does not change this witness. The article endpoint is retained; no portal substitution applies. Required local source counterparts were accessible; the GitHub URLs were not separately fetched, and no unresolved source-access or correction gap was found for this endpoint.

Fin 3 labels 0,1,2 represent the article's points 1,2,3. Equiv.Perm multiplication composes right to left, and a is (12) in the article's numbering. H is precisely {e,a}, the Young subgroup for ordered blocks {1,2},{3}. The logical input basis is all of S3; the mixed output basis is exactly H. E consists of the nine horizontal edges and four vertical edges of the actual patch. Horizontal labels retain their article indices; the Fin 2 index for internal columns shifts article columns 1,2 to 0,1. The function z is the actual potential configuration with left boundary g and right boundary identity. Its horizontal and vertical orientations match u_source * inverse(u_target). VG and VM are the exact normalized orbit sums with coefficients 1/216 and 1/72, including both restricted top potentials and all four unrestricted lower potentials in VM. All finite sums and the mixed-domain filter remain symbolic.

Finsupp C Complex is the complex vector space on every physical configuration, using the article's orthonormal group basis; since C is finite this represents the whole thirteen-edge Hilbert space. sign is the genuine permutation sign cast from integer units through Int into Complex. edgeZ f is the linear extension of |w> mapped to sign(w(f))|w>, hence the single-edge sign operator on f and identity on every other edge. Z is the composition of those three actual maps on h_(0,2), h_(1,2), h_(2,2). Its basis actions are definitions, not assumed hypotheses. The two universal eigenvector equalities state the claimed logical sign action on both encoded bases. The final two negated existentials explicitly state that neither logical action is scalar, on the entire logical input spaces by linear extension.

supported is Definition 3.7 expressed exactly in configuration-basis matrix coefficients: an arbitrary matrix A on the selected edge configurations, multiplied by the identity matrix on all complementary factors. In particular it requires diagonal coefficients to be independent of the complementary labels as well as requiring off-diagonal complementary coefficients to vanish. It does not restrict A to diagonal operators. The top set has cardinality three, supports Z, and every support of Z has cardinality at least three. These clauses give exact operator weight three, not merely an upper bound. Together with the explicit non-scalar logical action they translate only the selected witness. The lower bound on code distance, the correction theorem, and the proof's intermediate holonomy calculations are not additional translated conclusions. The existing prerequisite LocalChecksSpecifyExactlyTheEndpointCodes identifies these explicit encoding ranges with the local-check codes and supplies their isometry result; its statement is not assumed as an extra hypothesis or repeated here. No prerequisite IDs are added.

Applied the physical-scope conventions in input.request: this is a microscopic operator on the specified lattice with a logical action and an operator-support weight. It asserts no circuit-level fault distance, noise resilience, decoder correctness, or fault tolerance. Read the material owner clarification source/quantum-foundations-direction.md, SHA256 9c5a9d405e19c5655845ea43f214cd641fe4ad63ce412819b8583e1ba7425a5a: the revised paper explicitly states its adopted finite-dimensional quantum-mechanics postulates in the added foundation appendix, while leaving the original mathematical endpoints unchanged. This clarification is not an article defect and does not amend this witness; no separate owner-amendment request ID was supplied or invented. No Born-rule or channel theorem is needed for this linear-operator endpoint.

EndpointCheck.lean elaborated the exact returned type as the Prop-valued declaration WeightThreeLogicalSignOperator, using its internal ID, with only the existing compiled imports Mathlib.Basic.Complex.Basic, Mathlib.GroupTheory.Perm.Sign, Mathlib.GroupTheory.Perm.Fin and Mathlib.LinearAlgebra.Finsupp.LinearCombination. The one Lean check used the prescribed compile-with-slot.sh, the shared compile lock, Lean v4.36.0-rc2, -j1, and timeout --kill-after=8s 180s after slot acquisition. Exit code 0. The axiom audit lists only propext, Classical.choice and Quot.sound. No sorry, new axiom or native_decide was used, and no compiler timeout, memory failure, slot-wait expiry or upstream rebuild occurred. This is a statement elaboration check, not a proof of the proposition. Mathlib's installed revision was checked as 048fffa1dbcd080d3058fab41d8c188168595c22. Actual statement APIs include Equiv.Perm.sign, Finsupp.single, Finsupp.linearCombination, LinearMap.comp, Finset.filter and symbolic finite sums. No Physlib or Xiao theorem, nor a Kronecker-composition theorem, is needed or claimed used in this statement check. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem WeightThreeLogicalSignOperator : letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let Q := Fin 2 × Fin 3 → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : G → Finsupp C Complex := fun g =>
  (1 / 216 : Complex) •
    Finset.sum Finset.univ (fun q : Q => Finsupp.single (z g q) (1 : Complex))
let VM : M → Finsupp C Complex := fun h =>
  (1 / 72 : Complex) •
    Finset.sum mixedTuples (fun q => Finsupp.single (z (Subtype.val h) q) (1 : Complex))
let sign : G → Complex := fun g => ((Equiv.Perm.sign g : Int) : Complex)
let edgeZ : E → Module.End Complex (Finsupp C Complex) := fun f =>
  Finsupp.linearCombination Complex
    (fun w : C => sign (w f) • Finsupp.single w (1 : Complex))
let top : Finset E :=
  Finset.image (fun x : Fin 3 => (Sum.inl (x, 2) : E)) Finset.univ
let Z : Module.End Complex (Finsupp C Complex) :=
  LinearMap.comp (edgeZ (Sum.inl (0, 2)))
    (LinearMap.comp (edgeZ (Sum.inl (1, 2))) (edgeZ (Sum.inl (2, 2))))
let supported : Finset E → Module.End Complex (Finsupp C Complex) → Prop :=
  fun S O =>
    ∃ A : ({f : E // f ∈ S} → G) → ({f : E // f ∈ S} → G) → Complex,
      ∀ w w' : C,
        O (Finsupp.single w' (1 : Complex)) w =
          if ∀ f : E, f ∉ S → w f = w' f
          then A (fun f => w (Subtype.val f)) (fun f => w' (Subtype.val f))
          else 0
Finset.card top = 3 ∧
supported top Z ∧
(∀ S : Finset E, supported S Z → 3 ≤ Finset.card S) ∧
(∀ g : G, Z (VG g) = sign g • VG g) ∧
(∀ h : M, Z (VM h) = sign (Subtype.val h) • VM h) ∧
(¬ ∃ α : Complex, ∀ g : G, Z (VG g) = α • VG g) ∧
(¬ ∃ α : Complex, ∀ h : M, Z (VM h) = α • VM h)
```

Immediate internal dependencies: LocalChecksSpecifyExactlyTheEndpointCodes.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixKroneckerComposition (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/WeightThreeLogicalSignOperator.json), [proof](Proofs/WeightThreeLogicalSignOperator.lean), [compilation evidence](evidence/WeightThreeLogicalSignOperator-compile.json).

## QutritCosetReadoutIsUnitary: A qutrit implements the native coarse coset readout unitarily

Main result; compiled and axiom-checked.

### Article

Definition 3.11, distinct stated unitary-readout result — exact quotation from the matching article TeX:
“For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Definition 3.11, distinct stated unitary-readout result; p. 9; matching TeX english/physical-construction.tex, line 296. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=9)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article Definition 3.11, selected unitary coarse-readout endpoint, PDF p. 9: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=9 ; matching english/physical-construction.tex, lines 294–307, with the conventions in Definition 2.1 (english/diagram-maps.tex, lines 15–30). Read the local PDF page and matching TeX. Their SHA256 hashes match evidence/english-freeze.json, and the selected PDF and TeX do not differ from the cited article revision. Checked input.defectReport through its complete local counterpart source/status-and-corrections.md at repository HEAD 5838db5ec57250a8a710c5373972b48db0d59924, together with the relevant research/construction/CONSTRUCTION_REPORT.md and ENGLISH_REVIEW.md passages. No statement defect or missing correction is reported for this endpoint. The review's native-gate counting clarification concerns resource counts, not existence or unitarity of this readout; it was resolved before the frozen article, and no gate-count claim is introduced here. No required source was inaccessible. The article endpoint is retained; no portal replacement or material owner amendment applies.

Article permutation labels 1,2,3 become Fin 3 labels 0,1,2, with right-to-left Equiv.Perm multiplication. H is exactly the finite carrier {1,a} of the specified Young subgroup, R is exactly {1,b,c}, and rightCoset s is the image of H under h ↦ h*s. ZMod 3 is the additive cyclic qutrit label type, independently of R. labelsCosets says labels agree exactly on equal right cosets, so distinct cosets receive distinct labels. Existence records the article's choice of such a labeling, and the implementation conclusion holds for every such choice. No homomorphism property of f, normality of H, or group structure on R is assumed.

EuclideanSpace supplies the stated orthonormal group and joint data/qutrit bases. Q s is independently defined as the diagonal projector onto Hs. prepare embeds each data ket as |x,0>, and read t is computational-basis contraction of the qutrit against <t|. A complex-linear LinearIsometryEquiv expresses an actual unitary on the full eighteen-dimensional joint space; its basis action is exactly |x,z> ↦ |x,z+f(x)>. The final equality of linear maps says that initialization, this unitary, and measurement outcome f(s) have exactly Kraus operator Q_s, for every s in R and arbitrary data amplitudes. The expression translates only the selected endpoint, including its measurement implementation, not the subsequent corrected lattice branches or proof steps. Consistently with input.request, it adds no noise-resilience, decoder, encoded-distance, gate-count, or circuit-level fault-tolerance claim.

EndpointCheck.lean successfully elaborated this exact expression as QutritCosetReadoutIsUnitary : Prop using Mathlib.GroupTheory.Perm.Fin, Mathlib.Data.ZMod.Basic, Mathlib.Analysis.InnerProductSpace.PiL2 and Mathlib.LinearAlgebra.Matrix.ToLin. The prescribed shared-slot Lean v4.36.0-rc2 command with -j1 exited 0, with a 180-second compiler timeout placed after slot acquisition. The declaration's axiom audit reports only propext, Classical.choice and Quot.sound. Existing compiled outputs were used without rebuilding upstream. The Mathlib snapshot is 048fffa1dbcd080d3058fab41d8c188168595c22, licensed Apache-2.0; its permutation, modular-label, Euclidean-space and matrix infrastructure is actually used. No external Mackey-diagram declaration is needed for this endpoint. This validates the statement expression and local definitions, not a proof of the theorem. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem QutritCosetReadoutIsUnitary : let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let labelsCosets : (G → ZMod 3) → Prop := fun f =>
  ∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y
let Q : G → LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex G) (EuclideanSpace Complex G) := fun s =>
  Matrix.toEuclideanLin (fun x y : G =>
    if x = y ∧ x ∈ rightCoset s then (1 : Complex) else 0)
let prepare : LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex G) (EuclideanSpace Complex (G × ZMod 3)) :=
  Matrix.toEuclideanLin (fun (p : G × ZMod 3) (x : G) =>
    if p = (x, 0) then (1 : Complex) else 0)
let read : ZMod 3 → LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex (G × ZMod 3)) (EuclideanSpace Complex G) := fun t =>
  Matrix.toEuclideanLin (fun (x : G) (p : G × ZMod 3) =>
    if p = (x, t) then (1 : Complex) else 0)
(∃ f : G → ZMod 3, labelsCosets f) ∧
∀ f : G → ZMod 3, labelsCosets f →
  ∃ U : LinearIsometryEquiv (RingHom.id Complex)
      (EuclideanSpace Complex (G × ZMod 3))
      (EuclideanSpace Complex (G × ZMod 3)),
    (∀ (x : G) (z : ZMod 3),
      U (EuclideanSpace.single (x, z) (1 : Complex)) =
        EuclideanSpace.single (x, z + f x) (1 : Complex)) ∧
    (∀ s : G, s ∈ R →
      (read (f s)).comp (U.toLinearMap.comp prepare) = Q s)
```

Immediate internal dependencies: RightCosetPartitionAndPhasePreservingBranch.

Existing repository dependencies: none.

Immediate external dependencies: MathlibPiLpPermutationIsometry, MathlibEuclideanPermutationBasisAction (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/QutritCosetReadoutIsUnitary.json), [proof](Proofs/QutritCosetReadoutIsUnitary.lean), [compilation evidence](evidence/QutritCosetReadoutIsUnitary-compile.json).

## CoarseCosetReadoutPreservesPhase: Example 3.12: Coarse coset readout and the logical Kraus identities

Main result; compiled and axiom-checked.

### Article

Example 3.12 — exact quotation from the matching article TeX:
“The coset readout on $\alpha|b\rangle+\beta|ab\rangle$ records only
$Hb$: both terms produce the same qutrit state. It preserves their
relative phase. A full group-basis readout would record $b$ or $ab$
and destroy this coherence. The group has the disjoint right cosets
$H,Hb,Hc$, so $\sum_r K_r^*K_r=I_G$ and $K_rK_r^*=I_H$.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 3.12; p. 9; matching TeX english/physical-construction.tex, line 319. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=9)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article endpoint: Example 3.12, p. 9, Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=9 ; matching english/physical-construction.tex:319-326. Conventions are Definition 2.1, p. 2, and the qutrit readout in Definition 3.11, p. 9. Read the original PDF pages 2 and 9, recovered from that exact local Git revision with PyMuPDF, and the matching local TeX. PDF SHA256: 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. The physical-construction.tex SHA256 is 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280, and git diff confirms it is unchanged from the cited revision. Remote GitHub copies were not independently fetched; their pinned local source counterparts were accessible.

Checked input.defectReport through the complete local source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567, with repository HEAD 3e795560f6f8f48f5e6e447a7302380754f433e8. No statement defect or correction is reported for this exact example. Also inspected the relevant construction review, formalization route notes, source/quantum-foundations-direction.md and evidence/owner-quantum-foundations-extension.json. No missing correction affecting this endpoint was found. The article endpoint is retained; there is no portal substitution.

The material owner clarification explicitly adopts finite-dimensional quantum mechanics and records its inclusion in the revised PDF's foundation appendix. It expressly preserves the original mathematical endpoints, including this example. It is recorded as a clarification, not an article defect or an amendment of this statement. No amendment request ID for this endpoint was supplied or invented. Consistently with input.request, this is an ideal coherent readout and logical Kraus calculation; it asserts no microscopic lattice-branch identity, encoded distance, circuit-level fault distance, noise resilience or decoder correctness.

Fin 3 labels 0,1,2 represent the article points 1,2,3. Equiv.Perm multiplication composes right to left; a,b,c are the specified transpositions. H is exactly {1,a}, the actual Young subgroup for the ordered blocks {0,1},{2}; M indexes its orthonormal basis. R is precisely the three representatives {1,b,c}, rather than the two Mackey sectors. rightCoset r is the actual image of H under right multiplication by r. The covering and pairwise-disjointness assertions express the article's partition into H,Hb,Hc. J r sends |h> to |h*r>, and K r is its genuine complex Hilbert adjoint Matrix.conjTranspose, including coefficient conjugation. The last two conjuncts are exactly the sum of K_r-adjoint K_r equal to I_G and K_r K_r-adjoint equal to I_H for every r in R.

ZMod 3 supplies the additive qutrit label type without treating R as a group. labelsCosets requires equal labels exactly for equal right cosets. For every such labeling f, the independently defined matrix U f implements |x,z> mapped to |x,z+f(x)>. prepare initializes the qutrit to zero. The joint-output equality for arbitrary complex alpha and beta puts both b and a*b components at the same qutrit basis label f b, retaining their exact coefficients and hence relative phase. No normalization assumption is imposed on these homogeneous vector identities. Q r is the actual diagonal projector onto Hr; its action says that only outcome Hb survives on this input and that its data vector is unchanged. The separate unitarity theorem from Definition 3.11 is not restated.

D t is the full group-basis measurement branch |t><t|. density v is |v><v|, and fineReadout is the unread measurement channel summing D_t rho D_t-adjoint over every group element. Its explicit output on the selected superposition contains only the two diagonal terms. The additional implication for nonzero alpha and beta says this output differs from the original pure operator; zero-amplitude cases are correctly excluded from an assertion of lost coherence. The inequality b != a*b states that the fine readout distinguishes the two actual records. These are formulations of the selected endpoint's conclusions, not translations of individual proof steps. The contextual thirteen-edge encodings and corrected sequential branches are not conclusions or hypotheses of this one-register example.

EndpointCheck.lean elaborated the exact returned expression as CoarseCosetReadoutPreservesPhase : Prop, using its internal ID. Specific existing compiled imports were Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic, Mathlib.Data.ZMod.Basic and Mathlib.LinearAlgebra.Matrix.ConjTranspose. All Lean checks ran through the prescribed shared compile-with-slot.sh and lock, Lean v4.36.0-rc2 with -j1, and a 180-second timeout placed after slot acquisition. The final check exited 0 without warnings, and its axiom audit lists only propext, Classical.choice and Quot.sound. This verifies well-formedness of the statement and its defining objects, not a proof of Example 3.12. No memory failure, compiler timeout or slot-wait expiry occurred. Concrete finite sets, sums and matrix indices stayed symbolic; no upstream rebuild was performed.

Mathlib is pinned to 048fffa1dbcd080d3058fab41d8c188168595c22 under Apache-2.0. Actual statement APIs include Equiv.Perm, Equiv.swap, ZMod, Finset.image, Finset.biUnion, Finset.sum, Matrix.mulVec, Matrix.conjTranspose and matrix multiplication. No physicslib or external Mackey-diagram theorem is used or claimed used in this statement check. Existing dependencies QutritCosetReadoutIsUnitary and RefinementToTheDesiredInstrument remain unchanged; the concrete statement needs no new prerequisite ID or assumed operator identity. There were no rejection reasons in context.feedback. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem CoarseCosetReadoutPreservesPhase : letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let M := {h : G // h ∈ H}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let J : G → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * r then 1 else 0
let K : G → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
let ket : G → G → Complex := fun g x => if x = g then 1 else 0
let jointKet : (G × ZMod 3) → (G × ZMod 3) → Complex :=
  fun p q => if q = p then 1 else 0
let prepare : (G → Complex) → (G × ZMod 3) → Complex :=
  fun v p => v p.1 * (if p.2 = 0 then 1 else 0)
let labelsCosets : (G → ZMod 3) → Prop := fun f =>
  ∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y
let U : (G → ZMod 3) → Matrix (G × ZMod 3) (G × ZMod 3) Complex :=
  fun f p q => if p = (q.1, q.2 + f q.1) then 1 else 0
let Q : G → Matrix G G Complex := fun r x y =>
  if x = y ∧ x ∈ rightCoset r then 1 else 0
let D : G → Matrix G G Complex := fun t x y =>
  if x = t ∧ y = t then 1 else 0
let density : (G → Complex) → Matrix G G Complex :=
  fun v x y => v x * star (v y)
let fineReadout : Matrix G G Complex → Matrix G G Complex := fun ρ =>
  Finset.sum Finset.univ (fun t : G => D t * ρ * Matrix.conjTranspose (D t))
Finset.biUnion R rightCoset = Finset.univ ∧
(∀ r : G, r ∈ R → ∀ s : G, s ∈ R → r ≠ s →
  Disjoint (rightCoset r) (rightCoset s)) ∧
b ≠ a * b ∧
(∀ f : G → ZMod 3, labelsCosets f →
  f b = f (a * b) ∧
  ∀ α β : Complex,
    let ψ := α • ket b + β • ket (a * b)
    Matrix.mulVec (U f) (prepare ψ) =
      α • jointKet (b, f b) + β • jointKet (a * b, f b)) ∧
(∀ α β : Complex,
  let ψ := α • ket b + β • ket (a * b)
  (∀ r : G, r ∈ R → Matrix.mulVec (Q r) ψ = if r = b then ψ else 0) ∧
  fineReadout (density ψ) =
    (α * star α) • density (ket b) + (β * star β) • density (ket (a * b)) ∧
  (α ≠ 0 → β ≠ 0 → fineReadout (density ψ) ≠ density ψ)) ∧
Finset.sum R (fun r => Matrix.conjTranspose (K r) * K r) =
  (1 : Matrix G G Complex) ∧
(∀ r : G, r ∈ R → K r * Matrix.conjTranspose (K r) =
  (1 : Matrix M M Complex))
```

Immediate internal dependencies: QutritCosetReadoutIsUnitary, RefinementToTheDesiredInstrument.

Existing repository dependencies: none.

Immediate external dependencies: MathlibEuclideanPermutationBasisAction (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/CoarseCosetReadoutPreservesPhase.json), [proof](Proofs/CoarseCosetReadoutPreservesPhase.lean), [compilation evidence](evidence/CoarseCosetReadoutPreservesPhase-compile.json).

## ExactFullLatticeBranchIdentity: Theorem 3.13: Exact full-lattice branch identity

Main result; compiled and axiom-checked.

### Article

Theorem 3.13 — exact quotation from the matching article TeX:
“\label{thm:branch13}
For every $s_1,s_2,r\in\mathcal R$,
\begin{equation}
 B_{s_1,s_2,r}V_G=\frac13 V_M K_r.
 \label{eq:branch13}
\end{equation}
Thus the two internal coarse records are uniform over nine
possibilities and independent of the retained qubit. Summing over
those records implements exactly the logical instrument
$\rho\mapsto K_r\rho K_r^*$, encoded by $V_M$.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Theorem 3.13; p. 9; matching TeX english/physical-construction.tex, line 327. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=9)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Theorem 3.13, Exact full-lattice branch identity, page 9 of Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), equation (8), including its uniform-record and summed-instrument conclusions. Source: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=9 . The matching original english/physical-construction.tex contains thm:branch13 at lines 327 onward. Read the pinned original PDF pages 2, 6, 7 and 9 and matching TeX, including Definitions 2.1, 3.1, 3.3 and 3.11 and the physical left/right multiplication conventions. The original sources were obtained read-only from the local repository at the cited commit, rather than by fetching the GitHub URLs. Original PDF SHA256: 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. Original physical-construction.tex SHA256: 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280. These match evidence/english-freeze.json. The later quantum-foundations appendix does not amend this original mathematical endpoint.

Checked input.defectReport through the complete local source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567, at observed repository HEAD 3e795560f6f8f48f5e6e447a7302380754f433e8. It gives no statement defect or correction for Theorem 3.13. Also read the applicable sequential-branch section of research/construction/ENGLISH_REVIEW.md, which confirms the statement and normalization, and research/formalization-route-notes.md, research/diagram-adjoint-conventions.md and source/quantum-foundations-direction.md. The abstract-versus-counted failed-verifier qualification does not concern this sequential branch identity. No required source was inaccessible and no missing correction was found. The article endpoint is retained; item.portal is null, so no Alphabeta portal substitution applies.

The returned type specifies the actual finite-dimensional physical operators in the orthonormal configuration basis. G is Equiv.Perm (Fin 3), whose multiplication composes right to left. The swaps of 0/1, 1/2 and 0/2 implement the printed a=(12), b=(23), c=(13). H={1,a}; representatives={1,b,c}; R and M are respectively its representative subtype and the subtype of H. All three records are universally quantified over R. rightCoset r is exactly H*r; there is no quotient-group multiplication assumption.

Edge is the disjoint sum of the nine horizontal edges and four vertical edges. Horizontal indices retain the printed x,y in Fin 3. Vertical and potential Fin 2 column indices 0 and 1 represent the printed physical columns 1 and 2. Configuration therefore includes all 6^13 physical basis configurations, and Potential includes all six vertex potentials. The explicit z formulas retain the common left boundary potential g, right boundary identity, oriented edge labels u_source*u_target inverse, and vertical orientation. VG has the exact coefficient 1/216 and sums all G^6 tuples. VM has coefficient 1/72, logical h in H, both top potentials in H and the four unrestricted lower potentials. The filtered finite domain remains symbolic. These are the article's concrete encodings, rather than arbitrary maps assumed to satisfy branch identities.

J sends |h> to |h*r>; K is its complex conjugate transpose in the orthonormal group bases. Q is the actual diagonal right-coset projector on the indicated top horizontal edge. vertexAction and W give the entire top gauge-vertex permutation: incoming horizontal and vertical labels are right-multiplied by s inverse and the outgoing horizontal label is left-multiplied by s. In particular, the vertical action at the top vertex is included. W 0 denotes printed W_1 and W 1 denotes printed W_2. boundaryAction and T right-multiply all three rightmost horizontal labels by r inverse, leaving other labels fixed. All matrices have output index first and input index second. B is precisely the six-factor product T Q W_2 Q W_1 Q in the printed order, so the rightmost Q acts first. No measurement outcome is normalized separately.

The first conjunct is the full operator identity B*VG=(1/3) times VM*K for every record triple; it retains arbitrary complex superpositions and phases. The second conjunct expresses exactly the stated instrument consequences. branchOutcome is the physical branch on VG*rho*VG adjoint. encodedOutcome is VM*(K*rho*K adjoint)*VM adjoint. Every internal pair has one ninth of the same encoded outcome, and summing over the two three-element record sets gives the entire encoded logical outcome for each retained record r. The one-ninth matrix identity states both equal record probabilities and a common conditional retained state whenever that outcome has nonzero probability; it does not divide by a possibly zero probability. Quantifying arbitrary input matrices expresses equality of linear superoperators, whose restriction to positive trace-one matrices is the article's density-state interpretation. No positivity or normalization assumption is needed for these algebraic operator identities. All adjoints use Matrix.conjTranspose, including complex conjugation, and no oriented diagram dual is substituted for an adjoint. Only endpoint statements and their defining conventions are translated: no tuple-bijection proof steps, orbit-count lemmas, or worked-example assertions are appended.

Applied the owner conventions in input.request: this is an ideal, exactly specified microscopic Kraus branch and its encoded logical instrument. It asserts no circuit-level fault tolerance, noise resilience or decoder correctness. Physical Kraus/Born interpretation is adopted as described in source/quantum-foundations-direction.md; it is not introduced as a new Lean axiom. This is a material scope clarification, not a defect attributed to the article or a mathematical owner amendment. No separate amendment request ID was supplied or invented.

EndpointCheck.lean successfully elaborated the exact returned expression as the proposition ExactFullLatticeBranchIdentity, using the internal prerequisite ID as its declaration name. This validates statement elaboration, not a proof of Theorem 3.13; value is null. The check used bash compile-with-slot.sh with the prescribed /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, Lean v4.36.0-rc2, -j1 and timeout --kill-after=8s 180s starting after slot acquisition. It exited 0 without warnings. The proposition-expression axiom audit reported only propext, Classical.choice and Quot.sound. No memory failure, compiler timeout, slot-wait expiry, sorry, new axiom or native_decide occurred. All configuration domains, finite sums, matrix products and the mixed-tuple filter remained symbolic; the full 6^13 configuration set was not enumerated. Specific imports were Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic and Mathlib.LinearAlgebra.Matrix.ConjTranspose, using existing build outputs without rebuilding upstream. The checked Mathlib pin is 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. Actual APIs include Equiv.Perm, Equiv.swap, Finset.image, Finset.filter, Finset.sum, Fin.castSucc, Fin.succ, Matrix.conjTranspose, matrix multiplication and scalar multiplication. No external Mackey or Physlib theorem is used or claimed as a proof supplier in this statement-only check. Existing planned prerequisites remain unchanged and no new prerequisite IDs or helper-correctness hypotheses are introduced. context.feedback contains no rejection reasons. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem ExactFullLatticeBranchIdentity : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let M := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Operator := Matrix Configuration Configuration Complex
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if out = z g q then 1 else 0)
let VM : Matrix Configuration M Complex := fun out h =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if out = z (Subtype.val h) q then 1 else 0)
let J : R → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * Subtype.val r then 1 else 0
let K : R → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
let Q : G → Fin 3 → Operator := fun s j out inp =>
  if out = inp ∧ inp (Sum.inl (j, 2)) ∈ rightCoset s then 1 else 0
let vertexAction : Fin 2 → G → Configuration → Configuration :=
  fun j s cfg edge =>
    match edge with
    | Sum.inl (x, y) =>
      if (x, y) = (Fin.castSucc j, 2) then cfg edge * s⁻¹
      else if (x, y) = (Fin.succ j, 2) then s * cfg edge
      else cfg edge
    | Sum.inr (x, y) =>
      if (x, y) = (j, 1) then cfg edge * s⁻¹ else cfg edge
let W : Fin 2 → G → Operator := fun j s out inp =>
  if out = vertexAction j s inp then 1 else 0
let boundaryAction : G → Configuration → Configuration := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let B : R → R → R → Operator := fun s₁ s₂ r =>
  T (Subtype.val r) * Q (Subtype.val r) 2 *
    W 1 (Subtype.val s₂) * Q (Subtype.val s₂) 1 *
    W 0 (Subtype.val s₁) * Q (Subtype.val s₁) 0
let encodedOutcome : R → Matrix G G Complex → Operator := fun r ρ =>
  VM * (K r * ρ * Matrix.conjTranspose (K r)) * Matrix.conjTranspose VM
let branchOutcome : R → R → R → Matrix G G Complex → Operator :=
  fun s₁ s₂ r ρ =>
    B s₁ s₂ r * (VG * ρ * Matrix.conjTranspose VG) *
      Matrix.conjTranspose (B s₁ s₂ r)
(∀ s₁ s₂ r : R, B s₁ s₂ r * VG = (1 / 3 : Complex) • (VM * K r)) ∧
(∀ (r : R) (ρ : Matrix G G Complex),
  (∀ s₁ s₂ : R, branchOutcome s₁ s₂ r ρ =
    (1 / 9 : Complex) • encodedOutcome r ρ) ∧
  Finset.sum Finset.univ (fun s₁ : R =>
    Finset.sum Finset.univ (fun s₂ : R => branchOutcome s₁ s₂ r ρ)) =
      encodedOutcome r ρ)
```

Immediate internal dependencies: FixedRecordSelectedTupleBijection, RightBoundaryTranslationOfPotentials, LocalChecksSpecifyExactlyTheEndpointCodes, RefinementToTheDesiredInstrument.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixAdjointProduct, MathlibReferenceTensorComposition, MathlibReferenceTensorScalar (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ExactFullLatticeBranchIdentity.json), [proof](Proofs/ExactFullLatticeBranchIdentity.lean), [compilation evidence](evidence/ExactFullLatticeBranchIdentity-compile.json).

## SequentialMicroscopicWorkedBranch: Example 3.14: A fully worked sequential microscopic branch

Main result; compiled and axiom-checked.

### Article

Example 3.14 — exact quotation from the matching article TeX:
“Start with the microscopic configuration $g=b$, $q=e^6$. Its top
row is $(b,e,e)$. The first record $s_1=b$ changes that row to
$(e,b,e)$; the second record $s_2=b$ changes it to $(e,e,b)$.
The last record is $r=b$, and $T(b)$ makes the top row $(e,e,e)$.
Its final logical value is $e$, its top potentials are both $e$,
and the four lower potentials are $b$. For the encoded unknown
state $V_G(\alpha|b\rangle+\beta|ab\rangle)$, each internal record
pair has probability $1/9$ and its normalized output is
$V_M(\alpha|e\rangle+\beta|a\rangle)$.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 3.14; p. 9; matching TeX english/physical-construction.tex, line 339. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=9)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article endpoint: Example 3.14, p. 9, Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=9 ; matching english/physical-construction.tex:339-348. Read the original PDF pages 2, 6, 7 and 9, recovered read-only from that exact local Git revision, and the matching local TeX definitions and selected example. PDF SHA256: 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. TeX SHA256: 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280; its current local bytes match the pinned revision. The remote GitHub URLs were not independently fetched; their pinned local source counterparts were accessible.

Checked the entire local counterpart of input.defectReport, source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567, at observed repository HEAD 3e795560f6f8f48f5e6e447a7302380754f433e8. Also read the applicable construction review, formalization route notes, source/quantum-foundations-direction.md and evidence/owner-quantum-foundations-extension.json. The construction review explicitly confirms this worked example. No statement defect or missing correction is reported for this exact result. The article endpoint is retained, with no portal substitution.

Applied input.request's physical-scope conventions. This example asserts an ideal microscopic configuration calculation and the exactly encoded sequential branch on an unknown qubit. It does not assert circuit-level fault tolerance, encoded-distance bounds, noise resilience or decoder correctness. The material owner clarification explicitly adopts finite-dimensional quantum mechanics and Born/Kraus measurement semantics, now described in the foundation appendix, while preserving the original mathematical endpoints. This is recorded as a clarification, not an article defect or a mathematical owner amendment. No amendment request ID for Example 3.14 was supplied or invented.

G is the actual permutation group on Fin 3, with right-to-left composition. Point indices 0,1,2 represent article labels 1,2,3; a,b,c are respectively (12),(23),(13). H={1,a} is the actual Young subgroup and representatives={1,b,c} are the three right-coset representatives. rightCoset r is H*r, not a double coset or a quotient-group operation. M is the subtype of H. The disjoint-sum edge type contains all nine horizontal and four vertical edges. Horizontal indices retain the article coordinates; internal-potential and vertical column indices 0,1 represent article columns 1,2. Adjacent vertical heights are selected by Fin.castSucc and Fin.succ, without wraparound. z uses exactly the fixed left boundary potential g, right boundary identity and oriented product u_source*u_target inverse.

VG and VM are the concrete orthonormal-basis encodings with coefficients 1/216 and 1/72. The mixed-tuple filter restricts exactly the two top potentials to H; the four lower potentials range freely over G. Q is the actual right-coset projector on a top horizontal edge. vertexAction includes both incoming right-inverse actions, including the vertical edge, and the outgoing left action. W 0 and W 1 denote the article's W_1 and W_2. boundaryAction right-multiplies all three rightmost horizontal labels by r inverse, fixing the other ten edges. B has the exact printed order T Q W_2 Q W_1 Q; matrices have output index first.

The first conjuncts retain all explicitly stated top rows for the fixed initial g=b, q=e^6 and records s1=s2=r=b. The equality final=z 1 finalPotentials expresses the final logical value e, both top potentials e and all four lower potentials b. The basis-vector branch equality ensures that the actual measured-and-corrected branch, including its projectors, sends the specified initial microscopic configuration to this final one with coefficient one. These are conclusions explicitly described by the selected worked example, not separately translated steps from the adjacent theorem proof.

For the encoded unknown state, alpha and beta are arbitrary complex amplitudes of a unit qubit, made explicit by normSq alpha + normSq beta = 1. This is the state-normalization convention needed for the stated numerical probability and normalized output, not a defect correction; zero individual amplitudes are allowed and no phase restriction is imposed. Every internal record pair in the specified three-element representative set is quantified. The retained record is b. probability is the full physical Born squared norm, the sum of Complex.normSq over the orthonormal configuration basis. The conclusion gives probability 1/9 and the actual normalized branch vector, divided by the positive square root of its probability, equal to VM(alpha|e>+beta|a>). Thus the coefficients and relative phase are retained exactly. The state is the full microscopic encoding, not an arbitrary map assumed to satisfy the desired identity. No surrounding general branch theorem or tuple-bijection proof is appended.

EndpointCheck.lean successfully elaborated the exact returned expression as SequentialMicroscopicWorkedBranch : Prop, using its internal ID. Its expression axiom audit lists only propext, Classical.choice and Quot.sound. This verifies statement well-formedness, not a proof of Example 3.14; value is null. The sole Lean check ran through the required compile-with-slot.sh and /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, with Lean v4.36.0-rc2, -j1 and timeout --kill-after=8s 180s after slot acquisition; it exited 0 without warnings. No memory failure, compiler timeout or slot-wait expiry occurred. Specific imports were Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic, Mathlib.LinearAlgebra.Matrix.ConjTranspose and Mathlib.Analysis.Real.Sqrt. Finite sums, configuration indices and the mixed-tuple filter remained symbolic. Existing build outputs were used without rebuilding upstream.

The checked Mathlib pin is 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. Actual statement APIs include Equiv.Perm, Equiv.swap, Finset.image, Finset.filter, Finset.sum, Matrix.mulVec, matrix multiplication, Complex.normSq and Real.sqrt. No external Mackey-diagram or physicslib declaration is needed or claimed used in this statement-only check. Existing planned dependencies ExactFullLatticeBranchIdentity and TopVertexPotentialUpdate are unchanged; this translation introduces no new prerequisite IDs or assumed helper identities. context.feedback contains no rejection reasons. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem SequentialMicroscopicWorkedBranch : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let M := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Operator := Matrix Configuration Configuration Complex
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if out = z g q then 1 else 0)
let VM : Matrix Configuration M Complex := fun out h =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if out = z (Subtype.val h) q then 1 else 0)
let Q : G → Fin 3 → Operator := fun s j out inp =>
  if out = inp ∧ inp (Sum.inl (j, 2)) ∈ rightCoset s then 1 else 0
let vertexAction : Fin 2 → G → Configuration → Configuration :=
  fun j s cfg edge =>
    match edge with
    | Sum.inl (x, y) =>
      if (x, y) = (Fin.castSucc j, 2) then cfg edge * s⁻¹
      else if (x, y) = (Fin.succ j, 2) then s * cfg edge
      else cfg edge
    | Sum.inr (x, y) =>
      if (x, y) = (j, 1) then cfg edge * s⁻¹ else cfg edge
let W : Fin 2 → G → Operator := fun j s out inp =>
  if out = vertexAction j s inp then 1 else 0
let boundaryAction : G → Configuration → Configuration := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let B : G → G → G → Operator := fun s₁ s₂ r =>
  T r * Q r 2 * W 1 s₂ * Q s₂ 1 * W 0 s₁ * Q s₁ 0
let ketG : G → G → Complex := fun g x => if x = g then 1 else 0
let ketC : Configuration → Configuration → Complex :=
  fun cfg out => if out = cfg then 1 else 0
let topRow : Configuration → Fin 3 → G := fun cfg j => cfg (Sum.inl (j, 2))
let initial : Configuration := z b (fun _ => 1)
let afterFirst := vertexAction 0 b initial
let afterSecond := vertexAction 1 b afterFirst
let final := boundaryAction b afterSecond
let finalPotentials : Potential := fun v => if v.2 = 2 then 1 else b
let probability : (Configuration → Complex) → Real := fun v =>
  Finset.sum Finset.univ (fun out => Complex.normSq (v out))
topRow initial = (fun j => if j = 0 then b else 1) ∧
topRow afterFirst = (fun j => if j = 1 then b else 1) ∧
topRow afterSecond = (fun j => if j = 2 then b else 1) ∧
topRow final = (fun _ => 1) ∧
final = z 1 finalPotentials ∧
Matrix.mulVec (B b b b) (ketC initial) = ketC final ∧
(∀ α β : Complex, Complex.normSq α + Complex.normSq β = 1 →
  ∀ s₁ : G, s₁ ∈ representatives → ∀ s₂ : G, s₂ ∈ representatives →
    let input := Matrix.mulVec VG (α • ketG b + β • ketG (a * b))
    let output := Matrix.mulVec VM
      (fun h : M => α * (if Subtype.val h = 1 then 1 else 0) +
        β * (if Subtype.val h = a then 1 else 0))
    let branch := Matrix.mulVec (B s₁ s₂ b) input
    probability branch = (1 / 9 : Real) ∧
    (↑(Real.sqrt (probability branch)) : Complex)⁻¹ • branch = output)
```

Immediate internal dependencies: ExactFullLatticeBranchIdentity, TopVertexPotentialUpdate, LocalChecksSpecifyExactlyTheEndpointCodes.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/SequentialMicroscopicWorkedBranch.json), [proof](Proofs/SequentialMicroscopicWorkedBranch.lean), [compilation evidence](evidence/SequentialMicroscopicWorkedBranch-compile.json).

## RightBoundaryTranslationOfPotentials: The right-boundary correction translates all potentials on the right

Main result; compiled and axiom-checked.

### Article

Theorem 3.13 proof, unnumbered boundary-translation identity — exact quotation from the matching article TeX:
“The first two corrected top labels are in $H$, since their
measured current labels lie in $Hs_1,Hs_2$ respectively and are
right-multiplied by $s_1^{-1},s_2^{-1}$. Full vertex transformations
preserve row holonomy. Hence the final top label lies in $Hr$ if
and only if $g\in Hr$. Before $T(r)$, the two top potentials
therefore belong to $Hg$. Directly from
\eqref{eq:potential-labels13}, applying $T(r)$ changes the potential
description to
\[
 g'=gr^{-1},\qquad q'_v=q_vr^{-1}\quad\hbox{for every internal }v.
\]
All internal edge products and the leftmost horizontal products
are unchanged, while the three rightmost horizontal labels are
right-multiplied by $r^{-1}$, as required. Thus $g'\in H$, both
top potentials are in $H$, and all lower potentials are in $G$.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Theorem 3.13 proof, unnumbered boundary-translation identity; p. 9; matching TeX english/physical-construction.tex, line 351. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: eq:potential-labels13 = equation (1) (p. 6); sec:diagram-bridge = Section 2 (pp. 2–5).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=9)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article endpoint: Theorem 3.13 proof, unnumbered right-boundary translation identity, PDF p. 9, with Definition 3.1, equation (1), and Definition 3.11: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=9 ; matching english/physical-construction.tex, lines 351–365. Read the local PDF page and matching TeX, including the potential and boundary-action definitions. The PDF and TeX hashes match evidence/english-freeze.json and neither file differs from the cited revision. Checked the complete local counterpart of input.defectReport, source/status-and-corrections.md, at repository HEAD 5838db5ec57250a8a710c5373972b48db0d59924, together with the relevant construction review and formalization-route notes. No statement defect or correction is reported for this exact endpoint. No inaccessible required source or missing correction remains. Retain the article endpoint; no portal substitution or material owner amendment applies.

G is the actual S3 with right-to-left permutation composition; Fin 3 point labels 0,1,2 represent article labels 1,2,3. H is exactly {e,(12)} and R is exactly {e,(23),(13)}. coset s is the actual right coset Hs, written as the membership condition x*s⁻¹ in H, without treating R as a group. Q contains all six internal G-valued potentials. Its first coordinate 0,1 represents article internal columns 1,2; its row coordinate remains 0,1,2. C contains the nine horizontal and four vertical labels; horizontal coordinates keep their article values and vertical column indices are shifted by one. Fin.castSucc and Fin.succ select adjacent rows without wraparound. z uses the fixed left potential g and right potential e in the exact noncommutative order of equation (1). T right-multiplies precisely the three rightmost horizontal labels by r⁻¹ and fixes every other label, as does the product of R gates in Definition 3.11.

Here q denotes the current potentials immediately before T, after the two vertex corrections. The unconditional configuration identity and component equalities retain g'=g*r⁻¹ and q'_v=q_v*r⁻¹ at every internal vertex, unchanged leftmost and internal horizontal products, unchanged vertical products, and the three changed rightmost labels. Under the two corrected top-edge membership hypotheses stated in the source, the remaining clauses retain both pretranslation top potentials in Hg and the equivalence between the final top label lying in Hr and g lying in Hr. For the selected final coset, they conclude g' in H and both translated top potentials in H. All four lower potentials remain arbitrary elements of G by the type Q; no lower membership restriction is imposed. The earlier measurements and vertex-correction proof steps are not translated as additional endpoints, and their records s1,s2 are unnecessary parameters for this action on the current tuple. Only the selected configuration-level endpoint is asserted; the surrounding encoded amplitudes, Kraus identity, bijection proof and fault claims are not added. This preserves input.request's physical-scope conventions without changing the article statement.

EndpointCheck.lean successfully elaborated this exact expression as RightBoundaryTranslationOfPotentials : Prop using Mathlib.GroupTheory.Perm.Basic and Mathlib.Data.Set.Insert. The prescribed shared-slot Lean v4.36.0-rc2 command exited 0, with the 180-second compiler timeout inside the acquired slot. Its axiom audit lists only propext, Classical.choice and Quot.sound. Existing compiled outputs were used without rebuilding upstream. This verifies the statement expression, not a proof of the theorem. Mathlib snapshot 048fffa1dbcd080d3058fab41d8c188168595c22 supplies the permutation and set infrastructure under Apache-2.0; no external Mackey-diagram declaration is needed for this endpoint. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem RightBoundaryTranslationOfPotentials : let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Set G := {1, a}
let R : Set G := {1, b, c}
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let coset : G → Set G := fun s => {x | x * s⁻¹ ∈ H}
let z : G → Q → C := fun g q =>
  (fun p =>
    if p.1 = 0 then g * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
let T : G → C → C := fun r cfg =>
  (fun p => if p.1 = 2 then cfg.1 p * r⁻¹ else cfg.1 p,
   cfg.2)
∀ (g : G) (q : Q) (r : G), r ∈ R →
  let g' := g * r⁻¹
  let q' : Q := fun v => q v * r⁻¹
  z g' q' = T r (z g q) ∧
  (∀ y : Fin 3,
    (z g' q').1 (0, y) = (z g q).1 (0, y) ∧
    (z g' q').1 (1, y) = (z g q).1 (1, y) ∧
    (z g' q').1 (2, y) = (z g q).1 (2, y) * r⁻¹) ∧
  (∀ p : Fin 2 × Fin 2, (z g' q').2 p = (z g q).2 p) ∧
  ((z g q).1 (0, 2) ∈ H → (z g q).1 (1, 2) ∈ H →
    (∀ x : Fin 2, q (x, 2) ∈ coset g) ∧
    ((z g q).1 (2, 2) ∈ coset r ↔ g ∈ coset r) ∧
    (g ∈ coset r → g' ∈ H ∧ ∀ x : Fin 2, q' (x, 2) ∈ H))
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RightBoundaryTranslationOfPotentials.json), [proof](Proofs/RightBoundaryTranslationOfPotentials.lean), [compilation evidence](evidence/RightBoundaryTranslationOfPotentials-compile.json).

## FixedRecordSelectedTupleBijection: The fixed-record selected input tuples are in bijection with the output orbit

Main result; compiled and axiom-checked.

### Article

Theorem 3.13 proof, unnumbered explicit tuple-bijection result — exact quotation from the matching article TeX:
“For completeness, the tuple correspondence is bijective. Fix
$h\in H$ and any output tuple $p$ in $H^2\times G^4$, and fix
$s_1,s_2,r$. Set $g=hr$, set the original top potentials to
\[
 q_{1,2}=s_1^{-1}p_{1,2}r,\qquad
 q_{2,2}=s_2^{-1}p_{2,2}r,
\]
and set every lower original potential to $q_v=p_vr$.
The original first top label is
$hr(s_1^{-1}p_{1,2}r)^{-1}=h p_{1,2}^{-1}s_1\in Hs_1$.
After the first correction the middle top label is
$p_{1,2}r(s_2^{-1}p_{2,2}r)^{-1}
=p_{1,2}p_{2,2}^{-1}s_2\in Hs_2$.
After the second it is followed by the last top label
$p_{2,2}r\in Hr$. The final translation gives exactly $z(h,p)$.
Inverting the stated potential updates proves uniqueness. Thus,
for $g\in Hr$, each branch takes a uniform input sub-sum of
$5184$ configurations with amplitude $1/216$ onto the entire
normalized output orbit with amplitude $1/72$. The ratio is $1/3$.
For $g\notin Hr$ it is zero.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Theorem 3.13 proof, unnumbered explicit tuple-bijection result; pp. 9–10; matching TeX english/physical-construction.tex, line 367. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=9)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article endpoint: Theorem 3.13 proof, unnumbered fixed-record tuple-bijection result, PDF pp. 9–10, with Definitions 2.1, 3.1, 3.3 and 3.11. Source: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=9 ; matching english/physical-construction.tex, lines 367–391. Read the PDF pages using PyMuPDF and the matching TeX locally. The PDF and TeX SHA256 hashes match evidence/english-freeze.json, and neither file differs from the cited article revision. Checked input.defectReport through its complete local counterpart source/status-and-corrections.md at repository HEAD 5838db5ec57250a8a710c5373972b48db0d59924, and the applicable research/construction/ENGLISH_REVIEW.md section and research/formalization-route-notes.md. No statement defect or missing correction is reported for this exact endpoint; the construction review explicitly confirms the inverse tuple construction and normalization. No required source was inaccessible. Retain the article endpoint; no portal substitution or material owner amendment applies.

G is the actual S3 with right-to-left permutation multiplication. Fin 3 labels 0,1,2 represent the article's permutation labels 1,2,3. H is exactly {e,(12)}, R is exactly {e,(23),(13)}, and coset s is the actual right coset Hs, defined by right multiplication of H. No group structure on R or normality of H is assumed. Q contains all six internal potentials. Its internal column coordinate 0,1 denotes article columns 1,2; its row coordinate retains 0,1,2. C contains precisely the nine horizontal and four vertical edge labels. Horizontal coordinates retain the article indices; vertical column indices are shifted by one. Fin.castSucc and Fin.succ select adjacent indices without wraparound. z is exactly the potential-label assignment with left potential g and right potential e.

W j s is the full top-vertex action at article column j+1: incoming horizontal and vertical edges are right-multiplied by s inverse, and the outgoing horizontal edge is left-multiplied by s. T right-multiplies all three rightmost horizontal edges by r inverse and fixes every other edge. selected g tests the three current top labels at their actual sequential measurement times. Thus branchConfiguration is the independently defined physical permutation of a selected configuration, including the vertical actions. forward is its explicit final potential map: s1*q at the first top vertex, s2*q at the second, unchanged lower potentials, followed everywhere by right multiplication by r inverse. These local constructions record the definitions needed to state the endpoint, not additional proof-step claims.

For every fixed s1,s2,r in R and every g in Hr, Set.BijOn asserts that this specific forward map takes the selected input tuples bijectively onto all output tuples with both top potentials in H and all four lower potentials unrestricted in G. The output logical value is h=g*r inverse, which lies in H because g lies in Hr; this is equivalent to the article's parameterization g=hr with h in H. The configuration equality identifies the actual physical output with z(h,forward q). The cardinality clauses retain 5184 selected tuples, 5184 distinct input configurations, and the entire 5184-configuration output orbit. EuclideanSpace Complex C gives the physical configurations their standard orthonormal ket basis. branchVector is the physically transformed selected input sub-sum with coefficient 1/216; outputVector is the complete output orbit sum with coefficient 1/72. Its norm is one, and the vector equality states the exact amplitude ratio 1/3. Outside Hr the selected set is empty and the branch vector is zero. All sums and filters remain symbolic; the enormous full configuration basis is never enumerated. The inverse-construction calculations and subsequent proof by linearity are not translated as separate claims. The endpoint introduces no new prerequisite IDs and, consistently with input.request, asserts no noise resilience, decoder correctness or circuit-level fault tolerance.

EndpointCheck.lean successfully elaborated this exact type as FixedRecordSelectedTupleBijection : Prop, importing Mathlib.GroupTheory.Perm.Finite, Mathlib.Analysis.InnerProductSpace.PiL2, Mathlib.Data.Finset.Image and Mathlib.Data.Set.Function. The prescribed shared compilation-slot wrapper ran Lean v4.36.0-rc2 with -j1 and a 180-second timeout after slot acquisition; it exited 0 without warnings. The declaration audit lists only propext, Classical.choice and Quot.sound. Existing compiled outputs were used without rebuilding upstream. This validates the statement expression and its local definitions, not a proof of the theorem. The actual Mathlib checkout was verified at 048fffa1dbcd080d3058fab41d8c188168595c22; its permutation, finite-set, Euclidean-space and bijection infrastructure is used under Apache-2.0. No external Mackey-diagram declaration is needed for this configuration-level endpoint. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem FixedRecordSelectedTupleBijection : let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let coset : G → Finset G := fun s => H.image (fun h => h * s)
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let z : G → Q → C := fun g q =>
  (fun v =>
    if v.1 = 0 then g * (q (0, v.2))⁻¹
    else if v.1 = 1 then q (0, v.2) * (q (1, v.2))⁻¹
    else q (1, v.2),
   fun v => q (v.1, Fin.castSucc v.2) * (q (v.1, Fin.succ v.2))⁻¹)
let W : Fin 2 → G → C → C := fun j s cfg =>
  (fun v =>
    if v = (Fin.castSucc j, 2) then cfg.1 v * s⁻¹
    else if v = (Fin.succ j, 2) then s * cfg.1 v
    else cfg.1 v,
   fun v => if v = (j, 1) then cfg.2 v * s⁻¹ else cfg.2 v)
let T : G → C → C := fun r cfg =>
  (fun v => if v.1 = 2 then cfg.1 v * r⁻¹ else cfg.1 v, cfg.2)
let output : Finset Q := Finset.univ.filter (fun p => ∀ x : Fin 2, p (x, 2) ∈ H)
let outputVector : G → EuclideanSpace Complex C := fun h =>
  (72 : Complex)⁻¹ • output.sum (fun p => EuclideanSpace.single (z h p) (1 : Complex))
∀ s₁ : G, s₁ ∈ R → ∀ s₂ : G, s₂ ∈ R → ∀ r : G, r ∈ R →
  let selected : G → Finset Q := fun g => Finset.univ.filter (fun q =>
    (z g q).1 (0, 2) ∈ coset s₁ ∧
    (W 0 s₁ (z g q)).1 (1, 2) ∈ coset s₂ ∧
    (W 1 s₂ (W 0 s₁ (z g q))).1 (2, 2) ∈ coset r)
  let forward : Q → Q := fun q v =>
    (if v.2 = 2 then (if v.1 = 0 then s₁ else s₂) * q v else q v) * r⁻¹
  let branchConfiguration : G → Q → C := fun g q =>
    T r (W 1 s₂ (W 0 s₁ (z g q)))
  let branchVector : G → EuclideanSpace Complex C := fun g =>
    (216 : Complex)⁻¹ • (selected g).sum (fun q =>
      EuclideanSpace.single (branchConfiguration g q) (1 : Complex))
  (∀ g : G, g ∈ coset r →
    Set.BijOn forward (↑(selected g) : Set Q) (↑output : Set Q) ∧
    (∀ q : Q, q ∈ selected g →
      branchConfiguration g q = z (g * r⁻¹) (forward q)) ∧
    (selected g).card = 5184 ∧
    ((selected g).image (z g)).card = 5184 ∧
    (output.image (z (g * r⁻¹))).card = 5184 ∧
    ‖outputVector (g * r⁻¹)‖ = 1 ∧
    branchVector g = (1 / 3 : Complex) • outputVector (g * r⁻¹)) ∧
  (∀ g : G, g ∉ coset r → selected g = ∅ ∧ branchVector g = 0)
```

Immediate internal dependencies: UniqueFlatPotentialReconstruction, TopVertexPotentialUpdate, RightBoundaryTranslationOfPotentials, EndpointOrbitSizesAndAmplitudes.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FixedRecordSelectedTupleBijection.json), [proof](Proofs/FixedRecordSelectedTupleBijection.lean), [compilation evidence](evidence/FixedRecordSelectedTupleBijection-compile.json).

## ParallelAcceptedComponentForAnUnknownQubit: Example 3.16: Accepted and aborted components for an unknown b-coset qubit

Main result; compiled and axiom-checked.

### Article

Example 3.16 — exact quotation from the matching article TeX:
“For the input $V_G(\alpha|b\rangle+\beta|ab\rangle)$ the parallel
instrument accepts only with logical record $r=b$. Its accepted
unnormalized vector is
$\frac13 V_M(\alpha|e\rangle+\beta|a\rangle)$, of squared norm
$1/9$ for a normalized input. The basis configuration with
$g=b,q=e^6$ has first top label $b\notin H$ and therefore lies in
an aborted component; the coherent gauge orbit nevertheless has
exactly the required $1/9$ accepted component.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 3.15, p. 10:
“\label{def:parallel13}
In one simultaneous measurement layer, test $P_H$ on each of
$h_{0,2}$ and $h_{1,2}$ and measure the three-valued coarse coset
$Q_r$ on $h_{2,2}$. Accept only if the first two binary tests have
outcome ``pass''. For an accepted outcome $r$, apply the three
single-edge gates $T(r)$ in parallel. Its accepted physical branch is
\begin{equation}
 D_r=T(r)Q_{r,h_{2,2}}P_{H,h_{1,2}}P_{H,h_{0,2}}.
 \label{eq:D13}
\end{equation}
All other measurement outcomes mean abort; they do not authorize a
retry of an unknown input state.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 3.16; p. 10; matching TeX english/physical-construction.tex, line 408. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=10)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Example 3.16, page 10 of Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=10 . Read the pinned PDF page through the local Git object using PyMuPDF and the matching english/physical-construction.tex, including Definitions 3.1, 3.3 and 3.15, together with the right-coset and permutation conventions in Definition 2.1 of english/diagram-maps.tex. The pinned PDF SHA256 is 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. Page 10 has identical extracted text in the current revised canonical PDF, SHA256 4d54bd712558e2e97f8333baf36cae5c9d1f00522d5ccd60341d1c445f05b4ee. The current physical-construction.tex is byte-identical to the frozen revision, SHA256 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280.

Checked input.defectReport in full through local source/status-and-corrections.md at repository HEAD 3e795560f6f8f48f5e6e447a7302380754f433e8, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It reports no defect or correction to this exact example. Consulted the applicable parallel-branch findings in research/construction/ENGLISH_REVIEW.md and research/fault-testing/ENGLISH_REVIEW.md and read research/formalization-route-notes.md. The branch formula and abort semantics are accepted in those reports. No necessary source was inaccessible and no missing correction was identified. Sources were accessed through local repository snapshots rather than live HTTP. The article remains authoritative; item.portal is null, and no Alphabeta portal substitution applies.

G is the actual symmetric group on three points. Lean labels 0,1,2 correspond to article points 1,2,3; a=(12), b=(23), c=(13), with right-to-left permutation multiplication, H={1,a}, and precisely the canonical representatives {1,b,c}. Logical is the actual two-element subtype H. All coefficients are arbitrary complex numbers, so the branch identity retains every relative phase without assuming normalization. Edge contains the nine horizontal and four vertical oriented edges. Sum.inl (x,y) represents h_(x,y), while Sum.inr (j,y) represents v_(j+1,y). Potential indexes physical internal columns 1,2 by 0,1. The six-potential formula z uses the left boundary g and right boundary identity. Vector represents all coefficients on all thirteen-edge group configurations; the standard group-configuration basis is orthonormal. Its squared norm is the explicit sum of Complex.normSq coefficients.

VG and VM are exactly the basis images of the article encodings, with amplitudes 1/216 and 1/72. mixedTuples retains both top potentials in H and all four lower potentials in G. Scalar multiplication and addition implement the encodings' linear extensions to alpha|b>+beta|ab> and alpha|e>+beta|a>. PH and Q are the physical single-edge membership and right-coset projectors. The predicate x*r inverse in H means x belongs to H*r, with no quotient-group structure imposed on the representatives. boundaryAction r is the actual permutation applying |x> to |x*r inverse> on all three rightmost horizontal edges and the identity elsewhere. T acts on coefficients by pullback along its inverse, boundaryAction r inverse, so its translation orientation matches the ket convention. D is exactly T(r) Q_(r,h22) PH_(h12) PH_(h02), acting on the entire physical space.

The universal branch equality states that r=b gives the exact unnormalized vector (1/3) VM(alpha|e>+beta|a>) and every other canonical accepted record gives zero. It does not require that a zero input has a nonzero accepted branch. For normalized input, expressed by Complex.normSq alpha + Complex.normSq beta = 1 in the orthonormal logical basis, the real squared norm is 1/9 at b, zero at other accepted records, and 1/9 in total. No success-conditioned normalization replaces the requested unnormalized vector. q0 is exactly e^6 and ket0 is its basis configuration at g=b. The first conjunct asserts its first top label is b outside H and that the first binary failure projector I-PH fixes it. Thus it lies entirely in the aborting subspace of that test. This expresses the source's aborted component without inventing a finer nonidentity-coset measurement or claiming recovery of that aborted input. The comparison with the coherent orbit is supplied by the exact accepted-vector and norm conclusions. No individual proof step, sequential-branch calculation, general parallel theorem, distance assertion, or reference-entangled example is added as an endpoint.

Applied input.request's explicit physical-scope conventions: this is an ideal microscopic heralded branch calculation on the specified lattice. It asserts no circuit-level fault distance, noisy-verifier fault tolerance, noise resilience, assumed decoder correctness, or authorization to retry a unique unknown state after abort. Read source/quantum-foundations-direction.md, SHA256 9c5a9d405e19c5655845ea43f214cd641fe4ad63ce412819b8583e1ba7425a5a. This material owner clarification makes the finite-dimensional quantum-mechanical postulates and Born/Kraus interpretation explicit; the original mathematical endpoints remain unchanged. It is not an article defect or an owner amendment to this example. No separate owner-amendment request ID was supplied, and none was invented. The physical probability interpretation uses the adopted Born convention; this type states the corresponding exact squared-norm identities without a new Lean axiom.

The existing dependency ExactFullLatticeBranchIdentity is retained as the proof supplier; its correctness is not assumed as an extra hypothesis in this translation. No prerequisite ID or plan item is introduced. context.feedback is empty.

EndpointCheck.lean elaborated exactly this type as the Prop-valued declaration ParallelAcceptedComponentForAnUnknownQubit, using its internal ID. The single Lean check ran through the prescribed compile-with-slot.sh and shared lock, with timeout --kill-after=8s 180s starting after slot acquisition, Lean v4.36.0-rc2 and -j1. It exited 0 with only the requested axiom-audit output: propext, Classical.choice, Quot.sound. This is statement elaboration, not a proof; value is null. There was no compiler timeout, memory failure, separate slot-wait expiry, sorry, new axiom, native_decide, or upstream rebuild. The concrete potential domains, filter, and full configuration norm sum remain symbolic. Only existing compiled Mathlib.GroupTheory.Perm.Fin and Mathlib.Basic.Complex.Basic were imported. The installed Mathlib revision was checked as 048fffa1dbcd080d3058fab41d8c188168595c22. Actual statement APIs include Equiv.Perm, Equiv.swap, Finset.filter, Finset.sum, Fin.castSucc, Fin.succ and Complex.normSq. No Physlib or Xiao declaration was needed or claimed used for this statement elaboration. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem ParallelAcceptedComponentForAnUnknownQubit : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let Representative := {r : G // r ∈ representatives}
let Logical := {h : G // h ∈ H}
let eH : Logical := ⟨1, Finset.mem_insert_self 1 {a}⟩
let aH : Logical :=
  ⟨a, Finset.mem_insert_of_mem (Finset.mem_singleton_self a)⟩
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Vector := Configuration → Complex
let Potential := Fin 2 × Fin 3 → G
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : G → Vector := fun g d =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if d = z g q then 1 else 0)
let VM : Logical → Vector := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if d = z (Subtype.val h) q then 1 else 0)
let PH : Edge → Vector → Vector := fun edge ψ d =>
  if d edge ∈ H then ψ d else 0
let Q : G → Edge → Vector → Vector := fun r edge ψ d =>
  if d edge * r⁻¹ ∈ H then ψ d else 0
let boundaryAction : G → Configuration → Configuration := fun r d edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then d edge * r⁻¹ else d edge
  | Sum.inr _ => d edge
let T : G → Vector → Vector := fun r ψ d =>
  ψ (boundaryAction r⁻¹ d)
let D : Representative → Vector → Vector := fun r ψ =>
  T (Subtype.val r)
    (Q (Subtype.val r) (top 2) (PH (top 1) (PH (top 0) ψ)))
let firstAbort : Vector → Vector := fun ψ => ψ - PH (top 0) ψ
let normSq : Vector → Real := fun ψ =>
  Finset.sum Finset.univ (fun d : Configuration => Complex.normSq (ψ d))
let q₀ : Potential := fun _ => 1
let d₀ : Configuration := z b q₀
let ket₀ : Vector := fun d => if d = d₀ then 1 else 0
(d₀ (top 0) = b ∧ b ∉ H ∧ firstAbort ket₀ = ket₀) ∧
∀ α β : Complex,
  let input : Vector := α • VG b + β • VG (a * b)
  let output : Vector := α • VM eH + β • VM aH
  (∀ r : Representative,
    D r input = if Subtype.val r = b then (1 / 3 : Complex) • output else 0) ∧
  (Complex.normSq α + Complex.normSq β = 1 →
    (∀ r : Representative,
      normSq (D r input) = if Subtype.val r = b then (1 / 9 : Real) else 0) ∧
    Finset.sum Finset.univ (fun r : Representative => normSq (D r input)) =
      (1 / 9 : Real))
```

Immediate internal dependencies: ExactFullLatticeBranchIdentity.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ParallelAcceptedComponentForAnUnknownQubit.json), [proof](Proofs/ParallelAcceptedComponentForAnUnknownQubit.lean), [compilation evidence](evidence/ParallelAcceptedComponentForAnUnknownQubit-compile.json).

## ParallelProtectedEndpointPrototypeWithHonestCost: Theorem 3.17: Parallel protected-endpoint prototype with honest cost

Main result; compiled and axiom-checked.

### Article

Theorem 3.17 — exact quotation from the matching article TeX:
“\label{thm:parallel13}
For every $r\in\mathcal R$,
\[
 D_rV_G=\frac13 V_MK_r,\qquad
 V_G^*\Bigl(\sum_rD_r^*D_r\Bigr)V_G=\frac19 I_G.
\]
Hence the heralded success probability is exactly $1/9$ for every
input density operator, including one entangled with a reference.
Conditioned on success, its logical instrument is exactly
$\{K_r\}_r$, and its output remains encoded in the distance-three
mixed code of Theorem~\ref{thm:distance13}.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 3.15, p. 10:
“\label{def:parallel13}
In one simultaneous measurement layer, test $P_H$ on each of
$h_{0,2}$ and $h_{1,2}$ and measure the three-valued coarse coset
$Q_r$ on $h_{2,2}$. Accept only if the first two binary tests have
outcome ``pass''. For an accepted outcome $r$, apply the three
single-edge gates $T(r)$ in parallel. Its accepted physical branch is
\begin{equation}
 D_r=T(r)Q_{r,h_{2,2}}P_{H,h_{1,2}}P_{H,h_{0,2}}.
 \label{eq:D13}
\end{equation}
All other measurement outcomes mean abort; they do not authorize a
retry of an unknown input state.”

Hypotheses/conventions — Definition 3.7, p. 7:
“An operator has support in an edge set $S$ if it is an arbitrary linear
operator on those tensor factors and identity on the other factors.
For an isometric encoding $V$, an operator is detectable when
$V^*OV$ is a scalar multiple of identity. The quantum distance is the
least size of a support of a nondetectable operator. Arbitrary unknown
one-edge noise means the linear span of all operators supported on any
one edge; its correction requires the Knill--Laflamme condition for all
pairs of such errors.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Theorem 3.17; p. 10; matching TeX english/physical-construction.tex, line 419. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: thm:distance13 = Theorem 3.9 (p. 8); sec:diagram-bridge = Section 2 (pp. 2–5).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=10)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article source: Theorem 3.17, “Parallel protected-endpoint prototype with honest cost,” p. 10, label thm:parallel13, https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=10 . I read its matching TeX english/physical-construction.tex, lines 419–431, and the necessary defining passages for the lattice, encodings, support/distance, coarse selectors and accepted parallel branch. The local TeX has SHA256 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280 and is byte-for-byte identical to that file at the original frozen commit 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. The observed current project HEAD is 5f688461c29d660a5455d981c3423744499f1f6c. No portal endpoint is selected or supplied.

Defect check: I read the complete local counterpart of input.defectReport, source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It reports no confirmed consulted-literature error and no defective statement or missing correction for this exact original theorem. It explicitly retains the parallel 1/9 heralded specialization. Its limitations on terminal verifier noise, shared classical control, and failed fine records do not amend this ideal accepted-branch theorem. Consequently the original article endpoint controls. The cited TeX and defect-report local counterparts were accessible; I did not retrieve their live remote URLs or read the PDF directly. There is no known missing correction in the consulted report.

Conventions are preserved concretely. Equiv.Perm (Fin 3) uses right-to-left permutation multiplication. Article labels 1,2,3 become 0,1,2, so a, b, c are the swaps (0 1), (1 2), (0 2). H is exactly {1,a}, the Young subgroup for the two ordered blocks, and R is the subtype of exactly {1,b,c}; R is not given a quotient-group operation. M is the subtype of H elements. Matrices use orthonormal group/configuration bases, output index first, and genuine complex adjoints Matrix.conjTranspose. J_r sends |h> to |hr>, and K_r is its adjoint, preserving the right-coset convention and all relative phases.

Edge is the disjoint union of the nine horizontal and four vertical edges. Horizontal coordinates match the printed coordinates; the first coordinate of a vertical edge or potential is shifted down by one to use Fin 2. The z formula is exactly the oriented potential labeling with left boundary g and right boundary identity, including all vertical edges. VG retains amplitude 1/216 and the full six-potential G domain. VM retains amplitude 1/72, logical label h in H, both top potentials in H, and all four unrestricted lower potentials. The mixedTuples filter is kept symbolic. Thus the code is the specified thirteen-edge mixed code, rather than an arbitrary encoding assumed to satisfy the desired identities. The local-check range characterization is not added as another theorem or assumed as a hypothesis.

P j is the actual top-edge H-membership projector, Q r the actual coarse right-coset selector on h_(2,2), and T(r) right-multiplies all three rightmost horizontal labels by r inverse. D is precisely T(r) Q_r P_1 P_0 in the printed operator order. It retains the simultaneous pass/pass/coarse-r measurement convention and the three parallel single-edge correction actions. Only accepted branches occur in this endpoint; other records are abort as specified in Definition 3.15, with no retry operation asserted. The theorem title supplies no separate numerical resource bound, and no assertion from another resource-count theorem is appended.

The first two conjuncts are exactly D_r VG = (1/3) VM K_r and VG-adjoint (sum_r D_r-adjoint D_r) VG = (1/9) I_G. The density-state conclusion is explicit for every finite reference dimension n and every positive-semidefinite trace-one matrix rho on reference tensor C[G], with no separability assumption. Matrix.kronecker lifts each physical or logical map by the reference identity. accepted n r rho is the actual unnormalized physical branch on the encoded joint input; successWeight is the trace of the sum of those branches. Its equality to the real scalar 1/9 represents the exact Born success probability. Complex.partialOrder uses the real nonnegative cone for density positivity; the equality also ensures the trace has zero imaginary part. Quantifying all n covers all finite-dimensional references, including entangled inputs, and n=1 gives the unreferenced case.

For each retained r the conditional joint instrument is stated using the reciprocal of the actual successWeight, rather than separately normalizing each r outcome. The resulting matrix is exactly VM lifted by the reference identity, composed with the actual K_r joint logical outcome and the lifted VM adjoint. This preserves relative outcome probabilities, subnormalized logical branches and reference coherence, including branches of probability zero. The final two conjuncts retain the isometric encoding meaning of VM and the claimed exact output quantum distance three. supported is an arbitrary operator on the selected edge tensor factors and identity on their complement, including all off-diagonal local operators. detectable is precisely scalar compression by VM. mixedDistance is the Nat infimum of cardinalities of nondetectable supports, as in Definition 3.7 and the registered distance translation. Equality to three preserves both the lower and upper bounds. The conditional branch identity places the output in this actual mixed code. No individual counting, bijection, adjoint-manipulation, trace-manipulation, or distance proof steps are translated into additional conclusions.

Applied input.request and the material owner clarification in source/quantum-foundations-direction.md, SHA256 9c5a9d405e19c5655845ea43f214cd641fe4ad63ce412819b8583e1ba7425a5a, together with evidence/owner-quantum-foundations-extension.json. Finite-dimensional quantum mechanics and Born/Kraus interpretation are adopted physical conventions, not consequences of subgroup algebra or new Lean axioms. This is a scope clarification, not a defect or a mathematical amendment of Theorem 3.17. No amendment request ID for this endpoint was supplied, and none is invented. This theorem describes ideal microscopic operations, conditional coherence, and encoded distance; it makes no claim of noisy-circuit fault tolerance, circuit-level fault distance, noise resilience or implemented decoder correctness.

Validation: EndpointCheck.lean elaborated the exact returned expression as the Prop-valued declaration ParallelProtectedEndpointPrototypeWithHonestCost. Its final shared-slot check exited 0 with no warnings or errors; the axiom audit reports only propext, Classical.choice and Quot.sound. This validates the statement expression, not a proof of Theorem 3.17, so value is null. Every Lean check used the prescribed compile-with-slot.sh wrapper and /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, with timeout --kill-after=8s 180s started after slot acquisition, Lean v4.36.0-rc2, and -j1. An initial check found that Complex.partialOrder required Mathlib.Analysis.Complex.Order; adding that specific import repaired the check without altering the expression. There was no memory failure, compiler timeout, or separate slot-wait expiry. The final expression contains no sorry, new axiom or native_decide. All finite domains, sums, products and filters remain symbolic; the 6^13 configuration space was not enumerated.

The specific imports are Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic, Mathlib.Analysis.Complex.Order, Mathlib.LinearAlgebra.Matrix.ConjTranspose, Mathlib.LinearAlgebra.Matrix.Kronecker and Mathlib.LinearAlgebra.Matrix.PosDef. Existing compiled Mathlib outputs were used at verified pin 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0, without rebuilding upstream. Actual APIs used include Equiv.Perm, Equiv.swap, Fin.castSucc, Fin.succ, Finset.image/filter/sum, Matrix.conjTranspose, Matrix.kronecker, Matrix.PosSemidef, Matrix.trace, and sInf. No Xiao or Physlib declaration is used or credited as a proof supplier for this statement-only check. The existing prerequisite plan is unchanged; no new prerequisite ID, assumed branch identity, assumed decoder property or deferred proof obligation was introduced. context.feedback contains no rejection reasons. All written files are in the temporary workspace. Reading was limited to the supplied endpoint, the matching original TeX and necessary local status/convention sources; no external literature or live portal was consulted. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem ParallelProtectedEndpointPrototypeWithHonestCost : letI : (p : Prop) → Decidable p := Classical.propDecidable
letI : PartialOrder Complex := Complex.partialOrder
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let M := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Operator := Matrix Configuration Configuration Complex
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if out = z g q then 1 else 0)
let VM : Matrix Configuration M Complex := fun out h =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if out = z (Subtype.val h) q then 1 else 0)
let J : R → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * Subtype.val r then 1 else 0
let K : R → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
let P : Fin 3 → Operator := fun j out inp =>
  if out = inp ∧ inp (Sum.inl (j, 2)) ∈ H then 1 else 0
let Q : R → Operator := fun r out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset (Subtype.val r)
  then 1 else 0
let boundaryAction : G → Configuration → Configuration := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let D : R → Operator := fun r =>
  T (Subtype.val r) * Q r * P 1 * P 0
let referenceVG : (n : Nat) →
    Matrix (Fin n × Configuration) (Fin n × G) Complex := fun n =>
  Matrix.kronecker (1 : Matrix (Fin n) (Fin n) Complex) VG
let referenceVM : (n : Nat) →
    Matrix (Fin n × Configuration) (Fin n × M) Complex := fun n =>
  Matrix.kronecker (1 : Matrix (Fin n) (Fin n) Complex) VM
let referenceK : (n : Nat) → R →
    Matrix (Fin n × M) (Fin n × G) Complex := fun n r =>
  Matrix.kronecker (1 : Matrix (Fin n) (Fin n) Complex) (K r)
let referenceD : (n : Nat) → R →
    Matrix (Fin n × Configuration) (Fin n × Configuration) Complex := fun n r =>
  Matrix.kronecker (1 : Matrix (Fin n) (Fin n) Complex) (D r)
let accepted := fun (n : Nat) (r : R)
    (ρ : Matrix (Fin n × G) (Fin n × G) Complex) =>
  referenceD n r * (referenceVG n * ρ * Matrix.conjTranspose (referenceVG n)) *
    Matrix.conjTranspose (referenceD n r)
let successWeight := fun (n : Nat)
    (ρ : Matrix (Fin n × G) (Fin n × G) Complex) =>
  Matrix.trace (Finset.sum Finset.univ (fun r : R => accepted n r ρ))
let logicalOutcome := fun (n : Nat) (r : R)
    (ρ : Matrix (Fin n × G) (Fin n × G) Complex) =>
  referenceK n r * ρ * Matrix.conjTranspose (referenceK n r)
let supported : Finset Edge → Operator → Prop := fun S O =>
  ∃ A : Matrix ({f : Edge // f ∈ S} → G) ({f : Edge // f ∈ S} → G) Complex,
    ∀ out inp : Configuration,
      O out inp =
        if ∀ f : Edge, f ∉ S → out f = inp f
        then A (fun f => out (Subtype.val f)) (fun f => inp (Subtype.val f))
        else 0
let detectable : Operator → Prop := fun O =>
  ∃ lambda : Complex,
    Matrix.conjTranspose VM * O * VM = lambda • (1 : Matrix M M Complex)
let mixedDistance : Nat :=
  sInf {k : Nat | ∃ (S : Finset Edge) (O : Operator),
    Finset.card S = k ∧ supported S O ∧ ¬ detectable O}
(∀ r : R, D r * VG = (1 / 3 : Complex) • (VM * K r)) ∧
Matrix.conjTranspose VG *
    (Finset.sum Finset.univ (fun r : R => Matrix.conjTranspose (D r) * D r)) * VG =
  (1 / 9 : Complex) • (1 : Matrix G G Complex) ∧
(∀ (n : Nat) (ρ : Matrix (Fin n × G) (Fin n × G) Complex),
  Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
  successWeight n ρ = (1 / 9 : Complex) ∧
  ∀ r : R,
    (successWeight n ρ)⁻¹ • accepted n r ρ =
      referenceVM n * logicalOutcome n r ρ * Matrix.conjTranspose (referenceVM n)) ∧
Matrix.conjTranspose VM * VM = (1 : Matrix M M Complex) ∧
mixedDistance = 3

```

Immediate internal dependencies: ExactFullLatticeBranchIdentity, BothEndpointCodesHaveQuantumDistanceThree, RefinementToTheDesiredInstrument, HeraldedVerificationContract, LocalChecksSpecifyExactlyTheEndpointCodes.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixAdjointProduct, MathlibReferenceTensorComposition, MathlibReferenceTensorScalar, MathlibFiniteReferenceKroneckerComposition, MathlibFiniteReferenceKroneckerAdjoint, MathlibFiniteReferenceKroneckerScalar, MathlibFiniteKrausTraceCyclicity (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ParallelProtectedEndpointPrototypeWithHonestCost.json), [proof](Proofs/ParallelProtectedEndpointPrototypeWithHonestCost.lean), [compilation evidence](evidence/ParallelProtectedEndpointPrototypeWithHonestCost-compile.json).

## ReferenceEntangledParallelBranch: Example 3.18: Reference-entangled parallel branch and its probability

Main result; pending.

### Article

Example 3.18 — exact quotation from the matching article TeX:
“For the normalized reference-entangled input
\[
 6^{-1/2}\sum_{g\in G}|g\rangle_R V_G|g\rangle,
\]
each accepted $r$ branch is
\[
 \frac1{3\sqrt6}\sum_{h\in H}|hr\rangle_R V_M|h\rangle.
\]
It has probability $1/27$, so the total success is $3/27=1/9$.
The reference retains its entanglement with the unknown $H$ qubit;
this directly tests coherent transfer rather than merely basis
probabilities.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 3.15, p. 10:
“\label{def:parallel13}
In one simultaneous measurement layer, test $P_H$ on each of
$h_{0,2}$ and $h_{1,2}$ and measure the three-valued coarse coset
$Q_r$ on $h_{2,2}$. Accept only if the first two binary tests have
outcome ``pass''. For an accepted outcome $r$, apply the three
single-edge gates $T(r)$ in parallel. Its accepted physical branch is
\begin{equation}
 D_r=T(r)Q_{r,h_{2,2}}P_{H,h_{1,2}}P_{H,h_{0,2}}.
 \label{eq:D13}
\end{equation}
All other measurement outcomes mean abort; they do not authorize a
retry of an unknown input state.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 3.18; p. 10; matching TeX english/physical-construction.tex, line 432. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=10)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article source: Example 3.18, page 10, “Heralded boundary restriction on a thirteen-edge S_3 quantum code” (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=10 . Read the original PDF's page 10 from that exact local Git object, SHA256 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1, and the matching english/physical-construction.tex at the selected example and Definitions 3.1, 3.3 and 3.15. Also read the conventions in english/diagram-maps.tex, Definition 2.1. The physical-construction TeX is byte-identical to the frozen revision, SHA256 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280. Observed project HEAD: 5f688461c29d660a5455d981c3423744499f1f6c. The selected article endpoint is retained; item.portal is null and no Alphabeta portal substitution applies.

Checked the complete local counterpart of input.defectReport, source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It reports no statement defect or missing correction for this exact example. The applicable construction review explicitly confirms the reference example's probability 1/27 per record and total success 1/9. Consulted the relevant fault-review qualifications and research/formalization-route-notes.md. No necessary local source was inaccessible and no missing correction was identified. Remote URLs were not independently retrieved; the pinned PDF and matching local source counterparts were accessible. No external literature was used to replace the article statement.

All objects are concrete, with no additional hypotheses. G is Equiv.Perm (Fin 3), whose multiplication composes right to left. Article point labels 1,2,3 become 0,1,2, giving a=(0 1), b=(1 2), c=(0 2). H is exactly {1,a}; R is the subtype of the representative set {1,b,c}, with no quotient-group structure assumed. M is the subtype of H. Group and configuration coordinates represent orthonormal bases, and matrices have output index first. Edge has nine horizontal and four vertical edges. Internal potential and vertical-column indices in Fin 2 represent printed columns 1 and 2. The function z retains the exact oriented potential labeling, left boundary g and right boundary identity. VG and VM are the specified uniform gauge-orbit sums with amplitudes 1/216 and 1/72; VM restricts precisely the two top potentials to H. The four remaining potentials range over G. No arbitrary encoding or branch identity is assumed.

P j is the actual H-membership projector on top horizontal edge j, Q r the actual right-coset H*r projector on the last top edge, and T r right-multiplies all three rightmost horizontal labels by r inverse. D r is exactly T(r) Q_r P_1 P_0, as in Definition 3.15. The reference index is another copy of G. Matrix.kronecker of its identity with D r represents the physical accepted operation with reference untouched. input (g,cfg) is (sqrt 6) inverse times VG cfg g, exactly the printed normalized reference-entangled input. branch is its actual image under that operator, rather than a vector defined to equal the desired output. expected is the printed coherent sum over h in H with reference label h*r and coefficient 1/(3*sqrt 6). All relative phases are retained through vector equality.

normSq is the sum of Complex.normSq over the orthonormal joint basis, giving the actual real Born weight. The conclusion states input normalization, the exact unnormalized vector for every canonical r, its probability 1/27, and the sum of the three accepted weights as both 3/27 and 1/9. Retained pure-state entanglement is expressed directly by the impossibility of factoring branch r as u(reference)*v(configuration). Each branch has strictly positive weight 1/27, so this is equivalent to nonseparability of its normalized state. Together with its exact two-term encoded vector, it preserves the article's conclusion that the reference remains entangled with the retained H qubit. No inference about entanglement of an outcome-forgotten mixture is added. No source proof steps, other examples, distance theorem, fault theorem or resource bounds are appended.

Applied input.request's physical-scope conventions and the material owner clarification in source/quantum-foundations-direction.md (SHA256 9c5a9d405e19c5655845ea43f214cd641fe4ad63ce412819b8583e1ba7425a5a) and evidence/owner-quantum-foundations-extension.json (SHA256 f348a8b4bbce18ed96a00bd3c82fff92dc2f1de4c388741d6a04b487623f4262). Finite-dimensional Hilbert tensor composition and the Born/Kraus interpretation are adopted physical conventions. This clarification does not amend Example 3.18 or identify a defect in the original article; no amendment request ID for this endpoint was supplied or invented. This is an ideal conditional coherent-transfer example. It asserts no noisy-circuit fault tolerance, circuit-level fault distance, noise resilience or decoder correctness, and no retry operation on an unknown input.

Validation: EndpointCheck.lean defines ReferenceEntangledParallelBranch : Prop using exactly the returned expression. Its check exited 0 without warnings or errors; #print axioms reports only propext, Classical.choice and Quot.sound. This checks the statement's elaboration, not a proof of the example, so value is null. The single Lean invocation used bash compile-with-slot.sh, the prescribed shared lock /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, timeout --kill-after=8s 180s after slot acquisition, and Lean v4.36.0-rc2 -j1. No memory failure, compiler timeout or separate slot-wait expiry occurred. Specific imports were Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic, Mathlib.Analysis.SpecialFunctions.Sqrt and Mathlib.LinearAlgebra.Matrix.Kronecker. Existing compiled Mathlib outputs were used at verified pin 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0; actual APIs include Equiv.Perm, Equiv.swap, Finset.image/filter/sum, Matrix.kronecker, Matrix.mulVec, Real.sqrt and Complex.normSq. No Xiao or Physlib declaration is used or claimed as a proof supplier for this statement check. No prerequisite proof was claimed or rebuilt. Concrete domains, filters, sums and matrix products remain symbolic, without enumerating the configuration space. The existing prerequisite plan is unchanged, no new prerequisite ID is introduced, and context.feedback is empty. No sorry, new axiom or native_decide occurs. All new files were written only in the temporary workspace. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem ReferenceEntangledParallelBranch : letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let M := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Operator := Matrix Configuration Configuration Complex
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if out = z g q then 1 else 0)
let VM : Matrix Configuration M Complex := fun out h =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if out = z (Subtype.val h) q then 1 else 0)
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
let P : Fin 3 → Operator := fun j out inp =>
  if out = inp ∧ inp (Sum.inl (j, 2)) ∈ H then 1 else 0
let Q : R → Operator := fun r out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset (Subtype.val r)
  then 1 else 0
let boundaryAction : G → Configuration → Configuration := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let D : R → Operator := fun r =>
  T (Subtype.val r) * Q r * P 1 * P 0
let JointVector := G × Configuration → Complex
let referenceD : R → Matrix (G × Configuration) (G × Configuration) Complex :=
  fun r => Matrix.kronecker (1 : Matrix G G Complex) (D r)
let input : JointVector := fun x =>
  (↑(Real.sqrt 6) : Complex)⁻¹ * VG x.2 x.1
let branch : R → JointVector := fun r =>
  Matrix.mulVec (referenceD r) input
let expected : R → JointVector := fun r x =>
  (1 / (3 * (↑(Real.sqrt 6) : Complex)) : Complex) *
    Finset.sum Finset.univ (fun h : M =>
      if x.1 = Subtype.val h * Subtype.val r then VM x.2 h else 0)
let normSq : JointVector → Real := fun ψ =>
  Finset.sum Finset.univ (fun x : G × Configuration => Complex.normSq (ψ x))
normSq input = 1 ∧
(∀ r : R,
  branch r = expected r ∧
  normSq (branch r) = (1 / 27 : Real) ∧
  ¬ ∃ (u : G → Complex) (v : Configuration → Complex),
    branch r = fun x => u x.1 * v x.2) ∧
Finset.sum Finset.univ (fun r : R => normSq (branch r)) = (3 / 27 : Real) ∧
Finset.sum Finset.univ (fun r : R => normSq (branch r)) = (1 / 9 : Real)

```

Immediate internal dependencies: ParallelProtectedEndpointPrototypeWithHonestCost, LocalChecksSpecifyExactlyTheEndpointCodes.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixKroneckerComposition (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ReferenceEntangledParallelBranch.json), [proof](Proofs/ReferenceEntangledParallelBranch.lean), [compilation evidence](evidence/ReferenceEntangledParallelBranch-compile.json).

## ParallelAndSequentialPreverificationResourceCounts: Preverification resources and measurement dependencies

Main result; compiled and axiom-checked.

### Article

Section 3.3, unnumbered resource counts — exact quotation from the matching article TeX:
“The parallel layer uses two binary readout ancillas and one qutrit
readout ancilla simultaneously, with one controlled membership/coset
permutation for each data edge. It is followed by one readout and
classical feed-forward stage and one parallel layer of three
single-edge corrections. The sequential all-record procedure uses
three dependent coarse measurement layers, two three-gate vertex
correction layers and the final three-gate right-boundary layer;
it has no ideal abort. Both retain thirteen data sextits.
These counts exclude the explicitly trusted verifier described next.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 3.15, p. 10:
“\label{def:parallel13}
In one simultaneous measurement layer, test $P_H$ on each of
$h_{0,2}$ and $h_{1,2}$ and measure the three-valued coarse coset
$Q_r$ on $h_{2,2}$. Accept only if the first two binary tests have
outcome ``pass''. For an accepted outcome $r$, apply the three
single-edge gates $T(r)$ in parallel. Its accepted physical branch is
\begin{equation}
 D_r=T(r)Q_{r,h_{2,2}}P_{H,h_{1,2}}P_{H,h_{0,2}}.
 \label{eq:D13}
\end{equation}
All other measurement outcomes mean abort; they do not authorize a
retry of an unknown input state.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Section 3.3, unnumbered resource counts; p. 11; matching TeX english/physical-construction.tex, line 457. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=11)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article endpoint: Section 3.3, unnumbered preverification-resource paragraph, PDF p. 11, https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=11 ; matching english/physical-construction.tex, lines 457–465. The defining schedules are Definitions 3.11 and 3.15, with the patch and vertex conventions of Definition 3.1 and Section 3.1. The native-gate convention is explicitly stated in Definition 6.1, PDF p. 14, english/trusted-verifier.tex, lines 2–10. Read the local PDF resource paragraph, native-primitives definition and matching TeX. The PDF, physical-construction.tex and trusted-verifier.tex SHA256 hashes match evidence/english-freeze.json; git diff confirms no change from the cited article revision. Checked the complete local counterpart of input.defectReport, source/status-and-corrections.md, at repository HEAD 5838db5ec57250a8a710c5373972b48db0d59924, and the relevant resource passages of research/construction/ENGLISH_REVIEW.md and CONSTRUCTION_REPORT.md. The review requests a native-predicate-gate clarification for an earlier draft; the frozen article already includes that clarification in Definition 6.1. There is no outstanding statement defect or missing correction for this exact endpoint. No required source was inaccessible. Retain the article endpoint; no portal substitution or material owner amendment applies.

G is the actual permutation group S3, with article labels 1,2,3 represented by Fin 3 labels 0,1,2 and right-to-left permutation composition. H and representatives are exactly {e,a} and {e,b,c}, and rightCoset r is Hr. The theorem applies to every labeling f that identifies precisely equal right cosets; no group structure on the representative set or quotient-group structure is assumed. The labeling existence is supplied by the already translated QutritCosetReadoutIsUnitary endpoint. Edge indexes all nine horizontal and four vertical physical edges, with Sum.inl (x,y) = h_(x,y) and Sum.inr (j,y) = v_(j+1,y). Configuration is the full thirteen-sextit computational basis. All corrections and branch matrices act on this same space, retaining all thirteen physical systems. Standard complex matrices use its orthonormal delta basis.

Each Readout contains its physical data edge and its actual native reversible data/ancilla coupling: add the indicator of nonmembership in H to a binary ancilla, or add f(x) to a qutrit ancilla. Ancillas are initialized at zero and read in their computational bases; binary zero means pass. The tag fixes the ancilla dimension and charges one native two-system permutation per readout entry. A Stage is either a simultaneous layer of such couplings, a collective ancilla readout/classical feed-forward stage, or a layer of single-edge data corrections. Schedule order is chronological. parallelSchedule r is the accepted branch, with the two binary records fixed to pass and the remaining record r. Its first layer contains exactly the two binary ancillas and one qutrit simultaneously; the sole readout/feed-forward stage precedes the sole three-gate correction layer. List.Nodup of the data-edge supports verifies that each declared parallel layer acts on distinct data systems. The quoted phrase 'each data edge' refers to the three measured top edges specified in Definition 3.15.

vertexGates j s lists exactly the three oriented actions of W_(j+1)(s): right inverse multiplication on the incoming top horizontal and vertical edges, and left multiplication on the outgoing top horizontal edge. boundaryGates lists T(r) on the three rightmost horizontal edges. sequentialSchedule therefore contains three chronological single-edge qutrit coupling/readout layers, each followed by its recorded feed-forward; the first two control their respective three-gate vertex layers and the last controls the three-gate boundary layer. Its measurement-dimension list [[3],[3],[3]] and correction-size list [3,3,3] express the selected counts. The intermediate configurations in selected define the actual sequential projections after the preceding record-controlled corrections; they are definitions of the branch operator, not translated proof steps. B is precisely the full-lattice physical Kraus matrix for that record. The final sum of conjugate-transpose products is Kraus completeness on the whole physical Hilbert space, expressing the sequential all-record procedure's absence of ideal abort for arbitrary states, including coherent superpositions. No branch is dropped or renormalized. The correction counts describe the displayed schedule; identity corrections may be omitted as in the source's resource discussion. No minimal-depth or gate-optimality claim is added.

Only the selected preverification counts, dependencies and no-abort conclusion are translated. The terminal verifier and its ancillas/gates are absent from both schedules. The subsequent retry-cost and width-dependent-yield paragraph is a separate endpoint and is not translated. The owner-request distinctions between ideal coherence, microscopic implementation, encoded distance and circuit-level fault distance are preserved: these are ideal native-operation resource statements, without a noise, decoder, distance or noisy-verifier assertion. No new prerequisite IDs or helper endpoints are introduced.

EndpointCheck.lean elaborated this exact expression as ParallelAndSequentialPreverificationResourceCounts : Prop, using the specific compiled imports Mathlib.GroupTheory.Perm.Fin, Mathlib.Data.ZMod.Basic, Mathlib.LinearAlgebra.Matrix.ConjTranspose and Mathlib.Basic.Complex.Basic. Every Lean invocation used the prescribed shared-slot compile-with-slot.sh wrapper, Lean v4.36.0-rc2 with -j1, and a 180-second compiler timeout placed after slot acquisition. The final check exited 0 without warnings and reported only propext, Classical.choice and Quot.sound. This validates the translated statement and its local definitions, not a proof of the theorem. Existing compiled outputs were used without rebuilding upstream. Mathlib's checked snapshot is 048fffa1dbcd080d3058fab41d8c188168595c22, under Apache-2.0; its permutation, modular-label, finite-index, list and complex-matrix infrastructure is actually used. No external Mackey-diagram declaration is required for this endpoint. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem ParallelAndSequentialPreverificationResourceCounts : let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let representatives : Finset G := {1, Equiv.swap 1 2, Equiv.swap 0 2}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let Representative := {r : G // r ∈ representatives}
∀ f : G → ZMod 3,
  (∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y) →
let binaryCoupling : G × ZMod 2 → G × ZMod 2 := fun p =>
  (p.1, p.2 + if p.1 ∈ H then 0 else 1)
let cosetCoupling : G × ZMod 3 → G × ZMod 3 := fun p =>
  (p.1, p.2 + f p.1)
let Readout := Edge × Sum
  (G × ZMod 2 → G × ZMod 2) (G × ZMod 3 → G × ZMod 3)
let ancillaDimension : Readout → Nat := fun m =>
  match m.2 with
  | Sum.inl _ => 2
  | Sum.inr _ => 3
let Gate := Edge × (G → G)
let rightAction : G → G → G := fun s x => x * s⁻¹
let leftAction : G → G → G := fun s x => s * x
let vertexGates : Fin 2 → G → List Gate := fun j s =>
  [(top (Fin.castSucc j), rightAction s),
   (top (Fin.succ j), leftAction s),
   (Sum.inr (j, 1), rightAction s)]
let boundaryGates : G → List Gate := fun r =>
  [(Sum.inl (2, 0), rightAction r),
   (Sum.inl (2, 1), rightAction r),
   (Sum.inl (2, 2), rightAction r)]
let applyLayer : List Gate → Configuration → Configuration := fun gates w =>
  List.foldl (fun q gate => Function.update q gate.1 (gate.2 (q gate.1))) w gates
let parallelReadouts : List Readout :=
  [(top 0, Sum.inl binaryCoupling),
   (top 1, Sum.inl binaryCoupling),
   (top 2, Sum.inr cosetCoupling)]
let coarseReadout : Fin 3 → Readout := fun j => (top j, Sum.inr cosetCoupling)
let Stage := Sum (List Readout) (Sum Unit (List Gate))
let parallelSchedule : Representative → List Stage := fun r =>
  [Sum.inl parallelReadouts,
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (boundaryGates r.val))]
let Record := Fin 3 → Representative
let sequentialSchedule : Record → List Stage := fun r =>
  [Sum.inl [coarseReadout 0],
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (vertexGates 0 (r 0).val)),
   Sum.inl [coarseReadout 1],
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (vertexGates 1 (r 1).val)),
   Sum.inl [coarseReadout 2],
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (boundaryGates (r 2).val))]
let measurementLayers : List Stage → List (List Readout) := fun schedule =>
  List.filterMap (fun stage =>
    match stage with
    | Sum.inl readouts => some readouts
    | Sum.inr _ => none) schedule
let correctionLayers : List Stage → List (List Gate) := fun schedule =>
  List.filterMap (fun stage =>
    match stage with
    | Sum.inr (Sum.inr gates) => some gates
    | _ => none) schedule
let readoutFeedforwardStages : List Stage → Nat := fun schedule =>
  List.countP (fun stage =>
    match stage with
    | Sum.inr (Sum.inl _) => true
    | _ => false) schedule
let afterFirstVertex : Record → Configuration → Configuration := fun r w =>
  applyLayer (vertexGates 0 (r 0).val) w
let afterSecondVertex : Record → Configuration → Configuration := fun r w =>
  applyLayer (vertexGates 1 (r 1).val) (afterFirstVertex r w)
let selected : Record → Configuration → Prop := fun r w =>
  f (w (top 0)) = f (r 0).val ∧
  f (afterFirstVertex r w (top 1)) = f (r 1).val ∧
  f (afterSecondVertex r w (top 2)) = f (r 2).val
let corrected : Record → Configuration → Configuration := fun r w =>
  applyLayer (boundaryGates (r 2).val) (afterSecondVertex r w)
let B : Record → Matrix Configuration Configuration Complex := fun r out inp =>
  if selected r inp ∧ out = corrected r inp then 1 else 0
Fintype.card G = 6 ∧
Fintype.card Edge = 13 ∧
(∀ r : Representative,
  List.map (List.map ancillaDimension) (measurementLayers (parallelSchedule r)) =
    [[2, 2, 3]] ∧
  readoutFeedforwardStages (parallelSchedule r) = 1 ∧
  List.map List.length (correctionLayers (parallelSchedule r)) = [3] ∧
  (∀ layer ∈ measurementLayers (parallelSchedule r),
    List.Nodup (List.map Prod.fst layer)) ∧
  (∀ layer ∈ correctionLayers (parallelSchedule r),
    List.Nodup (List.map Prod.fst layer))) ∧
(∀ r : Record,
  List.map (List.map ancillaDimension) (measurementLayers (sequentialSchedule r)) =
    [[3], [3], [3]] ∧
  List.map List.length (correctionLayers (sequentialSchedule r)) = [3, 3, 3] ∧
  (∀ layer ∈ correctionLayers (sequentialSchedule r),
    List.Nodup (List.map Prod.fst layer))) ∧
(Finset.sum Finset.univ (fun r : Record => Matrix.conjTranspose (B r) * B r) =
  (1 : Matrix Configuration Configuration Complex))
```

Immediate internal dependencies: QutritCosetReadoutIsUnitary, TopVertexPotentialUpdate.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ParallelAndSequentialPreverificationResourceCounts.json), [proof](Proofs/ParallelAndSequentialPreverificationResourceCounts.lean), [compilation evidence](evidence/ParallelAndSequentialPreverificationResourceCounts-compile.json).

## KnownInputRetryCostAndWidthDependentYield: Known-input mean retry cost and width-dependent heralded yield

Main result; pending.

### Article

Section 3.3, unnumbered yield and retry-cost result — exact quotation from the matching article TeX:
“For repeatably preparable known resource inputs, independent repeats
of the parallel fast path have mean nine attempts. For an unknown
input the aborted state need not be recoverable, so that expected
retry cost is not a valid operational claim. On a width-$w$ analogue,
the all-identity internal-record fast path has acceptance
$3^{-(w-1)}$; it therefore provides no demonstrated asymptotic
parallel recovery advantage.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 3.15, p. 10:
“\label{def:parallel13}
In one simultaneous measurement layer, test $P_H$ on each of
$h_{0,2}$ and $h_{1,2}$ and measure the three-valued coarse coset
$Q_r$ on $h_{2,2}$. Accept only if the first two binary tests have
outcome ``pass''. For an accepted outcome $r$, apply the three
single-edge gates $T(r)$ in parallel. Its accepted physical branch is
\begin{equation}
 D_r=T(r)Q_{r,h_{2,2}}P_{H,h_{1,2}}P_{H,h_{0,2}}.
 \label{eq:D13}
\end{equation}
All other measurement outcomes mean abort; they do not authorize a
retry of an unknown input state.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Section 3.3, unnumbered yield and retry-cost result; p. 11; matching TeX english/physical-construction.tex, line 466. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=11)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Section 3.3, unnumbered yield/retry paragraph, p. 11, english/physical-construction.tex lines 466–472, in the original frozen article at https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=11 . I read that paragraph and the necessary defining passages for the lattice, normalized input encoding, coarse right-coset measurement, and parallel accept-or-abort branch. The local matching TeX is byte-for-byte identical to the frozen-commit TeX, SHA256 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280. Observed current project HEAD: 5f688461c29d660a5455d981c3423744499f1f6c. No portal endpoint is selected.

Defect check: I read the complete accessible local counterpart of input.defectReport, source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It reports no defective statement or missing correction for this exact original result, retains the 1/9 ideal parallel yield, and records no confirmed consulted-literature error. Thus the original article endpoint controls. I also consulted research/formalization-route-notes.md and research/width-yield-proof.md, the latter SHA256 56d5116fb14b2b9629309b1f9e424c12f25adcc703eca37b9008abcc108b70ef. These explicitly specify the width family and meaning of geometric retry cost; they supply conventions for the existing endpoint, rather than a replacement theorem. No individual proof step, counting bijection or example is added as a conclusion. Reading limits: the local matching TeX, report and research notes were accessible; I did not retrieve the live remote report or read the PDF directly. No missing correction is identified by the consulted report.

Width is represented as w=n+1, with n any natural number, so precisely all positive widths are covered. Edge n comprises 3(n+1) horizontal and 2n vertical edges; Potential n comprises 3n internal potentials. Fin.cases and Fin.lastCases fix every left potential to g and every right potential to identity. z assigns u_s*u_t inverse on each oriented edge, including vertical edges. VG is the actual uniform normalized potential-orbit encoding, with amplitude 1/sqrt(6^(3n)). At n=2 this is exactly the thirteen-edge input with amplitude 1/216. All finite domains and sums remain symbolic.

G is S3 as Equiv.Perm (Fin 3), with right-to-left permutation multiplication. Printed labels 1,2,3 become 0,1,2. H is exactly {identity,(0 1)} and R is the subtype of exactly {identity,(1 2),(0 2)}. R has no asserted group structure. rightCoset r is exactly H*r. preliminaryPass tests H-membership on the first n top horizontal edges. Q reads the last top edge's right coset; every r is retained after preliminary success. T right-multiplies all three rightmost horizontal labels by r inverse. D is precisely T*Q*preliminaryPass. For n=2, the two diagonal preliminary tests are the printed P_1*P_0. Configuration bases are orthonormal, matrices use output index first, and Matrix.conjTranspose is the actual complex Hilbert adjoint. No arbitrary encoding or assumed success law replaces these operators.

The first conjunct gives the actual Born success probability 1/3^n for every input density and every finite reference dimension d, including entangled inputs. It uses the trace of the sum of the actual unnormalized accepted physical branches, with each map lifted by the reference identity. Complex.partialOrder is the real nonnegative complex cone used by Matrix.PosSemidef; taking Complex.re gives the real Born probability. At n=0 (w=1) the preliminary tests are empty and the probability is one, with no distance assertion for this degenerate width. At n=2 (w=3) the probability is 1/9. No output distance or fault-tolerance conclusion from another endpoint is appended.

The second conjunct is the mean-nine-attempts statement, with independence explicit. For a fixed repeatably preparable known density input, trial models readouts from fresh independent preparations of that input. All trial maps are measurable, their family is independent, and each success-event probability is the actual physical successProbability at n=2. These are the independent-repeat assumptions, not an assumed mean or an assumed decoder property. For each sample, the ENNReal-valued tsum of the indicators of no success in the first k trials counts attempts INCLUDING the successful attempt: success on trial zero costs one attempt, success first on trial j costs j+1, and never succeeding costs infinity. Its nonnegative expectation is the actual lintegral, asserted equal to nine. Infinity is retained rather than silently assigning a finite attempt count when success never occurs.

The fresh-preparation interpretation restricts the retry conclusion to known repeatably preparable resources. Neither the independent trial hypotheses nor the expectation conclusion asserts a physical reset, copying operation or recovery channel for an unknown aborted quantum state. The article's warning about unknown inputs is retained as this operational scope restriction; it is not strengthened into a universal irrecoverability theorem. Likewise the stated width-dependent yield is preserved exactly; the prose observation of no demonstrated asymptotic parallel recovery advantage is not turned into a no-go theorem for other protocols. No noisy acceptance probability, decoder correctness, circuit-level fault distance, or noise resilience is assumed or concluded.

Owner conventions: input.request and source/quantum-foundations-direction.md (SHA256 9c5a9d405e19c5655845ea43f214cd641fe4ad63ce412819b8583e1ba7425a5a), with evidence/owner-quantum-foundations-extension.json, explicitly adopt finite-dimensional quantum mechanics, tensor composition, density operators and the Born/Kraus interpretation. These are physical conventions connecting the mathematical trace to an operational probability; they are not derived from subgroup algebra or supplied by new Lean axioms. This material owner clarification leaves the selected original endpoint unchanged and is not an article defect or an owner amendment of this statement. No amendment request ID for this endpoint was supplied or invented.

Validation: EndpointCheck.lean defines the Prop KnownInputRetryCostAndWidthDependentYield using exactly the returned expression. The shared-slot Lean check exited 0 without warnings or errors; its axiom audit reports only propext, Classical.choice and Quot.sound. This is statement elaboration, not a theorem proof, so value is null. The check used bash compile-with-slot.sh with the prescribed /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, followed by timeout --kill-after=8s 180s after slot acquisition, Lean v4.36.0-rc2 and -j1. No memory failure, compiler timeout, separate slot-wait expiry or repair was needed.

Specific imports: Mathlib.GroupTheory.Perm.Fin, Mathlib.Analysis.Complex.Order, Mathlib.Analysis.SpecialFunctions.Sqrt, Mathlib.LinearAlgebra.Matrix.ConjTranspose, Mathlib.LinearAlgebra.Matrix.Kronecker, Mathlib.LinearAlgebra.Matrix.PosDef, Mathlib.Probability.Independence.Basic and Mathlib.MeasureTheory.Integral.Lebesgue.Basic. Existing compiled Mathlib outputs were used at verified pin 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. Actual APIs include Equiv.Perm, Equiv.swap, Fin.cases, Fin.lastCases, Finset.sum/image, Real.sqrt, Matrix.conjTranspose/kronecker/trace/PosSemidef, ProbabilityTheory.iIndepFun, MeasureTheory.lintegral and ENNReal.ofReal. No Xiao or Physlib declaration is used or credited as a theorem supplier for this statement check. The existing prerequisite plan is unchanged; no new prerequisite ID, sorry, new axiom, native_decide, assumed correctness result or upstream rebuild is introduced. context.feedback is empty. All written files are confined to the temporary workspace. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem KnownInputRetryCostAndWidthDependentYield : letI : (p : Prop) → Decidable p := Classical.propDecidable
letI : PartialOrder Complex := Complex.partialOrder
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let Edge : Nat → Type := fun n =>
  Sum (Fin (n + 1) × Fin 3) (Fin n × Fin 2)
let Configuration : Nat → Type := fun n => Edge n → G
let Potential : Nat → Type := fun n => Fin n × Fin 3 → G
let vertexPotential : (n : Nat) → G → Potential n → Fin (n + 2) → Fin 3 → G :=
  fun n g q x y =>
    Fin.cases g (Fin.lastCases 1 (fun j : Fin n => q (j, y))) x
let z : (n : Nat) → G → Potential n → Configuration n := fun n g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    vertexPotential n g q (Fin.castSucc x) y *
      (vertexPotential n g q (Fin.succ x) y)⁻¹
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let VG : (n : Nat) → Matrix (Configuration n) G Complex := fun n out g =>
  (((Real.sqrt ((6 : Real) ^ (3 * n)))⁻¹ : Real) : Complex) *
    Finset.sum Finset.univ (fun q : Potential n =>
      if out = z n g q then 1 else 0)
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
let preliminaryPass : (n : Nat) → Matrix (Configuration n) (Configuration n) Complex :=
  fun n out inp =>
    if out = inp ∧ ∀ j : Fin n, inp (Sum.inl (Fin.castSucc j, 2)) ∈ H
    then 1 else 0
let Q : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp =>
    if out = inp ∧ inp (Sum.inl (Fin.last n, 2)) ∈ rightCoset (Subtype.val r)
    then 1 else 0
let boundaryAction : (n : Nat) → G → Configuration n → Configuration n :=
  fun n r cfg edge =>
    match edge with
    | Sum.inl (x, _) => if x = Fin.last n then cfg edge * r⁻¹ else cfg edge
    | Sum.inr _ => cfg edge
let T : (n : Nat) → G → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp => if out = boundaryAction n r inp then 1 else 0
let D : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r => T n (Subtype.val r) * Q n r * preliminaryPass n
let referenceVG : (n d : Nat) →
    Matrix (Fin d × Configuration n) (Fin d × G) Complex := fun n d =>
  Matrix.kronecker (1 : Matrix (Fin d) (Fin d) Complex) (VG n)
let referenceD : (n d : Nat) → R →
    Matrix (Fin d × Configuration n) (Fin d × Configuration n) Complex :=
  fun n d r => Matrix.kronecker (1 : Matrix (Fin d) (Fin d) Complex) (D n r)
let successProbability : (n d : Nat) →
    Matrix (Fin d × G) (Fin d × G) Complex → Real := fun n d ρ =>
  Complex.re (Matrix.trace (Finset.sum Finset.univ (fun r : R =>
    referenceD n d r *
      (referenceVG n d * ρ * Matrix.conjTranspose (referenceVG n d)) *
      Matrix.conjTranspose (referenceD n d r))))
(∀ (n d : Nat) (ρ : Matrix (Fin d × G) (Fin d × G) Complex),
  Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
  successProbability n d ρ = ((3 : Real) ^ n)⁻¹) ∧
(∀ (d : Nat) (ρ : Matrix (Fin d × G) (Fin d × G) Complex),
  Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
  MeasureTheory.IsProbabilityMeasure μ →
  ∀ trial : Nat → Ω → Bool,
  (∀ k : Nat, Measurable (trial k)) →
  ProbabilityTheory.iIndepFun trial μ →
  (∀ k : Nat, μ {ω : Ω | trial k ω = true} =
    ENNReal.ofReal (successProbability 2 d ρ)) →
  MeasureTheory.lintegral μ (fun ω : Ω =>
    tsum (fun k : Nat =>
      if ∀ j : Fin k, trial (Fin.val j) ω = false
      then (1 : ENNReal) else 0)) = (9 : ENNReal))

```

Immediate internal dependencies: ParallelProtectedEndpointPrototypeWithHonestCost, HeraldedVerificationContract.

Existing repository dependencies: none.

Immediate external dependencies: WidthRetryIndependentFiniteTails, WidthRetryLIntegralTsum, WidthRetryENNRealGeometricSeries (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/KnownInputRetryCostAndWidthDependentYield.json), [proof](Proofs/KnownInputRetryCostAndWidthDependentYield.lean), [compilation evidence](evidence/KnownInputRetryCostAndWidthDependentYield-compile.json).

## BinaryAbortRetainsNonidentityCosetCoherence: Example 4.2: Binary abort preserves coherence lost by a finer coset readout

Main result; compiled and axiom-checked.

### Article

Example 4.2 — exact quotation from the matching article TeX:
“The record $(1,0,b)$ aborts after the first layer and has Kraus operator
$F_{1,0,b}$. The record $(0,0,b,0^{15})$ accepts with Kraus
operator $PD_b$. A binary failure coherently retains both nonidentity
cosets; measuring them separately and forgetting the result would instead
dephase between them. Those are different abort instruments.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 3.15, p. 10:
“\label{def:parallel13}
In one simultaneous measurement layer, test $P_H$ on each of
$h_{0,2}$ and $h_{1,2}$ and measure the three-valued coarse coset
$Q_r$ on $h_{2,2}$. Accept only if the first two binary tests have
outcome ``pass''. For an accepted outcome $r$, apply the three
single-edge gates $T(r)$ in parallel. Its accepted physical branch is
\begin{equation}
 D_r=T(r)Q_{r,h_{2,2}}P_{H,h_{1,2}}P_{H,h_{0,2}}.
 \label{eq:D13}
\end{equation}
All other measurement outcomes mean abort; they do not authorize a
retry of an unknown input state.”

Hypotheses/conventions — Definition 4.1, p. 11:
“Write $B_0=P_H$, $B_1=I-P_H$, so bit zero means pass, and define
\[
 F_{i,j,r}=B_{i,h_{0,2}}B_{j,h_{1,2}}Q_{r,h_{2,2}},
 \qquad i,j\in\{0,1\},\quad r\in\mathcal R.
\]
The nine records with $(i,j)\ne(0,0)$ are preverification aborts.
For the other three records apply $T(r)$, then measure all fifteen
output checks $C_1,\ldots,C_{15}$ from Definition~\ref{def:two-encodings13}.
For a terminal failure-bit record $\kappa\in\{0,1\}^{15}$ put
\[
 \Pi_\kappa=\prod_{j=1}^{15}C_j^{1-\kappa_j}(I-C_j)^{\kappa_j}.
\]
Accept precisely $\kappa=0$, whose projector is $P=V_MV_M^*$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 4.2; p. 11; matching TeX english/complete-instrument.tex, line 17. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5); def:two-encodings13 = Definition 3.3 (pp. 6–7).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=11)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article source: Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), Example 4.2, page 11; https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=11 . Read the pinned PDF's Example 4.2 and Definition 4.1 on page 11, Definition 2.1 on page 2, the encoding formulas on page 6, Definition 3.11 on page 9 and Definition 3.15 on page 10. Also read the matching pinned english/complete-instrument.tex and the relevant english/physical-construction.tex definitions. PDF SHA256: 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. The article endpoint is authoritative; item.portal is null, so no Alphabeta portal substitution applies. This translates the selected example's statement and conventions, not Theorem 4.3's completeness assertion or its proof.

Checked input.defectReport through the complete local source/status-and-corrections.md, copied to this workspace with SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567; repository HEAD observed at that read was 3e795560f6f8f48f5e6e447a7302380754f433e8. It reports no confirmed literature error and supplies no correction to Example 4.2. Its qualification that the counted verifier's failed fine records can differ from the abstract joint PVM does not amend this example: the returned terminal operators use precisely the abstract joint PVM of Definition 4.1. Read research/formalization-route-notes.md, research/diagram-adjoint-conventions.md and source/quantum-foundations-direction.md. No necessary source was inaccessible and no missing correction was found. Linked sources were accessed as local repository snapshots rather than by live HTTP; the pinned PDF was extracted with PyMuPDF.

The expression retains the actual full thirteen-edge physical space in orthonormal group-basis coordinates, with matrices indexed by every Edge-to-G configuration. G is Equiv.Perm (Fin 3), whose multiplication composes right to left. The swaps 0/1, 1/2 and 0/2 are the article's a=(12), b=(23), c=(13). H={1,a}, representatives={1,b,c}, and rightCoset r is exactly H*r. Horizontal edges retain indices (x,y) in Fin 3 times Fin 3; vertical Fin 2 indices represent physical columns 1 and 2. top x is h_(x,2). These are the same group and right-coset conventions as prerequisite RightCosetPartitionAndPhasePreservingBranch. R is a set of representatives, with no assumed quotient-group structure.

PH and Q are the actual diagonal membership and coarse coset projectors. Bool false is bit zero/pass, and true is bit one/failure. B, F and D implement the displayed article formulas, with no normalization of individual branch operators. T acts on all three right-boundary horizontal edges by x maps to x*r inverse, as required by R^r, and acts identically elsewhere. Its matrix has output index first and input index second. P is the actual VM times its complex conjugate transpose. VM has coefficient 1/72 and sums exactly the six-potential configurations z(h,q) with both top potentials in H and all four lower potentials in G; it is not an arbitrary projector or an encoding hypothesized to satisfy the desired identity. The input encoding VG and the sequential branch do not occur in Example 4.2's assertion, so no code-input hypothesis or sequential-branch theorem is added.

The fifteen checks are specified explicitly: six diagonal flat-word projectors, six actual vertex subgroup averages (H at the two top vertices and G at the other four), and the three top-edge H-membership projectors. Vertex actions multiply outgoing labels on the left by s and incoming labels on the right by s inverse, including the vertical edges. The check list uses column-first order within each of the first two groups. Definition 4.1 does not fix an alternative enumeration. terminal bits is the ordered product of C or I-C for each of the fifteen failure bits. List.getD's fallback cannot contribute: the conclusion includes that checks has length 15 and every accessed index is in Fin 15. The accepted-record identity therefore compares the actual all-pass check product times D_b with the independently specified P*D_b; that identity is a conclusion, not an assumption.

Record has exactly the preverification abort triples (at least one binary failure) and the terminal records (r,bits), with the latter implicitly preceded by (0,0,r). Invalid preverification (0,0,r) leaves are excluded by the AbortRecord subtype. No terminal checks or boundary correction are applied on an abort leaf: its recordKraus is F directly. Thus abortRecord denotes exactly (1,0,b), and acceptRecord exactly (0,0,b,0^15). The first four record-related clauses assert their abort/accept classifications and the two Kraus operators in the selected example.

The binary abort map for the named record is F*rho*F adjoint. Refining the first binary failure into the two nonidentity right-coset outcomes and then forgetting that finer outcome gives fineKraus(b)*rho*fineKraus(b) adjoint plus the corresponding c term. There are no cross terms in this forgotten-outcome map. The equality F=fineKraus(b)+fineKraus(c), the universal cross-block entry assertion and the explicit inequality of the two maps state precisely the example's coherence/dephasing distinction. The universal entry assertion quantifies arbitrary operator matrices and every pair of configurations passing the other two measurements while lying in opposite nonidentity cosets on the first measured edge; hence it retains arbitrary complex phases, rather than testing only basis probabilities. The same basis gives genuine Hilbert adjoints through Matrix.conjTranspose, including coefficient conjugation. No diagram dual is substituted for an adjoint.

The normalized witness psi is (|configurationB>+|configurationC>)/sqrt(2): both configurations have top middle label e and top right label b; their top left labels are b and c, with every other edge label e. rho=psi*psi adjoint is thus a genuine positive pure-state density matrix, and the finite norm-one assertion is included. Binary abort leaves this rho intact, with cross entry 1/2, whereas the finer forgotten readout sets that entry to zero. These clauses make the endpoint's operational distinction explicit; they assert no input-code membership for the witness. The full configuration set and all matrix products and sums stay symbolic, with no expansion of 6^13 configurations. The finite-potential sum also stays symbolic, including its original H-membership conditions.

Material owner clarification from input.request: this endpoint concerns the ideal physical Kraus instrument and coherence of its abort outcome. It does not assert a circuit-level fault-tolerance theorem, encoded-distance theorem, noise resilience, correct decoder, or safe retry of an unknown input. The foundation direction records the adopted finite-dimensional quantum-mechanical Kraus/Born interpretation; the statement expresses its operator consequences and introduces no physical postulate as a new Lean axiom. These are scope clarifications, not defects attributed to the original article. No mathematical owner amendment applies and no amendment request ID was supplied or invented.

The internal endpoint ID BinaryAbortRetainsNonidentityCosetCoherence is the declaration name used by EndpointCheck.lean. The existing prerequisite plan is unchanged. FiniteProjectiveMeasurement's PVM/Luders convention is unfolded in the actual projectors and Kraus maps, rather than replaced by an assumed instrument identity. No new prerequisite IDs, helper-correctness hypotheses or external proof suppliers are introduced; ordinary future proof decomposition can remain local to this endpoint. context.feedback is empty, so there are no supplied rejection reasons to repair.

EndpointCheck.lean successfully elaborated the exact returned type as a proposition with the selected internal name. Its proposition-expression axiom audit reports only propext, Classical.choice and Quot.sound. This is statement elaboration, not a proof of the proposition; value is null. The final check used the prescribed compile-with-slot.sh and shared lock, Lean v4.36.0-rc2, -j1, and timeout --kill-after=8s 180s after slot acquisition, and exited 0 without warnings. Initial elaboration errors in local decidability and a sum-lambda type annotation were repaired before this final successful check. No memory failure, compiler timeout or separate slot-wait expiry occurred. No sorry, new axiom or native_decide occurs in the final statement or check. Specific imports were Mathlib.LinearAlgebra.Matrix.ConjTranspose, Mathlib.Basic.Complex.Basic, Mathlib.Analysis.Real.Sqrt, Mathlib.GroupTheory.Perm.Fin and Mathlib.Data.List.OfFn. All use existing compiled outputs, with no upstream rebuild. Checked Mathlib revision 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. Actual APIs include Matrix.conjTranspose, matrix multiplication, Equiv.Perm, Equiv.swap, Finset.image, Finset.sum, List.ofFn, List.prod, List.getD, Fin.castSucc, Fin.succ, Function.update and Real.sqrt. No Mackey-diagram or Physlib declaration is needed or claimed as a proved supplier for this statement check. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem BinaryAbortRetainsNonidentityCosetCoherence : let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let Representative := {r : G // r ∈ representatives}
let bR : Representative :=
  ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})⟩
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Operator := Matrix Configuration Configuration Complex
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let diagonal : (Configuration → Prop) → Operator := fun p x y =>
  @ite Complex (x = y ∧ p y) (Classical.propDecidable _) 1 0
let PH : Edge → Operator := fun e => diagonal (fun x => x e ∈ H)
let Q : G → Edge → Operator := fun r e =>
  diagonal (fun x => x e ∈ rightCoset r)
let B : Bool → Edge → Operator := fun bit e =>
  if bit then 1 - PH e else PH e
let F : Bool → Bool → Representative → Operator := fun i j r =>
  B i (top 0) * B j (top 1) * Q (Subtype.val r) (top 2)
let boundaryAction : G → Configuration → Configuration := fun r x edge =>
  match edge with
  | Sum.inl (j, _) => if j = 2 then x edge * r⁻¹ else x edge
  | Sum.inr _ => x edge
let T : Representative → Operator := fun r out inp =>
  if out = boundaryAction (Subtype.val r) inp then 1 else 0
let D : Representative → Operator := fun r =>
  T r * Q (Subtype.val r) (top 2) * PH (top 1) * PH (top 0)
let Potential := Fin 2 × Fin 3 → G
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let VM : Matrix Configuration {h : G // h ∈ H} Complex := fun out h =>
  (72 : Complex)⁻¹ * Finset.sum Finset.univ (fun q : Potential =>
    if q (0, 2) ∈ H ∧ q (1, 2) ∈ H ∧ out = z (Subtype.val h) q
    then 1 else 0)
let P : Operator := VM * Matrix.conjTranspose VM
let flatWord : Fin 3 → Fin 2 → Configuration → G := fun j y x =>
  if j = 0 then
    x (Sum.inl (0, Fin.castSucc y)) * x (Sum.inr (0, y)) *
      (x (Sum.inl (0, Fin.succ y)))⁻¹
  else if j = 1 then
    x (Sum.inl (1, Fin.castSucc y)) * x (Sum.inr (1, y)) *
      (x (Sum.inl (1, Fin.succ y)))⁻¹ * (x (Sum.inr (0, y)))⁻¹
  else
    x (Sum.inl (2, Fin.castSucc y)) *
      (x (Sum.inl (2, Fin.succ y)))⁻¹ * (x (Sum.inr (1, y)))⁻¹
let vertexAction : (Fin 2 × Fin 3) → G → Configuration → Configuration :=
  fun v s x edge =>
    match edge with
    | Sum.inl (j, y) =>
      if y = v.2 ∧ j = Fin.succ v.1 then s * x edge
      else if y = v.2 ∧ j = Fin.castSucc v.1 then x edge * s⁻¹
      else x edge
    | Sum.inr (j, y) =>
      if j = v.1 ∧ Fin.castSucc y = v.2 then s * x edge
      else if j = v.1 ∧ Fin.succ y = v.2 then x edge * s⁻¹
      else x edge
let vertexCheck : (Fin 2 × Fin 3) → Operator := fun v =>
  let subgroup : Finset G := if v.2 = 2 then H else Finset.univ
  (↑(Finset.card subgroup) : Complex)⁻¹ •
    Finset.sum subgroup (fun (s : G) => (show Operator from fun out inp =>
      if out = vertexAction v s inp then (1 : Complex) else 0))
let checks : List Operator :=
  List.flatMap (fun j : Fin 3 =>
    List.ofFn (fun y : Fin 2 => diagonal (fun x => flatWord j y x = 1)))
    (List.finRange 3) ++
  List.flatMap (fun j : Fin 2 =>
    List.ofFn (fun y : Fin 3 => vertexCheck (j, y))) (List.finRange 2) ++
  List.ofFn (fun j : Fin 3 => PH (top j))
let terminal : (Fin 15 → Bool) → Operator := fun bits =>
  List.prod (List.ofFn (fun j : Fin 15 =>
    let C := List.getD checks (Fin.val j) (1 : Operator)
    if bits j then 1 - C else C))
let AbortRecord := {record : Bool × Bool × Representative //
  record.1 = true ∨ record.2.1 = true}
let Record := Sum AbortRecord (Representative × (Fin 15 → Bool))
let accepted : Record → Prop := fun record =>
  match record with
  | Sum.inl _ => False
  | Sum.inr (_, bits) => bits = fun _ => false
let recordKraus : Record → Operator := fun record =>
  match record with
  | Sum.inl record =>
    F (Subtype.val record).1 (Subtype.val record).2.1 (Subtype.val record).2.2
  | Sum.inr (r, bits) => terminal bits * D r
let abortRecord : Record := Sum.inl ⟨(true, false, bR), Or.inl rfl⟩
let acceptRecord : Record := Sum.inr (bR, fun _ => false)
let fineKraus : G → Operator := fun s =>
  Q s (top 0) * PH (top 1) * Q b (top 2)
let binaryAbort : Operator → Operator := fun ρ =>
  F true false bR * ρ * Matrix.conjTranspose (F true false bR)
let fineAbort : Operator → Operator := fun ρ =>
  fineKraus b * ρ * Matrix.conjTranspose (fineKraus b) +
  fineKraus c * ρ * Matrix.conjTranspose (fineKraus c)
let selectedPair : Configuration → Configuration → Prop := fun x y =>
  x (top 0) ∈ rightCoset b ∧ y (top 0) ∈ rightCoset c ∧
  x (top 1) ∈ H ∧ y (top 1) ∈ H ∧
  x (top 2) ∈ rightCoset b ∧ y (top 2) ∈ rightCoset b
let configurationB : Configuration := fun e =>
  if e = top 0 ∨ e = top 2 then b else 1
let configurationC : Configuration := Function.update configurationB (top 0) c
let ψ : Configuration → Complex := fun x =>
  (((Real.sqrt 2 : Real) : Complex)⁻¹) *
    ((if x = configurationB then 1 else 0) +
     (if x = configurationC then 1 else 0))
let ρ : Operator := fun x y => ψ x * star (ψ y)
List.length checks = 15 ∧
¬ accepted abortRecord ∧ accepted acceptRecord ∧
recordKraus abortRecord = F true false bR ∧
recordKraus acceptRecord = P * D bR ∧
F true false bR = fineKraus b + fineKraus c ∧
(∀ (σ : Operator) (x y : Configuration), selectedPair x y →
  binaryAbort σ x y = σ x y ∧ fineAbort σ x y = 0) ∧
Finset.sum Finset.univ (fun x : Configuration => star (ψ x) * ψ x) = 1 ∧
binaryAbort ρ = ρ ∧
binaryAbort ρ configurationB configurationC = (1 / 2 : Complex) ∧
fineAbort ρ configurationB configurationC = 0 ∧
binaryAbort ρ ≠ fineAbort ρ ∧ binaryAbort ≠ fineAbort
```

Immediate internal dependencies: RightCosetPartitionAndPhasePreservingBranch, FiniteProjectiveMeasurement, LocalChecksSpecifyExactlyTheEndpointCodes.

Existing repository dependencies: none.

Immediate external dependencies: MathlibCommuteListProduct (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/BinaryAbortRetainsNonidentityCosetCoherence.json), [proof](Proofs/BinaryAbortRetainsNonidentityCosetCoherence.lean), [compilation evidence](evidence/BinaryAbortRetainsNonidentityCosetCoherence-compile.json).

## CompletePhysicalQuantumInstrument: Theorem 4.3: A complete physical quantum instrument

Main result; compiled and axiom-checked.

### Article

Theorem 4.3 — exact quotation from the matching article TeX:
“The nine preverification abort operators and the operators
$\Pi_\kappa D_r$, for all $r,\kappa$, satisfy Kraus completeness
on the full thirteen-edge Hilbert space. The ideal accepted branches on
the input code remain $V_MK_r/3$.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 3.15, p. 10:
“\label{def:parallel13}
In one simultaneous measurement layer, test $P_H$ on each of
$h_{0,2}$ and $h_{1,2}$ and measure the three-valued coarse coset
$Q_r$ on $h_{2,2}$. Accept only if the first two binary tests have
outcome ``pass''. For an accepted outcome $r$, apply the three
single-edge gates $T(r)$ in parallel. Its accepted physical branch is
\begin{equation}
 D_r=T(r)Q_{r,h_{2,2}}P_{H,h_{1,2}}P_{H,h_{0,2}}.
 \label{eq:D13}
\end{equation}
All other measurement outcomes mean abort; they do not authorize a
retry of an unknown input state.”

Hypotheses/conventions — Definition 4.1, p. 11:
“Write $B_0=P_H$, $B_1=I-P_H$, so bit zero means pass, and define
\[
 F_{i,j,r}=B_{i,h_{0,2}}B_{j,h_{1,2}}Q_{r,h_{2,2}},
 \qquad i,j\in\{0,1\},\quad r\in\mathcal R.
\]
The nine records with $(i,j)\ne(0,0)$ are preverification aborts.
For the other three records apply $T(r)$, then measure all fifteen
output checks $C_1,\ldots,C_{15}$ from Definition~\ref{def:two-encodings13}.
For a terminal failure-bit record $\kappa\in\{0,1\}^{15}$ put
\[
 \Pi_\kappa=\prod_{j=1}^{15}C_j^{1-\kappa_j}(I-C_j)^{\kappa_j}.
\]
Accept precisely $\kappa=0$, whose projector is $P=V_MV_M^*$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Theorem 4.3; p. 11; matching TeX english/complete-instrument.tex, line 24. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5); def:two-encodings13 = Definition 3.3 (pp. 6–7).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=11)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article source: Theorem 4.3, “A complete physical quantum instrument,” p. 11, https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=11 . I read the matching english/complete-instrument.tex, especially the theorem beginning at line 24 and Definition 4.1, and the necessary conventions in english/diagram-maps.tex and english/physical-construction.tex (Definitions 2.1, 3.1, 3.3, 3.11 and 3.15). The current local complete-instrument.tex has SHA256 964eb6967c8ab57a2db2e373e65654f51f19fd43a055a77c2b973953c1e94db1; physical-construction.tex has SHA256 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280. Both were compared byte-for-byte with their files at the original frozen article commit 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1 and match. Observed project HEAD is 5f688461c29d660a5455d981c3423744499f1f6c. These matching TeX passages are article sources; no portal endpoint was selected or supplied.

Defect check: I read the entire local counterpart of input.defectReport, source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It reports no defective statement or missing correction for this exact theorem and retains the full instrument completion. Its distinction between failed fine records of the counted verifier implementation and the abstract joint-projector completion is preserved: this endpoint uses the fifteen-check joint Lüders completion from Definition 4.1. It makes no assertion that another implementation has identical rejected branches. No correction to the endpoint is required by the consulted report. All necessary local source counterparts were accessible; the PDF and live remote source/status URLs were not fetched directly. No external-literature result was consulted or substituted.

Conventions: G is Equiv.Perm (Fin 3), with right-to-left composition. The article's permutation labels 1,2,3 become 0,1,2. H is exactly {1,(0 1)} and R is the subtype of {1,(1 2),(0 2)}, without any quotient-group structure. M indexes H. J sends the orthonormal basis vector h to h*r, and K is its actual complex Hilbert adjoint, Matrix.conjTranspose J. Matrices have output row and input column, in orthonormal group/configuration bases. E has nine horizontal and four vertical edges; the internal x coordinate is shifted by one for vertical edges and potentials. C is the entire configuration basis E → G, including off-code configurations. No code-space hypothesis limits the completeness equality.

The z, VG and VM formulas retain all thirteen oriented edges, the six-potential domain, amplitudes 1/216 and 1/72, and exactly the two top-potential H restrictions for VM. The flux words, incident-edge vertex actions, subgroup averages and top-edge membership operators are the actual article formulas. The terminal outputChecks comprise six flatness projectors, six vertex averages (H at the two top vertices and G at the other four), and three top-edge H tests. checkOrder explicitly lists each once: faces in x-then-y order, vertices in x-then-y order, then memberships in x order. This assigns the article's C_1,...,C_15, whose mutual commutation makes the enumeration immaterial. TerminalRecord = O → Fin 2 is exactly a fifteen-bit failure record. terminal κ is their ordered product, using C_i for bit zero and I-C_i for bit one, equivalent to the printed exponent convention. Zero is the all-pass record. Zero terminal projectors and zero-probability records remain included.

binary uses pass=0 and fail=1, with fail operator I-P_H, so it retains coherence between the two nonidentity cosets. preverification is exactly F_(i,j,r) in the printed product order. abortPairs excludes only (0,0); summing those three pairs over the three r gives the nine preverification abort effects. cosetProjector is the actual H*r selector on h_(2,2). T right-multiplies all three rightmost horizontal labels by r inverse and leaves every other edge fixed. D = T(r) Q_r P_(H,h_(1,2)) P_(H,h_(0,2)), in the printed operator order.

The first conjunct is precisely the sum of F-adjoint F over all nine abort records plus the sum of (Pi_κ D_r)-adjoint (Pi_κ D_r) over every r and every terminal bit record, equal to the identity on the full physical register. The second conjunct is precisely Pi_0 D_r VG = (1/3) VM K_r for every r. Thus it states the ideal accepted physical branches on the input code. Intermediate completeness identities, commutation arguments, resource counts, distance claims and separate channel/Born theorems are not appended as conclusions or assumed as hypotheses. Only the selected theorem and its defining setup are translated.

Applied input.request's distinction among ideal coherence, microscopic implementation, encoded distance and circuit-level fault tolerance. Also read the material owner clarification source/quantum-foundations-direction.md (SHA256 9c5a9d405e19c5655845ea43f214cd641fe4ad63ce412819b8583e1ba7425a5a) and evidence/owner-quantum-foundations-extension.json. Standard finite-dimensional quantum mechanics and the Born/Kraus interpretation are adopted physical conventions, not consequences of subgroup algebra or new Lean axioms. That clarification explicitly preserves the original mathematical core; it does not amend Theorem 4.3 or establish noisy-verifier resilience or decoder correctness. No amendment request ID for this endpoint is supplied, and none is invented.

Validation: EndpointCheck.lean elaborated exactly the returned expression as the Prop-valued declaration CompletePhysicalQuantumInstrument, using the internal item ID. The final compilation exited 0 without warnings or errors; its declaration axiom audit reports only propext, Classical.choice and Quot.sound. This checks the statement expression, not a proof of the theorem; value is null. Every Lean invocation used the required shared compile-with-slot.sh wrapper and lock, timeout --kill-after=8s 180s starting after slot acquisition, Lean v4.36.0-rc2 and -j1. An unused inputChecks binding was removed after the first successful elaboration; the revised expression passed the final check. There was no memory failure, compiler timeout or separate slot-wait expiry. All finite domains, sums, filters and products remain symbolic; the physical configuration space was not enumerated.

Specific imports used were Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic and Mathlib.LinearAlgebra.Matrix.ConjTranspose. Mathlib's actual checkout pin was verified as 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0; existing compiled outputs were reused without rebuilding upstream. APIs actually used include Equiv.Perm, Equiv.swap, Fin.castSucc, Fin.succ, Finset.image/filter/sum/card, List.ofFn/flatten/map/prod and Matrix.conjTranspose with ordinary matrix arithmetic. No Xiao or Physlib declaration is used as a proof supplier for this statement elaboration. No prerequisites were added, no plan was changed, and no proof-supplier claim is made. context.feedback is empty. Only this temporary workspace was written; no agents were spawned and no remote repository was modified. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem CompletePhysicalQuantumInstrument : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
let B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
let avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
let membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
let outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix C G Complex := fun c g =>
  (1 / 216 : Complex) *
    Finset.sum Finset.univ (fun q : Q => if c = z g q then 1 else 0)
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let Operator := Matrix C C Complex
let J : R → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * Subtype.val r then 1 else 0
let K : R → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let cosetProjector : R → Operator := fun r out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset (Subtype.val r)
  then 1 else 0
let binary : Fin 2 → Fin 3 → Operator := fun i x =>
  if i = 0 then membership x else 1 - membership x
let preverification : (Fin 2 × Fin 2) → R → Operator := fun ij r =>
  binary ij.1 0 * binary ij.2 1 * cosetProjector r
let boundaryAction : G → C → C := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let D : R → Operator := fun r =>
  T (Subtype.val r) * cosetProjector r * membership 1 * membership 0
let checkOrder : List O :=
  List.flatten (List.ofFn (fun x : Fin 3 =>
    List.ofFn (fun y : Fin 2 => (Sum.inl (Sum.inl (x, y)) : O)))) ++
  List.flatten (List.ofFn (fun x : Fin 2 =>
    List.ofFn (fun y : Fin 3 => (Sum.inl (Sum.inr (x, y)) : O)))) ++
  List.ofFn (fun x : Fin 3 => (Sum.inr x : O))
let TerminalRecord := O → Fin 2
let terminal : TerminalRecord → Operator := fun κ =>
  List.prod (List.map (fun i =>
    if κ i = 0 then outputChecks i else 1 - outputChecks i) checkOrder)
let abortPairs : Finset (Fin 2 × Fin 2) :=
  Finset.filter (fun ij => ij ≠ (0, 0)) Finset.univ
(Finset.sum abortPairs (fun ij =>
    Finset.sum Finset.univ (fun r : R =>
      Matrix.conjTranspose (preverification ij r) * preverification ij r)) +
  Finset.sum Finset.univ (fun r : R =>
    Finset.sum Finset.univ (fun κ : TerminalRecord =>
      Matrix.conjTranspose (terminal κ * D r) * (terminal κ * D r))) =
  (1 : Operator)) ∧
(∀ r : R,
  terminal (fun _ => 0) * D r * VG = (1 / 3 : Complex) • (VM * K r))

```

Immediate internal dependencies: LocalChecksSpecifyExactlyTheEndpointCodes, ParallelProtectedEndpointPrototypeWithHonestCost, FiniteQuantumInstrument, FiniteProjectiveMeasurement.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixPositiveCongruence, MathlibMatrixKroneckerComposition, MathlibMatrixKroneckerAdjoint, MathlibMatrixTraceCyclicity, MathlibMatrixAdjointProduct (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/CompletePhysicalQuantumInstrument.json), [proof](Proofs/CompletePhysicalQuantumInstrument.lean), [compilation evidence](evidence/CompletePhysicalQuantumInstrument-compile.json).

## CompleteInstrumentRecordTree: Example 4.4: The formal complete-instrument record tree

Main result; pending.

### Article

Example 4.4 — exact quotation from the matching article TeX:
“The formal terminal record tree has $9+3\cdot2^{15}$ leaves, some
possibly zero. Only three leaves are accepted. It is not necessary to
assume that arbitrary off-code states lie in any endpoint code to make
this a trace-preserving physical instrument.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 3.15, p. 10:
“\label{def:parallel13}
In one simultaneous measurement layer, test $P_H$ on each of
$h_{0,2}$ and $h_{1,2}$ and measure the three-valued coarse coset
$Q_r$ on $h_{2,2}$. Accept only if the first two binary tests have
outcome ``pass''. For an accepted outcome $r$, apply the three
single-edge gates $T(r)$ in parallel. Its accepted physical branch is
\begin{equation}
 D_r=T(r)Q_{r,h_{2,2}}P_{H,h_{1,2}}P_{H,h_{0,2}}.
 \label{eq:D13}
\end{equation}
All other measurement outcomes mean abort; they do not authorize a
retry of an unknown input state.”

Hypotheses/conventions — Definition 4.1, p. 11:
“Write $B_0=P_H$, $B_1=I-P_H$, so bit zero means pass, and define
\[
 F_{i,j,r}=B_{i,h_{0,2}}B_{j,h_{1,2}}Q_{r,h_{2,2}},
 \qquad i,j\in\{0,1\},\quad r\in\mathcal R.
\]
The nine records with $(i,j)\ne(0,0)$ are preverification aborts.
For the other three records apply $T(r)$, then measure all fifteen
output checks $C_1,\ldots,C_{15}$ from Definition~\ref{def:two-encodings13}.
For a terminal failure-bit record $\kappa\in\{0,1\}^{15}$ put
\[
 \Pi_\kappa=\prod_{j=1}^{15}C_j^{1-\kappa_j}(I-C_j)^{\kappa_j}.
\]
Accept precisely $\kappa=0$, whose projector is $P=V_MV_M^*$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 4.4; p. 11; matching TeX english/complete-instrument.tex, line 30. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5); def:two-encodings13 = Definition 3.3 (pp. 6–7).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=11)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Example 4.4, p. 11, “The formal terminal record tree,” in Heralded boundary restriction on a thirteen-edge S_3 quantum code. Source: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=11 . Read the matching english/complete-instrument.tex, especially Example 4.4 and Definition 4.1, and the necessary operator conventions in english/physical-construction.tex and english/diagram-maps.tex. The local complete-instrument.tex and physical-construction.tex were compared byte-for-byte with the frozen article commit 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1 and match. Their SHA256 hashes are respectively 964eb6967c8ab57a2db2e373e65654f51f19fd43a055a77c2b973953c1e94db1 and 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280. These matching TeX passages supply the article endpoint; no portal endpoint was selected. Direct PDF text extraction was unavailable because pdftotext is not installed; the PDF was not directly read.

Defect report: fetched the live raw counterpart of input.defectReport, https://raw.githubusercontent.com/Alphabeta-Math/s3-young-boundary-recovery-lean/main/source/status-and-corrections.md , and read its identical local counterpart in full. SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. No defective statement or missing correction is reported for this exact example. The report preserves the full instrument completion and distinguishes its abstract joint-projector rejected records from the counted implementation's fine rejected records. Relevant research checks in research/diagram-bridge/BINARY_INSTRUMENT_REVIEW.md and ENGLISH_REVIEW.md agree on the formal record count and that distinction. No missing correction was identified, and the article endpoint is retained.

The setup uses the actual physical operators, not an arbitrary assumed complete family. G is S3 as Equiv.Perm (Fin 3), with right-to-left composition. Printed permutation labels 1,2,3 become 0,1,2. H is exactly {identity,(0 1)}. R is the subtype of {identity,(1 2),(0 2)}, with no group structure assumed. rightCoset r is H*r. E consists of nine horizontal and four vertical oriented edges. Internal vertex and vertical-edge x coordinates are shifted down by one. C is the entire configuration basis E → G, including arbitrary off-code configurations. Configuration bases are orthonormal; matrix indices are output first, input second; Matrix.conjTranspose is the complex Hilbert adjoint.

The six explicit flux words and six actual incident-edge gauge averages define the terminal checks, together with the three top-edge H-membership projectors. The two top vertices average over H, and the other four over G. O has precisely fifteen entries. checkOrder lists the six faces, six vertices and three memberships once each; it chooses an enumeration of the article's mutually commuting C_j. TerminalRecord is the entire fifteen-bit function space. terminal κ is the printed product, using C_j when κ_j=0 and I-C_j otherwise. binary uses pass=0 and fail=1; its failure is the coherent complement I-P_H. The first-layer abort operator is exactly F_(i,j,r). T(r) right-multiplies every rightmost horizontal edge by r inverse. D(r) has precisely the article's T(r) Q_r P_(H,h_(1,2)) P_(H,h_(0,2)) order.

Leaf is the disjoint union of preverification abort records ((i,j)≠(0,0),r) and all terminal records (r,κ) following preliminary success. Its Kraus map is respectively F_(i,j,r) or Pi_κ D_r. Every formal record remains present, even if its operator is zero. No filter removes impossible or zero-probability leaves. accepted selects precisely the terminal records with κ=0; no preverification abort is accepted. The first two conjuncts assert exactly the total count 9+3*2^15 and accepted count three. The final conjunct asserts trace preservation of the sum of these actual Kraus branches for every matrix on the full physical register. This is the mathematical meaning of trace preservation; it includes every density operator and imposes no endpoint-code assumption on off-code inputs. The finite Kraus form specifies the quantum operations. No individual completeness-proof step, accepted logical branch identity, success probability, resource count, distance or fault theorem is appended as a conclusion.

Owner conventions: applied input.request's distinction between ideal coherence, microscopic operations, encoded distance and circuit-level fault distance, without assuming noise resilience or decoder correctness. Read source/quantum-foundations-direction.md (SHA256 9c5a9d405e19c5655845ea43f214cd641fe4ad63ce412819b8583e1ba7425a5a) and evidence/owner-quantum-foundations-extension.json. This material owner clarification adopts finite-dimensional quantum mechanics, tensor composition, density operators and the Born/Kraus interpretation as physical conventions; they are not derived from subgroup algebra or introduced as new Lean axioms. It expressly preserves the original mathematical endpoints. It does not amend Example 4.4, and no amendment request ID for this endpoint was supplied or invented. This is the ideal abstract instrument, with no additional noisy-verifier claim.

Validation: EndpointCheck.lean defines the Prop CompleteInstrumentRecordTree, using the internal prerequisite ID as its declaration name and exactly the returned type expression. The final shared-slot Lean check exited 0, with no warnings or errors; its axiom audit reports only propext, Classical.choice and Quot.sound. This validates statement elaboration, not a proof, so value is null. The initial check lacked the Matrix.Trace import and failed with unknown Matrix.trace; adding that specific import repaired the issue without changing the expression. Both Lean invocations used the required compile-with-slot.sh wrapper, /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, timeout --kill-after=8s 180s after slot acquisition, Lean v4.36.0-rc2 and -j1. There was no memory failure, compiler timeout or separate slot-wait expiry.

Specific imports: Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic, Mathlib.LinearAlgebra.Matrix.ConjTranspose and Mathlib.LinearAlgebra.Matrix.Trace. Existing compiled Mathlib outputs were reused at verified pin 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. Actual APIs include Equiv.Perm, Equiv.swap, Fin.castSucc, Fin.succ, Finset.image/card/filter/sum, Fintype.card, List.ofFn/flatten/map/prod, Matrix.conjTranspose and Matrix.trace. The earlier CompletePhysicalQuantumInstrument translation supplies consistent notation, but its theorem is not assumed as an input hypothesis or claimed as proved here. No Xiao or Physlib theorem is used as a proof supplier in this statement elaboration. No new prerequisite IDs or plan items, sorry, new axioms, native_decide or upstream rebuild were introduced. context.feedback is empty. All writes are confined to this temporary workspace; no agents were spawned and no remote repository was modified. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem CompleteInstrumentRecordTree : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let V := Fin 2 × Fin 3
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
let B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
let avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
let membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
let outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let Operator := Matrix C C Complex
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let cosetProjector : R → Operator := fun r out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset (Subtype.val r)
  then 1 else 0
let binary : Fin 2 → Fin 3 → Operator := fun i x =>
  if i = 0 then membership x else 1 - membership x
let preverification : (Fin 2 × Fin 2) → R → Operator := fun ij r =>
  binary ij.1 0 * binary ij.2 1 * cosetProjector r
let boundaryAction : G → C → C := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let D : R → Operator := fun r =>
  T (Subtype.val r) * cosetProjector r * membership 1 * membership 0
let checkOrder : List O :=
  List.flatten (List.ofFn (fun x : Fin 3 =>
    List.ofFn (fun y : Fin 2 => (Sum.inl (Sum.inl (x, y)) : O)))) ++
  List.flatten (List.ofFn (fun x : Fin 2 =>
    List.ofFn (fun y : Fin 3 => (Sum.inl (Sum.inr (x, y)) : O)))) ++
  List.ofFn (fun x : Fin 3 => (Sum.inr x : O))
let TerminalRecord := O → Fin 2
let terminal : TerminalRecord → Operator := fun κ =>
  List.prod (List.map (fun i =>
    if κ i = 0 then outputChecks i else 1 - outputChecks i) checkOrder)
let AbortPair := {ij : Fin 2 × Fin 2 // ij ≠ (0, 0)}
let Leaf := Sum (AbortPair × R) (R × TerminalRecord)
let accepted : Leaf → Prop := fun leaf =>
  match leaf with
  | Sum.inl _ => False
  | Sum.inr (_, κ) => κ = (fun _ => 0)
let kraus : Leaf → Operator := fun leaf =>
  match leaf with
  | Sum.inl (ij, r) => preverification (Subtype.val ij) r
  | Sum.inr (r, κ) => terminal κ * D r
(Fintype.card Leaf = 9 + 3 * 2 ^ 15) ∧
(Finset.card (Finset.filter accepted (Finset.univ : Finset Leaf)) = 3) ∧
(∀ X : Operator,
  Matrix.trace (Finset.sum Finset.univ (fun leaf : Leaf =>
    kraus leaf * X * Matrix.conjTranspose (kraus leaf))) = Matrix.trace X)

```

Immediate internal dependencies: CompletePhysicalQuantumInstrument.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/CompleteInstrumentRecordTree.json), [proof](Proofs/CompleteInstrumentRecordTree.lean), [compilation evidence](evidence/CompleteInstrumentRecordTree-compile.json).

## DedicatedAncillaFaultAndExcludedCommonControl: Example 5.2: Covered dedicated-ancilla faults and excluded noncanonical fanout faults

Main result; compiled and axiom-checked.

### Article

Example 5.2 — exact quotation from the matching article TeX:
“A faulty interaction of one data edge with its dedicated measurement ancilla,
followed by an arbitrary announced valid trit, gives a one-edge instrument and
is covered. A common controller substituting the noncanonical group element
$ar$ for $r$ on all three final correction gates is not covered; it produces
the undetected logical fault exhibited below.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 4.1, p. 11:
“Write $B_0=P_H$, $B_1=I-P_H$, so bit zero means pass, and define
\[
 F_{i,j,r}=B_{i,h_{0,2}}B_{j,h_{1,2}}Q_{r,h_{2,2}},
 \qquad i,j\in\{0,1\},\quad r\in\mathcal R.
\]
The nine records with $(i,j)\ne(0,0)$ are preverification aborts.
For the other three records apply $T(r)$, then measure all fifteen
output checks $C_1,\ldots,C_{15}$ from Definition~\ref{def:two-encodings13}.
For a terminal failure-bit record $\kappa\in\{0,1\}^{15}$ put
\[
 \Pi_\kappa=\prod_{j=1}^{15}C_j^{1-\kappa_j}(I-C_j)^{\kappa_j}.
\]
Accept precisely $\kappa=0$, whose projector is $P=V_MV_M^*$.”

Hypotheses/conventions — Definition 5.1, p. 12:
“All recorded coset labels are canonical valid symbols in $\mathcal R$. Classical
processing is reliable and applies each recorded symbol consistently to the
corresponding complete gauge transformation or three-edge right-boundary
correction. The sequential reference has nine elementary one-edge data gates; the parallel fast path has three. A single
fault before terminal verification is either:
\begin{enumerate}
\item an arbitrary quantum operation on one data edge at any time, including
between the one-edge gates comprising a gauge transformation; or
\item replacement of one coarse-coset measurement by an arbitrary one-edge
quantum instrument, with any valid recorded symbol in $\mathcal R$.
\end{enumerate}
Each instrument Kraus operator and its inaccessible environment are included.
A valid-symbol readout substitution is a special case of the second item.
The terminal local checks are ideal, and $P=V_MV_M^*$ denotes their all-pass projector. In the counterexample below $a=(12)$ is the nonidentity element of $H$. A shared controller fault affecting
several data gates is excluded unless it is precisely the consistent
valid-symbol substitution just described.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 5.2; p. 12; matching TeX english/fault-certificate.tex, line 21. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5); def:two-encodings13 = Definition 3.3 (pp. 6–7).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=12)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article Example 5.2, p. 12, english/fault-certificate.tex:21–27: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=12 . Its conventions are Definition 5.1 and Definitions 2.1, 3.1, 3.3, 3.11 and 4.1, quoted in item.article.statement. Read the local PDF page and matching TeX, the local definitions of the physical configuration and boundary correction, and the common-controller passage in english/fault-certificate.tex. The local PDF and fault-certificate TeX have SHA256 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1 and 403c1fee84243d5ec2c7b51f7e9ba9aed0ceebd516eeb45d153928ac98a53d37, respectively, matching evidence/english-freeze.json; neither differs from the cited article revision.

Checked input.defectReport through its complete local counterpart source/status-and-corrections.md at repository HEAD 5838db5ec57250a8a710c5373972b48db0d59924, SHA256 bea117772d2f65500c17b92d585cbba60a0600ebbf9ae67843f505323837baff. Also read research/fault-testing/ENGLISH_REVIEW.md, particularly its noise-model and common-controller sections. No statement defect or missing correction is reported for this exact endpoint. The review explicitly confirms dedicated-ancilla coverage only when the interaction touches that one data edge, and confirms the noncanonical shared-command counterexample. Its editorial correction to a different example's symbol was already incorporated in the frozen article and does not amend Example 5.2. No required source was inaccessible; remote URLs were not independently fetched because the matching local sources were available. Retain the original article endpoint; no portal substitution or material owner amendment applies, and no owner amendment request ID was supplied.

G is the actual permutation group on three points. Fin 3 point labels 0,1,2 represent article labels 1,2,3; multiplication is right-to-left composition. H={1,a} and R={1,b,c} are exactly the specified subgroup carrier and canonical representative set. Trit is the subtype of valid representatives, without assuming R has a group operation. Logical is the two-element subgroup carrier. Edge has precisely nine horizontal and four vertical edges. Internal column indices 0,1 represent article columns 1,2; row and horizontal-column indices keep their article values. z is the actual oriented potential configuration, with the article's order of multiplication, fixed left potential g and fixed right potential 1. mixedTuples retains arbitrary G potentials at the four lower vertices and H potentials at the two top vertices. bM and VM are exactly the normalized output encoding with coefficient 1/72. Complex coordinate functions represent the orthonormal group and configuration bases; Star.star is coefficient conjugation.

The first conjunct translates 'gives a one-edge instrument and is covered' in finite Kraus coordinates. A is an arbitrary finite dedicated-ancilla basis, eta is any normalized preparation, and I retains the arbitrary inaccessible environment/Kraus index. L is an arbitrary joint data-edge/ancilla instrument indexed by a valid announced trit and I. Its sole operator hypothesis is total Kraus completeness, written entrywise. No unitarity, noiseless interaction, truthful coset report, diagonal form, or ideal-projector hypothesis is imposed. M is its actual ancilla-contracted family, with every final ancilla index retained. The conclusions assert Kraus completeness of M and exact equality of the induced full-patch Kraus kernels with oneEdge e (M r i t), for every edge, reported symbol and environment/ancilla index. oneEdge is explicitly M on that data edge tensored with identity on the other twelve edges. Thus the induced outcome map is the completely positive map X |-> sum_(i,t) M_(r,i,t) X M_(r,i,t)^dagger, and the sum over valid reports is trace preserving. This is precisely the arbitrary one-edge measurement-replacement class of Definition 5.1. Finite Kraus coordinates implement the prerequisite FiniteKrausRepresentation definition directly; there is no added prerequisite declaration or assumed recovery theorem. Finite index sets may be empty, with no artificial nonemptiness hypothesis; normalization/completeness handle those boundary cases. Mixed preparations and classical randomness can be purified into the retained finite ancilla/environment indices, as usual for a finite-dimensional data operation.

The remaining conjuncts translate the excluded shared-controller example. T r is the full three-rightmost-edge correction, defined on amplitudes by pullback: its action on basis labels is x |-> x*r^(-1). Consequently T(a*r) is the actual substituted correction, and the stated composition equality compares it with the canonical T r followed by the extra T a. Every a*r is outside R, so this command is excluded by the model's canonical-valid-symbol and reliable-consistent-classical-processing convention. It acts on all three final data gates. The final conjuncts explicitly state that the extra operation sends each encoded |h> to the encoded |h*a>, passes the ideal terminal all-pass operator P, and has no common scalar action on the retained qubit. P is defined as VM VM^dagger in the stated orthonormal coordinates, rather than assumed to accept a proposed faulty vector. Arbitrary logical amplitudes are quantified. This is the undetected logical fault referenced in the selected example; no Bell-state example, intermediate proof steps, or general single-fault certificate is separately translated.

input.request's physical scope is preserved: the ancilla operation occurs before terminal verification, the terminal all-pass test is the ideal P, and the permitted classical processing uses canonical valid symbols consistently. The counterexample intentionally violates that shared-controller convention. The expression makes no claim about noisy terminal verification, guaranteed acceptance under noise, decoder correctness, encoded distance, circuit fault distance, or a threshold. These are source scope conventions, not newly invented article defects or owner amendments.

EndpointCheck.lean successfully elaborated this exact expression as DedicatedAncillaFaultAndExcludedCommonControl : Prop, using Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic and Mathlib.Algebra.BigOperators.Field. The final check used the prescribed shared compilation-slot wrapper, Lean v4.36.0-rc2 and -j1, with the 180-second compiler timeout placed after slot acquisition; it exited 0 without warnings. The recursive axiom audit lists only propext, Classical.choice and Quot.sound. Existing compiled outputs were used without rebuilding upstream. This validates the statement expression and its local definitions, not a proof of the theorem. Actual infrastructure use is Mathlib's permutations, finite sets and sums, and complex conjugation/arithmetic, at pin 048fffa1dbcd080d3058fab41d8c188168595c22 under Apache-2.0. No Mackey-diagram supplier is needed for this endpoint. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem DedicatedAncillaFaultAndExcludedCommonControl : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let Trit := {r : G // r ∈ R}
let Logical := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Q := Fin 2 × Fin 3 → G
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let z : G → Q → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let bM : Logical → Configuration → Complex := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if z (Subtype.val h) q = d then (1 : Complex) else 0)
let VM : (Logical → Complex) → Configuration → Complex := fun φ d =>
  Finset.sum Finset.univ (fun h => φ h * bM h d)
let P : (Configuration → Complex) → Configuration → Complex := fun ψ d =>
  Finset.sum Finset.univ (fun h => bM h d *
    Finset.sum Finset.univ (fun d' => Star.star (bM h d') * ψ d'))
let T : G → (Configuration → Complex) → Configuration → Complex := fun r ψ d =>
  ψ (fun e => match e with
    | Sum.inl (x, _) => if x = 2 then d e * r else d e
    | Sum.inr _ => d e)
let oneEdge : Edge → (G → G → Complex) →
    Configuration → Configuration → Complex := fun e M d d' =>
  if ∀ f : Edge, f ≠ e → d f = d' f then M (d e) (d' e) else 0
((∀ (A I : Type) [Fintype A] [Fintype I]
    (η : A → Complex)
    (L : Trit → I → (G × A) → (G × A) → Complex),
    Finset.sum Finset.univ (fun t => Star.star (η t) * η t) = 1 →
    (∀ p q : G × A,
      Finset.sum Finset.univ (fun r : Trit =>
        Finset.sum Finset.univ (fun i : I =>
          Finset.sum Finset.univ (fun u : G × A =>
            Star.star (L r i u p) * L r i u q))) =
        if p = q then (1 : Complex) else 0) →
    let M : Trit → I → A → G → G → Complex := fun r i t x y =>
      Finset.sum Finset.univ (fun s : A => L r i (x, t) (y, s) * η s)
    (∀ x y : G,
      Finset.sum Finset.univ (fun r : Trit =>
        Finset.sum Finset.univ (fun i : I =>
          Finset.sum Finset.univ (fun t : A =>
            Finset.sum Finset.univ (fun u : G =>
              Star.star (M r i t u x) * M r i t u y)))) =
        if x = y then (1 : Complex) else 0) ∧
    (∀ (e : Edge) (r : Trit) (i : I) (t : A)
        (d d' : Configuration),
      Finset.sum Finset.univ (fun s : A =>
        (if ∀ f : Edge, f ≠ e → d f = d' f
         then L r i (d e, t) (d' e, s) else 0) * η s) =
        oneEdge e (M r i t) d d')) ∧
  (∀ r : G, r ∈ R →
    a * r ∉ R ∧
    (∀ ψ : Configuration → Complex, T (a * r) ψ = T a (T r ψ))) ∧
  (∀ φ : Logical → Complex,
    P (T a (VM φ)) = T a (VM φ) ∧
    T a (VM φ) = fun d =>
      Finset.sum Finset.univ (fun h : Logical => φ h *
        ((1 / 72 : Complex) * Finset.sum mixedTuples
          (fun q => if z ((Subtype.val h) * a) q = d then (1 : Complex) else 0)))) ∧
  (¬ ∃ scalar : Complex, ∀ φ : Logical → Complex,
    T a (VM φ) = fun d => scalar * VM φ d))
```

Immediate internal dependencies: FiniteKrausRepresentation, LocalChecksSpecifyExactlyTheEndpointCodes, RightBoundaryTranslationOfPotentials.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/DedicatedAncillaFaultAndExcludedCommonControl.json), [proof](Proofs/DedicatedAncillaFaultAndExcludedCommonControl.lean), [compilation evidence](evidence/DedicatedAncillaFaultAndExcludedCommonControl-compile.json).

## OffDiagonalFaultTermsAreRejected: Lemma 5.3: Off-diagonal fault terms are rejected

Main result; compiled and axiom-checked.

### Article

Lemma 5.3 — exact quotation from the matching article TeX:
“For a fixed complete classical record, an off-diagonal one-edge matrix unit
$\ket a\bra b$, $a\ne b$, occurring at any permitted fault location has zero
accepted amplitude after $P$.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 4.1, p. 11:
“Write $B_0=P_H$, $B_1=I-P_H$, so bit zero means pass, and define
\[
 F_{i,j,r}=B_{i,h_{0,2}}B_{j,h_{1,2}}Q_{r,h_{2,2}},
 \qquad i,j\in\{0,1\},\quad r\in\mathcal R.
\]
The nine records with $(i,j)\ne(0,0)$ are preverification aborts.
For the other three records apply $T(r)$, then measure all fifteen
output checks $C_1,\ldots,C_{15}$ from Definition~\ref{def:two-encodings13}.
For a terminal failure-bit record $\kappa\in\{0,1\}^{15}$ put
\[
 \Pi_\kappa=\prod_{j=1}^{15}C_j^{1-\kappa_j}(I-C_j)^{\kappa_j}.
\]
Accept precisely $\kappa=0$, whose projector is $P=V_MV_M^*$.”

Hypotheses/conventions — Definition 5.1, p. 12:
“All recorded coset labels are canonical valid symbols in $\mathcal R$. Classical
processing is reliable and applies each recorded symbol consistently to the
corresponding complete gauge transformation or three-edge right-boundary
correction. The sequential reference has nine elementary one-edge data gates; the parallel fast path has three. A single
fault before terminal verification is either:
\begin{enumerate}
\item an arbitrary quantum operation on one data edge at any time, including
between the one-edge gates comprising a gauge transformation; or
\item replacement of one coarse-coset measurement by an arbitrary one-edge
quantum instrument, with any valid recorded symbol in $\mathcal R$.
\end{enumerate}
Each instrument Kraus operator and its inaccessible environment are included.
A valid-symbol readout substitution is a special case of the second item.
The terminal local checks are ideal, and $P=V_MV_M^*$ denotes their all-pass projector. In the counterexample below $a=(12)$ is the nonidentity element of $H$. A shared controller fault affecting
several data gates is excluded unless it is precisely the consistent
valid-symbol substitution just described.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Lemma 5.3; p. 12; matching TeX english/fault-certificate.tex, line 29. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5); def:two-encodings13 = Definition 3.3 (pp. 6–7).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=12)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Lemma 5.3, “Off-diagonal fault terms are rejected,” page 12 of Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=12 . Read that pinned PDF page and the matching english/fault-certificate.tex statement and Definition 5.1, together with the required conventions in english/diagram-maps.tex (Definition 2.1), english/physical-construction.tex (Definitions 3.1, 3.3, 3.11 and 3.15), and english/complete-instrument.tex (Definition 4.1). The application of this same rejection lemma to the parallel binary-measurement locations is explicit on page 13. Only the rejection endpoint is translated; no scalar-correctness certificate, distance assertion, worked example or individual argument step is added as a conclusion.

The pinned PDF was available through the local Git object and read with PyMuPDF; SHA256 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. Its page-12 extracted text is identical to page 12 of the revised canonical PDF, SHA256 4d54bd712558e2e97f8333baf36cae5c9d1f00522d5ccd60341d1c445f05b4ee. The current fault-certificate.tex and physical-construction.tex are byte-identical to the frozen revision; their SHA256 values are respectively 403c1fee84243d5ec2c7b51f7e9ba9aed0ceebd516eeb45d153928ac98a53d37 and 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280.

Checked the complete input.defectReport through the local source/status-and-corrections.md at repository HEAD 3e795560f6f8f48f5e6e447a7302380754f433e8, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It reports no correction to this exact lemma. Also consulted research/formalization-route-notes.md, the relevant fault findings in research/construction/ENGLISH_REVIEW.md, research/fault-testing/ENGLISH_REVIEW.md, and source/quantum-foundations-direction.md. The fault review explicitly accepts the off-diagonal endpoint, including positions between elementary gates, and distinguishes the parallel binary-instrument extension. Historical wording recommendations concern examples, verifier accounting and other endpoints, not a defective statement of Lemma 5.3. No necessary source was inaccessible and no missing correction was found. Linked materials were accessed through local repository snapshots rather than live HTTP. The article remains authoritative; item.portal is null, so no Alphabeta portal substitution or portal reason applies.

G is the actual symmetric group Equiv.Perm (Fin 3), with right-to-left multiplication. Lean labels 0,1,2 represent article points 1,2,3. The named swaps a,b,c are respectively (12),(23),(13), H={1,a}, and representatives={1,b,c}. RecordSymbol restricts every announced coset symbol to precisely that canonical set, without making it a quotient group. cosetProjector r is the actual group-basis orthogonal projector onto H*r: x*r inverse belongs to H. All amplitudes are complex, and all group-configuration bases are orthonormal.

Edge contains all nine horizontal and four vertical oriented edges. Sum.inl (x,y) represents h_(x,y), and Sum.inr (j,y) represents v_(j+1,y). Both vertical indexing and the six potentials use internal columns 0,1 for physical columns 1,2. The full space Vector consists of coefficients on every one of the 6^13 configurations. z uses exactly the article's potential labels u_source*u_target inverse, left boundary g and right boundary e. VG is the actual encoding with amplitude 1/216 on its six-potential sum, and outputBasis is the actual mixed encoding with amplitude 1/72, two top H potentials and four unrestricted G potentials. P is exactly V_M V_M adjoint in these coordinates. Star.star conjugates the output-basis coefficients; no unproved flatness-preservation, scalar-compression, branch identity, or assumed correctness predicate is substituted for P or VG.

A local matrix has output index first and input index second. onEdge applies it to exactly one edge, using a six-term sum and Function.update while fixing the other twelve labels. matrixUnit u v therefore represents precisely |u><v| tensor identity on the other edges. The sole matrix-unit hypothesis u != v preserves off-diagonality. There is no probability-only restriction, normalization of a selected faulty contribution, Pauli restriction, hidden ideal measurement at a faulty location, or hypothesis that the faulty state already lies in the output code. The universally quantified logical vector phi retains all six input basis labels and arbitrary relative phases. Its zero-vector conclusion is the operator identity P*T_fault*V_G=0, hence zero accepted amplitude for every input state. Fixing an instrument/environment Kraus index simply selects such a contribution; no index is averaged or discarded.

Operation is a concrete edge/local-matrix pair with a Boolean tag: true identifies an actual measurement location and false an elementary data gate. The tag is metadata for allowed replacement positions, not a new physical control bit. run executes a chronological list. left s is |x> -> |s*x>, and right s is |x> -> |x*s inverse>. Each gauge list has exactly the incoming top horizontal R gate, outgoing top horizontal L gate, and incoming vertical R gate of the chosen top vertex. Thus both full top-vertex transformations include their vertical edges. correction contains exactly the three rightmost horizontal R gates. The same recorded symbol controls each entire corresponding block, preserving reliable consistent classical processing and excluding arbitrary multi-edge controller substitutions.

For fast=false, schedule is Q_(s1,h02), the three gates of W1(s1), Q_(s2,h12), the three gates of W2(s2), Q_(r,h22), then the three T(r) gates. It is exactly the sequential branch with nine elementary data gates. For fast=true, schedule is the three reported-pass measurements P_H on h02, P_H on h12 and Q_r on h22, followed by the three T(r) data gates; s1 and s2 are unused redundant parameters in this mode. The permutations sigma1, sigma2 and sigmaR allow every ordering within each disjoint three-gate block. sigmaM similarly allows every ordering of the disjoint simultaneous fast-path measurements. These parameters specify the full gate-location set, without requiring a partly executed gauge block to preserve flatness.

The first conjunct uses every list cut ops=before++after and every physical edge. It includes before the first operation, after the last preverification operation, and every gap between elementary gates, including incomplete gauge and boundary-correction blocks. Exactly one matrix unit is inserted. The second conjunct uses each actual measurement occurrence ops=before++[(e,(true,m))]++after and replaces that occurrence by the matrix unit on the measured edge. Its original ideal projector m is removed. The fixed recorded symbols still determine all subsequent complete corrections, even for an incorrectly announced valid symbol. In the fast branch this includes either reported-pass binary test and the final coset measurement, precisely the locations to which the article applies this rejection lemma. These list decompositions define allowed fault positions and faulty branch operators; they do not translate the proof's commuting, connectivity or flatness arguments as additional theorems.

All displayed branches are the components reaching ideal terminal all-pass verification. The terminal record is necessarily 0^15, whose projector is P by the source convention. Preverification abort records and terminal nonzero failure-bit records are not accepted, so have zero accepted component by the instrument's record classification; no assertion P*F_abort=0 is made. The two pass bits in fast mode are recorded pass bits, not assumptions that a replacement instrument really performed its missing ideal test. No fault in terminal verification is admitted.

Material owner clarification: input.request requires distinguishing ideal coherence, microscopic operations, encoded distance and circuit-level fault distance, and forbids assumed noise resilience or decoder correctness. This endpoint is the conditional rejection of a specified one-edge contribution under ideal terminal checks and reliable canonical-symbol processing. It claims no noisy-verifier certificate, deterministic success, recovery of aborts, threshold, or decoder theorem. The adopted finite-dimensional quantum-mechanical model and Kraus interpretation are made explicit by source/quantum-foundations-direction.md; they introduce no new Lean axiom here. This is a scope/foundation clarification, not a defect attributed to the original article. No mathematical owner amendment applies, and neither input.request nor the clarification provides a separate amendment request ID; none was invented.

The existing internal ID OffDiagonalFaultTermsAreRejected names the checked proposition. The existing prerequisite plan is unchanged: TwoEdgeErasureGraphProperties, LocalChecksSpecifyExactlyTheEndpointCodes and RightBoundaryTranslationOfPotentials remain potential proof suppliers, not extra correctness assumptions. No new prerequisite ID is introduced. context.feedback is empty, so no supplied rejection reasons remain to repair.

EndpointCheck.lean elaborated exactly the returned type as a proposition named OffDiagonalFaultTermsAreRejected. Its axiom audit reports only propext, Classical.choice and Quot.sound. This is a check of the statement expression, not a proof of Lemma 5.3; value is null. Every Lean invocation used the prescribed compile-with-slot.sh wrapper and lock, Lean v4.36.0-rc2, -j1, with timeout --kill-after=8s 180s after acquiring the compilation slot. The final invocation exited 0 without warnings. An initial reserved-word parsing error in a local binder was repaired by naming it onEdge before the successful final check. No memory failure, compiler timeout or separate slot-wait expiry occurred. The final type and check contain no sorry, new axiom or native_decide. All large finite domains, sums and the filtered mixed potential domain remain symbolic; no upstream package was rebuilt.

Specific existing compiled imports were Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic, Mathlib.Data.Matrix.Basic and Mathlib.Data.List.OfFn. The actual Mathlib checkout revision was checked as 048fffa1dbcd080d3058fab41d8c188168595c22, licensed Apache-2.0. Used APIs include Equiv.Perm, Equiv.swap, Matrix, Finset.filter, Finset.sum, Star.star, Function.update, Fin.castSucc, Fin.succ, List.ofFn and List.foldl. The local explicit matrix-unit expression needs no matrix-unit basis theorem merely to state this endpoint. No physicslib or Mackey-diagram theorem is imported or claimed as an actually used proof supplier for this statement elaboration. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem OffDiagonalFaultTermsAreRejected : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let RecordSymbol := {r : G // r ∈ representatives}
let Logical := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Vector := Configuration → Complex
let Potential := Fin 2 × Fin 3 → G
let LocalMatrix := Matrix G G Complex
let Operation := Edge × (Bool × LocalMatrix)
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let z : G → Potential → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let inputBasis : G → Vector := fun g d =>
  (1 / 216 : Complex) * Finset.sum Finset.univ
    (fun q : Potential => if d = z g q then (1 : Complex) else 0)
let outputBasis : Logical → Vector := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if d = z (Subtype.val h) q then (1 : Complex) else 0)
let VG : (G → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun g : G => inputBasis g d * φ g)
let P : Vector → Vector := fun ψ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d *
    Finset.sum Finset.univ (fun d' : Configuration =>
      Star.star (outputBasis h d') * ψ d'))
let onEdge : Edge → LocalMatrix → Vector → Vector := fun e m ψ d =>
  Finset.sum Finset.univ (fun t : G =>
    m (d e) t * ψ (Function.update d e t))
let matrixUnit : G → G → LocalMatrix := fun u v x y =>
  if x = u ∧ y = v then 1 else 0
let left : G → LocalMatrix := fun s x y =>
  if x = s * y then 1 else 0
let right : G → LocalMatrix := fun s x y =>
  if x = y * s⁻¹ then 1 else 0
let cosetProjector : G → LocalMatrix := fun r x y =>
  if x = y ∧ x * r⁻¹ ∈ H then 1 else 0
let measure : Fin 3 → G → Operation := fun x r =>
  (top x, (true, cosetProjector r))
let gauge : Fin 2 → G → Equiv.Perm (Fin 3) → List Operation := fun j s σ =>
  List.ofFn (fun i : Fin 3 =>
    if σ i = 0 then
      (top (Fin.castSucc j), (false, right s))
    else if σ i = 1 then
      (top (Fin.succ j), (false, left s))
    else
      (Sum.inr (j, 1), (false, right s)))
let correction : G → Equiv.Perm (Fin 3) → List Operation := fun r σ =>
  List.ofFn (fun y : Fin 3 => (Sum.inl (2, σ y), (false, right r)))
let schedule : Bool → RecordSymbol → RecordSymbol → RecordSymbol →
    Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) →
    Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → List Operation :=
  fun fast s₁ s₂ r σ₁ σ₂ σR σM =>
    if fast then
      List.ofFn (fun i : Fin 3 =>
        measure (σM i) (if σM i = 2 then Subtype.val r else 1)) ++
        correction (Subtype.val r) σR
    else
      [measure 0 (Subtype.val s₁)] ++
        gauge 0 (Subtype.val s₁) σ₁ ++
        [measure 1 (Subtype.val s₂)] ++
        gauge 1 (Subtype.val s₂) σ₂ ++
        [measure 2 (Subtype.val r)] ++
        correction (Subtype.val r) σR
let run : List Operation → Vector → Vector := fun ops ψ =>
  List.foldl (fun state op => onEdge op.1 op.2.2 state) ψ ops
∀ (fast : Bool) (s₁ s₂ r : RecordSymbol)
    (σ₁ σ₂ σR σM : Equiv.Perm (Fin 3)) (u v : G), u ≠ v →
  let ops := schedule fast s₁ s₂ r σ₁ σ₂ σR σM
  (∀ (before after : List Operation) (e : Edge) (φ : G → Complex),
    ops = before ++ after →
    P (run after (onEdge e (matrixUnit u v) (run before (VG φ)))) = 0) ∧
  (∀ (before after : List Operation) (e : Edge) (m : LocalMatrix)
      (φ : G → Complex),
    ops = before ++ [(e, (true, m))] ++ after →
    P (run after (onEdge e (matrixUnit u v) (run before (VG φ)))) = 0)
```

Immediate internal dependencies: TwoEdgeErasureGraphProperties, LocalChecksSpecifyExactlyTheEndpointCodes, RightBoundaryTranslationOfPotentials, UniqueFlatPotentialReconstruction.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixUnitBasis, MathlibPermutedTupleOrder (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/OffDiagonalFaultTermsAreRejected.json), [proof](Proofs/OffDiagonalFaultTermsAreRejected.lean), [compilation evidence](evidence/OffDiagonalFaultTermsAreRejected-compile.json).

## OneRightmostEdgeChangeIsRejected: Example 5.4: A one-edge right-boundary change is rejected

Main result; compiled and axiom-checked.

### Article

Example 5.4 — exact quotation from the matching article TeX:
“Changing one rightmost edge from $e$ to $a$ is not the three-edge logical
operation: it breaks a neighboring rough-boundary plaquette and is rejected.
Changing all three edges coherently would require a fault outside this
single-edge quantum-fault model.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 4.1, p. 11:
“Write $B_0=P_H$, $B_1=I-P_H$, so bit zero means pass, and define
\[
 F_{i,j,r}=B_{i,h_{0,2}}B_{j,h_{1,2}}Q_{r,h_{2,2}},
 \qquad i,j\in\{0,1\},\quad r\in\mathcal R.
\]
The nine records with $(i,j)\ne(0,0)$ are preverification aborts.
For the other three records apply $T(r)$, then measure all fifteen
output checks $C_1,\ldots,C_{15}$ from Definition~\ref{def:two-encodings13}.
For a terminal failure-bit record $\kappa\in\{0,1\}^{15}$ put
\[
 \Pi_\kappa=\prod_{j=1}^{15}C_j^{1-\kappa_j}(I-C_j)^{\kappa_j}.
\]
Accept precisely $\kappa=0$, whose projector is $P=V_MV_M^*$.”

Hypotheses/conventions — Definition 5.1, p. 12:
“All recorded coset labels are canonical valid symbols in $\mathcal R$. Classical
processing is reliable and applies each recorded symbol consistently to the
corresponding complete gauge transformation or three-edge right-boundary
correction. The sequential reference has nine elementary one-edge data gates; the parallel fast path has three. A single
fault before terminal verification is either:
\begin{enumerate}
\item an arbitrary quantum operation on one data edge at any time, including
between the one-edge gates comprising a gauge transformation; or
\item replacement of one coarse-coset measurement by an arbitrary one-edge
quantum instrument, with any valid recorded symbol in $\mathcal R$.
\end{enumerate}
Each instrument Kraus operator and its inaccessible environment are included.
A valid-symbol readout substitution is a special case of the second item.
The terminal local checks are ideal, and $P=V_MV_M^*$ denotes their all-pass projector. In the counterexample below $a=(12)$ is the nonidentity element of $H$. A shared controller fault affecting
several data gates is excluded unless it is precisely the consistent
valid-symbol substitution just described.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 5.4; p. 12; matching TeX english/fault-certificate.tex, line 34. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5); def:two-encodings13 = Definition 3.3 (pp. 6–7).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=12)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Example 5.4, p. 12, Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=12 ; matching english/fault-certificate.tex:34-38. Read the original PDF pages 2, 6, 7 and 12 from the exact local Git snapshot, including the selected example and applicable group, potential, encoding and fault-model conventions. Also read the corresponding local TeX definitions and terminal-acceptance definition. Original PDF SHA256: 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. The frozen and current fault-certificate.tex bytes agree, SHA256 403c1fee84243d5ec2c7b51f7e9ba9aed0ceebd516eeb45d153928ac98a53d37. Live HTTP URLs were not independently fetched; their pinned local article counterparts were accessible. PDF extraction used PyMuPDF after pdftotext was found unavailable; no required source remained inaccessible.

Checked the entire local counterpart of input.defectReport, source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567, at observed repository HEAD 86d3347910ea2a700134ffacdf214a09c20ba395. Read the conditional-fault discussion in research/construction/ENGLISH_REVIEW.md, source/quantum-foundations-direction.md, and the owner-foundation-extension evidence. No statement defect or missing correction is reported for this exact example. The report's excluded common-controller faults are a stated limitation, not a defect in Example 5.4. The original article is retained. item.portal is null; no Alphabeta portal item or substitution reason applies.

G is the actual symmetric group Equiv.Perm (Fin 3), with right-to-left composition. Lean points 0,1,2 represent article points 1,2,3, so a=Equiv.swap 0 1 is exactly (12), the nonidentity element of H={e,a}. Edge contains all nine horizontal and four vertical edges. Sum.inl (x,y) means h_(x,y); Sum.inr (x,y) means v_(x+1,y). Potential columns 0,1 represent physical columns 1,2. z uses precisely u_source*u_target inverse with left boundary potential g and right boundary identity. g and all six internal potentials are arbitrary. All amplitudes are complex and every configuration ket is the actual orthonormal coordinate-basis vector on the full thirteen-edge Hilbert space.

outputBasis is exactly V_M with coefficient 1/72, two top potentials restricted to H and four unrestricted G potentials. P is the explicit coordinate expression V_M V_M adjoint, including conjugation by Star.star. It is the ideal terminal all-pass projector specified by Definitions 4.1 and 5.1, not an assumed rejection predicate. No flatness theorem, branch identity, decoder correctness or scalar-compression claim is made a hypothesis. The concrete finite sums and mixed-potential filter are kept symbolic.

The first conjunct states the microscopic example for every rightmost height y=0,1,2 and every source flat configuration z(g,q) whose selected label is e. Function.update changes exactly that label to a. The existential j selects an actual adjacent rough-boundary triangle, with adjacency expressed by y=j or y=j+1 using Fin.castSucc and Fin.succ, without wraparound. rightWord is exactly the article's oriented right-boundary word h_(2,j)*h_(2,j+1) inverse*v_(2,j) inverse. Its nonidentity conclusion states the broken check. P(ket changed)=0 states zero accepted amplitude. changed is also explicitly different from the coherent three-edge boundary translation.

The second conjunct gives the same e-to-a fault as the actual matrix unit |a><e| on one rightmost edge, for every complex vector supported on the source's flat configurations. This makes rejection an amplitude identity for arbitrary coherent superpositions, without normalization, phase restrictions, a probability-only substitute, or an assumption that the faulty state belongs to the output code. The support condition describes the initially flat state to which the example applies; it does not assume the desired rejection. It includes both endpoint encodings and the flat selected configurations of the ideal fixed-record branches. Matrix entries have output index first, and onEdge sums over the six possible input labels while fixing the other twelve labels.

boundary is precisely the simultaneous right multiplication by a inverse on all three rightmost horizontal edges, leaving every other edge fixed. Since a is a transposition, this is the e-to-a change on each identity label. The last conjunct says that, even on an individual configuration ket, no matrix acting on any single edge can produce that full translated configuration. It expresses the example's exclusion of the coherent three-edge change from a single-edge quantum fault, including each possible instrument/environment Kraus contribution. It does not append the later theorem about the logical action or terminal acceptance of common-controller faults. No commuting argument, fault-moving argument, graph-connectivity lemma, or other individual proof step is translated.

The selected example has no announced classical record or replacement of a measurement: it concerns a specified quantum change before the trusted terminal checks. Thus no arbitrary record is silently allowed, a is not treated as a canonical symbol in R={e,b,c}, and the three-edge reference operation is not claimed to be an allowed valid-symbol substitution. Definition 5.1's reliable canonical-symbol processing and exclusion of arbitrary shared multi-edge controller faults remain the surrounding model. The expression neither strengthens the noise model nor asserts anything about faulty terminal checks.

Material owner clarification from input.request: ideal coherence, microscopic local operations, encoded distance and circuit-level fault distance must be distinguished, with no assumed noise resilience or decoder correctness. This translation states conditional rejection under ideal terminal verification and a locality distinction. It makes no circuit-level fault-tolerance, noisy-verifier, recovery, threshold or deterministic-success claim. The owner foundation clarification explicitly adopts finite-dimensional quantum mechanics and Born/Kraus semantics; it changes no mathematical endpoint here and introduces no Lean axiom. This is a scope/foundation clarification, not an original-article defect or a mathematical owner amendment. No separate amendment request ID for Example 5.4 was supplied, and none was invented.

EndpointCheck.lean successfully elaborated exactly this returned type as the proposition OneRightmostEdgeChangeIsRejected. Its expression axiom audit reports only propext, Classical.choice and Quot.sound. This verifies the statement expression, not a proof of Example 5.4; value is null. Both Lean invocations used the prescribed compile-with-slot.sh wrapper, shared lock /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, Lean v4.36.0-rc2 and -j1, with timeout --kill-after=8s 180s started after slot acquisition. The final check exited 0 without warnings. No compiler error, memory failure, compiler timeout or separate slot-wait expiry occurred. The final expression contains no sorry, new axiom or native_decide. Existing build outputs were used, with no upstream rebuild.

Specific compiled imports were Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic and Mathlib.Data.Matrix.Basic. The actual Mathlib checkout pin was checked as 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. Used statement APIs include Equiv.Perm, Equiv.swap, Matrix, Finset.filter, Finset.sum, Star.star, Function.update, Fin.castSucc and Fin.succ. No physicslib or external Mackey declaration is needed or claimed used in this statement-only check. The existing prerequisite OffDiagonalFaultTermsAreRejected remains the planned proof supplier, not an extra assumption in the type. No new prerequisite ID is introduced. context.feedback is empty, so there are no supplied rejection reasons to repair. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem OneRightmostEdgeChangeIsRejected : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let Logical := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Vector := Configuration → Complex
let LocalMatrix := Matrix G G Complex
let rightmost : Fin 3 → Edge := fun y => Sum.inl (2, y)
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let outputBasis : Logical → Vector := fun h cfg =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if cfg = z (Subtype.val h) q then (1 : Complex) else 0)
let P : Vector → Vector := fun ψ cfg =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h cfg *
    Finset.sum Finset.univ (fun cfg' : Configuration =>
      Star.star (outputBasis h cfg') * ψ cfg'))
let ket : Configuration → Vector := fun cfg out => if out = cfg then 1 else 0
let rightWord : Configuration → Fin 2 → G := fun cfg j =>
  cfg (rightmost (Fin.castSucc j)) *
    (cfg (rightmost (Fin.succ j)))⁻¹ *
    (cfg (Sum.inr (1, j)))⁻¹
let boundary : Configuration → Configuration := fun cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * a⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let onEdge : Edge → LocalMatrix → Vector → Vector := fun edge m ψ cfg =>
  Finset.sum Finset.univ (fun t : G =>
    m (cfg edge) t * ψ (Function.update cfg edge t))
let change : LocalMatrix := fun out inp =>
  if out = a ∧ inp = 1 then 1 else 0
(∀ (g : G) (q : Potential) (y : Fin 3),
  z g q (rightmost y) = 1 →
  let cfg := z g q
  let changed := Function.update cfg (rightmost y) a
  (∃ j : Fin 2,
    (y = Fin.castSucc j ∨ y = Fin.succ j) ∧ rightWord changed j ≠ 1) ∧
  P (ket changed) = 0 ∧
  changed ≠ boundary cfg) ∧
(∀ (y : Fin 3) (ψ : Vector),
  (∀ cfg : Configuration, ψ cfg ≠ 0 →
    ∃ (g : G) (q : Potential), cfg = z g q) →
  P (onEdge (rightmost y) change ψ) = 0) ∧
(∀ (cfg : Configuration) (edge : Edge) (m : LocalMatrix),
  onEdge edge m (ket cfg) ≠ ket (boundary cfg))
```

Immediate internal dependencies: OffDiagonalFaultTermsAreRejected, LocalChecksSpecifyExactlyTheEndpointCodes, UniqueFlatPotentialReconstruction, TwoEdgeErasureGraphProperties, RightBoundaryTranslationOfPotentials.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/OneRightmostEdgeChangeIsRejected.json), [proof](Proofs/OneRightmostEdgeChangeIsRejected.lean), [compilation evidence](evidence/OneRightmostEdgeChangeIsRejected-compile.json).

## HeraldedCoherentCorrectnessUnderOneFault: Theorem 5.5: Heralded coherent correctness under one fault

Main result; compiled and axiom-checked.

### Article

Theorem 5.5 — exact quotation from the matching article TeX:
“For every permitted single fault, fixed complete record $(s_1,s_2,r)$, and
fixed fault/environment Kraus index $\alpha$, the accepted physical branch
$T_{s_1,s_2,r,\alpha}$ satisfies
\[
 P T_{s_1,s_2,r,\alpha}V_G
   =\lambda_{s_1,s_2,r,\alpha}V_MK_r
\]
for a scalar independent of the retained logical qubit. Thus every accepted
branch preserves that qubit and any reference entanglement. Acceptance may
depend on the logical coset $r$, and may be zero; no assertion of guaranteed
success under noise is made.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 4.1, p. 11:
“Write $B_0=P_H$, $B_1=I-P_H$, so bit zero means pass, and define
\[
 F_{i,j,r}=B_{i,h_{0,2}}B_{j,h_{1,2}}Q_{r,h_{2,2}},
 \qquad i,j\in\{0,1\},\quad r\in\mathcal R.
\]
The nine records with $(i,j)\ne(0,0)$ are preverification aborts.
For the other three records apply $T(r)$, then measure all fifteen
output checks $C_1,\ldots,C_{15}$ from Definition~\ref{def:two-encodings13}.
For a terminal failure-bit record $\kappa\in\{0,1\}^{15}$ put
\[
 \Pi_\kappa=\prod_{j=1}^{15}C_j^{1-\kappa_j}(I-C_j)^{\kappa_j}.
\]
Accept precisely $\kappa=0$, whose projector is $P=V_MV_M^*$.”

Hypotheses/conventions — Definition 5.1, p. 12:
“All recorded coset labels are canonical valid symbols in $\mathcal R$. Classical
processing is reliable and applies each recorded symbol consistently to the
corresponding complete gauge transformation or three-edge right-boundary
correction. The sequential reference has nine elementary one-edge data gates; the parallel fast path has three. A single
fault before terminal verification is either:
\begin{enumerate}
\item an arbitrary quantum operation on one data edge at any time, including
between the one-edge gates comprising a gauge transformation; or
\item replacement of one coarse-coset measurement by an arbitrary one-edge
quantum instrument, with any valid recorded symbol in $\mathcal R$.
\end{enumerate}
Each instrument Kraus operator and its inaccessible environment are included.
A valid-symbol readout substitution is a special case of the second item.
The terminal local checks are ideal, and $P=V_MV_M^*$ denotes their all-pass projector. In the counterexample below $a=(12)$ is the nonidentity element of $H$. A shared controller fault affecting
several data gates is excluded unless it is precisely the consistent
valid-symbol substitution just described.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Theorem 5.5; pp. 12–13; matching TeX english/fault-certificate.tex, line 60. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5); def:two-encodings13 = Definition 3.3 (pp. 6–7).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=12)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Source: article. Theorem 5.5, “Heralded coherent correctness under one fault,” pp. 12–13 of Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=12 . I read the supplied exact quotation and the complete local matching english/fault-certificate.tex, including Definition 5.1 and the selected theorem. I also read the defining patch, encodings and branch conventions in english/physical-construction.tex and the terminal-acceptance definition in english/complete-instrument.tex. Git diff against the cited original commit reports no changes in these three TeX files. Their current SHA256 values are respectively 403c1fee84243d5ec2c7b51f7e9ba9aed0ceebd516eeb45d153928ac98a53d37, 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280 and 964eb6967c8ab57a2db2e373e65654f51f19fd43a055a77c2b973953c1e94db1. Observed project HEAD is 5f688461c29d660a5455d981c3423744499f1f6c.

Defect report: I read the complete local counterpart of input.defectReport, source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It reports no statement defect or correction affecting this exact theorem. Its trusted-terminal-verifier and reliable-classical-control limitations are retained. The excluded shared-controller counterexample does not amend the selected restricted-model theorem. Consequently the article endpoint controls; no portal endpoint is substituted. No missing correction was found. Reading limits: I used the supplied quotation and the local matching source files, not a fresh remote fetch or PDF extraction; the remote URLs and PDF were not independently checked in this turn. No attempted source access failed.

Owner conventions: I read source/quantum-foundations-direction.md, evidence/owner-quantum-foundations-extension.json and research/formalization-route-notes.md. The material owner clarification explicitly adopts finite-dimensional quantum mechanics, orthonormal tensor group bases and the Born/Kraus interpretation as physical assumptions, rather than consequences of subgroup algebra. This leaves the selected original mathematical endpoint unchanged: it is a foundation/scope clarification, not an original-article defect or an owner amendment to this theorem. No amendment request ID for this endpoint was supplied or invented. Applying input.request, the statement is a conditional exact Kraus identity under ideal terminal checks and reliable canonical classical control. It does not assert noisy-verifier correctness, decoder correctness, noise resilience, circuit-level fault distance, guaranteed acceptance, recovery of discarded branches or fault tolerance of the full circuit.

Translation conventions: Equiv.Perm (Fin 3) uses right-to-left composition; labels 0,1,2 represent article labels 1,2,3. H={1,(01)} and the three canonical representatives are 1,(12),(02) in these zero-based labels. Logical is the actual two-element subtype H, not an arbitrary code. Edge explicitly contains nine horizontal and four vertical edges. Internal column index j:Fin 2 represents article column j+1. The potential formula fixes left boundary g and right boundary identity. VG and VM retain their exact amplitudes 1/216 and 1/72 and VM's top-potential H restrictions. Every configuration is an orthonormal coordinate basis vector. K r is precisely the conjugate transpose of J r, whose basis action is |h> ↦ |h*r>; the selection condition x*r⁻¹∈H is the right coset H*r. P is the specified ideal all-pass operator VM*VM†, including complex conjugation.

The schedule explicitly contains the three sequential coarse measurements, the two complete three-edge top-vertex gauge transformations and the three-edge right-boundary correction. Gauge transformations include the vertical incident edge. Their incoming-edge action is x ↦ x*s⁻¹ and outgoing-edge action is x ↦ s*x. Independent permutation parameters allow any order of the commuting elementary gates inside each complete gauge or correction layer, while preserving measurement/feed-forward order. Every recorded symbol is a subtype of the canonical representative set and is used consistently for all associated elementary gates. Thus the excluded common-controller substitution of a noncanonical group element is not silently admitted. The separate parallel-fast-path theorem is not appended to this sequential endpoint.

The disjunction is the explicit permitted-single-fault model, not a logical-correctness hypothesis: a single arbitrary local matrix is inserted at any schedule cut, or replaces any tagged coarse measurement on its actual measured edge. Cuts include before the first operation, after the last correction and between individual data gates. The bool tag is true exactly for the three measurements. Replacement removes the corresponding ideal projector. All other scheduled operations remain those of the fixed complete record, including all feed-forward gates. EnvironmentIndex has no finiteness restriction; faultKraus and α specify each fixed one-edge quantum-operation/instrument Kraus component, including inaccessible-environment indices and valid-symbol substitutions. No Kraus completeness assumption is needed for this per-component identity: the conclusion holds for every local matrix, hence for every component of a physical operation. The source's ideal terminal verification is applied afterward as P, outside the allowed fault locations.

The scalar is existentially chosen after the fixed record, elementary-gate ordering, fault component and permitted physical branch, and before any logical input or reference system. The matrix equality therefore asserts one common scalar for the entire retained logical qubit, with unrestricted logical amplitudes. The second conjunct states the corresponding physical composition tensored with the identity on an arbitrary complex reference module, using that very same scalar. It has no finite-dimensional or finite-index assumption on the reference. In the adopted Hilbert model this includes arbitrary reference entanglement; the logical leg is finite-dimensional. The actual maps are Matrix.toLin' of the explicitly defined operators. No positivity or nonzero condition is placed on the scalar, and different coset records may have different scalars. No individual source proof step, matrix-unit reduction, missing-selector insertion lemma, distance proof or example is translated as an additional conclusion.

Validation: EndpointCheck.lean defines HeraldedCoherentCorrectnessUnderOneFault : Prop using exactly the returned type expression. It successfully elaborated with exit code 0 and no warnings. Its axiom audit reports [propext, Classical.choice, Quot.sound]. This validates the statement expression, not a proof of Theorem 5.5; value is null. The first attempt had a reserved-token parsing error from using λ as a binder; this was repaired to scalar before the successful check. Every Lean invocation used the requested bash compile-with-slot.sh wrapper, shared /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, Lean v4.36.0-rc2 -j1 and timeout --kill-after=8s 180s after slot acquisition. No memory failure, compiler timeout or separate slot-wait expiry occurred. The final artifact contains no sorry, new axiom or native_decide. Concrete finite domains, mixed-potential filtering, sums, schedules and matrix products remain symbolic; no full configuration enumeration or upstream rebuild was performed.

The specific imports are Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic, Mathlib.Data.List.OfFn, Mathlib.LinearAlgebra.Matrix.ToLin, Mathlib.LinearAlgebra.Matrix.ConjTranspose and Mathlib.LinearAlgebra.TensorProduct.Map, using existing compiled outputs. The actual Mathlib checkout pin is 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. Actual APIs include Equiv.Perm, Equiv.swap, Finset.filter, Finset.sum, Matrix.conjTranspose, Matrix.toLin', LinearMap.rTensor, LinearMap.comp, List.ofFn and List.foldl. No external supplier theorem is claimed as proof credit for this statement check; no Xiao or Physlib declaration is used. The existing prerequisite plan is unchanged, no new prerequisite ID is introduced, and context.feedback contains no rejection reasons. All new files were written only in the temporary workspace. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem HeraldedCoherentCorrectnessUnderOneFault : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let RecordSymbol := {r : G // r ∈ representatives}
let Logical := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Operator := Matrix Configuration Configuration Complex
let LocalMatrix := Matrix G G Complex
let Operation := Edge × (Bool × LocalMatrix)
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let z : G → Potential → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ
    (fun q : Potential => if out = z g q then 1 else 0)
let VM : Matrix Configuration Logical Complex := fun out h =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if out = z (Subtype.val h) q then 1 else 0)
let J : RecordSymbol → Matrix G Logical Complex := fun r g h =>
  if g = Subtype.val h * Subtype.val r then 1 else 0
let K : RecordSymbol → Matrix Logical G Complex :=
  fun r => Matrix.conjTranspose (J r)
let P : Operator := VM * Matrix.conjTranspose VM
let onEdge : Edge → LocalMatrix → Operator := fun e m out inp =>
  if ∀ f : Edge, f ≠ e → out f = inp f then m (out e) (inp e) else 0
let left : G → LocalMatrix := fun s x y =>
  if x = s * y then 1 else 0
let right : G → LocalMatrix := fun s x y =>
  if x = y * s⁻¹ then 1 else 0
let cosetProjector : G → LocalMatrix := fun r x y =>
  if x = y ∧ x * r⁻¹ ∈ H then 1 else 0
let measure : Fin 3 → G → Operation := fun x r =>
  (top x, (true, cosetProjector r))
let gauge : Fin 2 → G → Equiv.Perm (Fin 3) → List Operation := fun j s σ =>
  List.ofFn (fun i : Fin 3 =>
    if σ i = 0 then
      (top (Fin.castSucc j), (false, right s))
    else if σ i = 1 then
      (top (Fin.succ j), (false, left s))
    else
      (Sum.inr (j, 1), (false, right s)))
let correction : G → Equiv.Perm (Fin 3) → List Operation := fun r σ =>
  List.ofFn (fun y : Fin 3 => (Sum.inl (2, σ y), (false, right r)))
let schedule : RecordSymbol → RecordSymbol → RecordSymbol →
    Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) →
    List Operation := fun s₁ s₂ r σ₁ σ₂ σR =>
  [measure 0 (Subtype.val s₁)] ++
    gauge 0 (Subtype.val s₁) σ₁ ++
    [measure 1 (Subtype.val s₂)] ++
    gauge 1 (Subtype.val s₂) σ₂ ++
    [measure 2 (Subtype.val r)] ++ correction (Subtype.val r) σR
let run : List Operation → Operator → Operator := fun ops initial =>
  List.foldl (fun state op => onEdge op.1 op.2.2 * state) initial ops
∀ (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (EnvironmentIndex : Type) (faultKraus : EnvironmentIndex → LocalMatrix)
    (α : EnvironmentIndex),
let ops := schedule s₁ s₂ r σ₁ σ₂ σR
∀ T : Operator,
  ((∃ (before after : List Operation) (e : Edge),
      ops = before ++ after ∧
      T = run after (onEdge e (faultKraus α) * run before 1)) ∨
   (∃ (before after : List Operation) (e : Edge) (ideal : LocalMatrix),
      ops = before ++ [(e, (true, ideal))] ++ after ∧
      T = run after (onEdge e (faultKraus α) * run before 1))) →
  ∃ scalar : Complex,
    P * T * VG = scalar • (VM * K r) ∧
    ∀ (Reference : Type) [AddCommMonoid Reference] [Module Complex Reference],
      LinearMap.comp
        (LinearMap.rTensor Reference (Matrix.toLin' P))
        (LinearMap.comp
          (LinearMap.rTensor Reference (Matrix.toLin' T))
          (LinearMap.rTensor Reference (Matrix.toLin' VG))) =
      scalar • LinearMap.comp
        (LinearMap.rTensor Reference (Matrix.toLin' VM))
        (LinearMap.rTensor Reference (Matrix.toLin' (K r)))

```

Immediate internal dependencies: OffDiagonalFaultTermsAreRejected, TerminalMembershipRestoresMissingSelections, ExactFullLatticeBranchIdentity, BothEndpointCodesHaveQuantumDistanceThree, DedicatedAncillaFaultAndExcludedCommonControl, HeraldedVerificationContract.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixUnitBasis, MathlibMatrixAdjointProduct, MathlibReferenceTensorComposition, MathlibReferenceTensorScalar, MathlibPermutedTupleOrder (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/HeraldedCoherentCorrectnessUnderOneFault.json), [proof](Proofs/HeraldedCoherentCorrectnessUnderOneFault.lean), [compilation evidence](evidence/HeraldedCoherentCorrectnessUnderOneFault-compile.json).

## WrongReadoutRejectionAndScalarAcceptedPhase: Example 5.6: Wrong-readout rejection and scalar accepted diagonal phase

Main result; pending.

### Article

Example 5.6 — exact quotation from the matching article TeX:
“If a measurement really projects onto $H(13)$ but announces $e$, its subsequent
correction leaves that top edge outside $H$, so terminal verification rejects.
In contrast, a diagonal phase fault with the correct record can have nonzero
accepted amplitude, but its accepted action on the retained qubit is scalar.
The rejected part is not assumed to be correctable by the stated gadget.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 4.1, p. 11:
“Write $B_0=P_H$, $B_1=I-P_H$, so bit zero means pass, and define
\[
 F_{i,j,r}=B_{i,h_{0,2}}B_{j,h_{1,2}}Q_{r,h_{2,2}},
 \qquad i,j\in\{0,1\},\quad r\in\mathcal R.
\]
The nine records with $(i,j)\ne(0,0)$ are preverification aborts.
For the other three records apply $T(r)$, then measure all fifteen
output checks $C_1,\ldots,C_{15}$ from Definition~\ref{def:two-encodings13}.
For a terminal failure-bit record $\kappa\in\{0,1\}^{15}$ put
\[
 \Pi_\kappa=\prod_{j=1}^{15}C_j^{1-\kappa_j}(I-C_j)^{\kappa_j}.
\]
Accept precisely $\kappa=0$, whose projector is $P=V_MV_M^*$.”

Hypotheses/conventions — Definition 5.1, p. 12:
“All recorded coset labels are canonical valid symbols in $\mathcal R$. Classical
processing is reliable and applies each recorded symbol consistently to the
corresponding complete gauge transformation or three-edge right-boundary
correction. The sequential reference has nine elementary one-edge data gates; the parallel fast path has three. A single
fault before terminal verification is either:
\begin{enumerate}
\item an arbitrary quantum operation on one data edge at any time, including
between the one-edge gates comprising a gauge transformation; or
\item replacement of one coarse-coset measurement by an arbitrary one-edge
quantum instrument, with any valid recorded symbol in $\mathcal R$.
\end{enumerate}
Each instrument Kraus operator and its inaccessible environment are included.
A valid-symbol readout substitution is a special case of the second item.
The terminal local checks are ideal, and $P=V_MV_M^*$ denotes their all-pass projector. In the counterexample below $a=(12)$ is the nonidentity element of $H$. A shared controller fault affecting
several data gates is excluded unless it is precisely the consistent
valid-symbol substitution just described.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 5.6; p. 13; matching TeX english/fault-certificate.tex, line 73. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5); def:two-encodings13 = Definition 3.3 (pp. 6–7).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=13)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Example 5.6, p. 13, “Heralded boundary restriction on a thirteen-edge S_3 quantum code” (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=13 . I read the supplied exact quotation and local matching english/fault-certificate.tex, including Definition 5.1 and the surrounding conditional theorem. I checked the necessary group/Kraus conventions in english/diagram-maps.tex, the concrete patch, encodings and sequential branch in english/physical-construction.tex, and the terminal all-pass definition in english/complete-instrument.tex. Git diff against the cited original commit is empty for fault-certificate.tex, physical-construction.tex and complete-instrument.tex. Their SHA256 values are respectively 403c1fee84243d5ec2c7b51f7e9ba9aed0ceebd516eeb45d153928ac98a53d37, 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280 and 964eb6967c8ab57a2db2e373e65654f51f19fd43a055a77c2b973953c1e94db1. Observed project HEAD is 5f688461c29d660a5455d981c3423744499f1f6c.

Defect-report check: I read the complete local counterpart of input.defectReport, source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. No statement defect or correction is reported for this exact example. Trusted terminal checks and reliable canonical classical control remain explicit limitations. The shared-controller counterexample concerns an excluded fault model and does not alter this endpoint. Accordingly the article controls; no portal source is substituted. No missing correction was found. Reading limits: the original PDF and live remote URLs were not independently fetched or extracted; the supplied quotation and accessible local source counterparts were used. No attempted source access failed.

Owner conventions: source/quantum-foundations-direction.md, evidence/owner-quantum-foundations-extension.json and research/formalization-route-notes.md explicitly adopt finite-dimensional quantum mechanics, orthonormal group tensor bases and the Born/Kraus interpretation as physical assumptions. This is a material foundation clarification, not a defect in the original example. There is no owner amendment to this selected endpoint and no amendment request ID was supplied. Consistently with input.request, this statement concerns exact conditional accepted operators with ideal terminal checks. It asserts no circuit-level fault distance, noisy-verifier reliability, decoder correctness, noise resilience, guaranteed acceptance or full circuit fault tolerance. The source explicitly makes no correctability guarantee for rejected components; none is added here.

Translation: the concrete group is Equiv.Perm (Fin 3), with right-to-left composition and zero-based labels: a=(01), b=(12), c=(02). The actual subgroup is H={1,a}; canonical records are precisely {1,b,c}. Edge contains nine horizontal and four vertical edges. Potential contains the six internal gauge variables; its column indices 0,1 correspond to article columns 1,2. The potential configuration, amplitudes 1/216 and 1/72, and the two H restrictions on top output potentials are retained exactly. Matrices use the orthonormal configuration bases; J sends h to h*r, K is its conjugate transpose and P is the actual VM*VM-adjoint operator. A coset projector tests x*r-inverse in H, hence the right coset H*r.

The schedule is the sequential branch of Definition 3.11, with all three coarse measurements, both complete three-edge vertex transformations (including their vertical edges), and the three-edge right-boundary correction. Its permutation parameters allow every elementary gate order within each commuting layer. All feed-forward gates consistently use the fixed canonical recorded symbol. No parallel-fast-path assertion is appended to this example.

The first conjunct covers any of the three measurements: its actual local Kraus operator is Q_c, while the corresponding announced symbol is 1. The decomposition removes that ideal Q_1 measurement and replaces it by Q_c; the later schedule still uses the announced symbol. The two conclusions say that the affected top edge has no H component on encoded inputs and that the terminal accepted branch is zero. Thus the mismatch is a concrete physical readout substitution, rather than an assumption that rejection already holds.

The second conjunct treats one diagonal unitary phase on any data edge at any cut in the elementary schedule. Star.star(d x)*d x=1 is the unit-phase condition. Every ideal measurement is retained, so its fixed record is the actual record rather than a substituted readout. The same representation includes a phase accompanying an otherwise correctly recorded measurement by placing it immediately before or after that measurement. One scalar works for the entire G-input matrix and hence for all retained logical amplitudes, rather than being chosen for each qubit. It may vanish. The third conjunct separately expresses “can have nonzero accepted amplitude”: there exists a nonconstant unit-phase function on the first top edge, before the all-identity recorded branch, for which both the accepted operator and its scalar are nonzero. Nonconstancy ensures the existence assertion describes an actual relative phase fault. It does not assert nonzero acceptance for every phase fault. The retained map is VM*K of the recorded final coset, preserving the source's logical frame. No individual proof steps, missing-selector lemma or recovery theorem are added as conclusions.

Validation: EndpointCheck.lean defines WrongReadoutRejectionAndScalarAcceptedPhase : Prop using exactly the returned type. The final Lean check exited 0 with no warnings or errors; EndpointCheck.log reports axioms [propext, Classical.choice, Quot.sound]. This checks statement elaboration only, not a proof of Example 5.6; value is null. Every compiler invocation used the prescribed compile-with-slot.sh, shared lock /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, timeout --kill-after=8s 180s after slot acquisition, and Lean v4.36.0-rc2 -j1. An initial deprecated import warning was repaired. No memory failure, compiler timeout or separate slot-wait expiry occurred. The final file contains no sorry, new axiom or native_decide. Finite domains, filters, sums and matrix products remain symbolic; no upstream rebuild or configuration enumeration occurred.

The specific imports are Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic, Mathlib.Data.List.OfFn and Mathlib.LinearAlgebra.Matrix.ConjTranspose. The actual existing Mathlib checkout is 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0; used APIs include Equiv.Perm, Equiv.swap, Finset.filter, Finset.sum, Matrix.conjTranspose, List.ofFn and List.foldl. No Xiao or Physlib supplier declaration is used or credited by this statement check. The existing plan and prerequisite IDs remain unchanged. context.feedback is empty. All new files are confined to /tmp/lean-agent-MLc7qm; the check artifacts are EndpointCheck.lean and EndpointCheck.log. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem WrongReadoutRejectionAndScalarAcceptedPhase : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let RecordSymbol := {r : G // r ∈ representatives}
let Logical := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Operator := Matrix Configuration Configuration Complex
let LocalMatrix := Matrix G G Complex
let Operation := Edge × (Bool × LocalMatrix)
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let z : G → Potential → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ
    (fun q : Potential => if out = z g q then 1 else 0)
let VM : Matrix Configuration Logical Complex := fun out h =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if out = z (Subtype.val h) q then 1 else 0)
let J : RecordSymbol → Matrix G Logical Complex := fun r g h =>
  if g = Subtype.val h * Subtype.val r then 1 else 0
let K : RecordSymbol → Matrix Logical G Complex :=
  fun r => Matrix.conjTranspose (J r)
let P : Operator := VM * Matrix.conjTranspose VM
let onEdge : Edge → LocalMatrix → Operator := fun e m out inp =>
  if ∀ f : Edge, f ≠ e → out f = inp f then m (out e) (inp e) else 0
let left : G → LocalMatrix := fun s x y =>
  if x = s * y then 1 else 0
let right : G → LocalMatrix := fun s x y =>
  if x = y * s⁻¹ then 1 else 0
let cosetProjector : G → LocalMatrix := fun r x y =>
  if x = y ∧ x * r⁻¹ ∈ H then 1 else 0
let measure : Fin 3 → G → Operation := fun x r =>
  (top x, (true, cosetProjector r))
let gauge : Fin 2 → G → Equiv.Perm (Fin 3) → List Operation := fun j s σ =>
  List.ofFn (fun i : Fin 3 =>
    if σ i = 0 then
      (top (Fin.castSucc j), (false, right s))
    else if σ i = 1 then
      (top (Fin.succ j), (false, left s))
    else
      (Sum.inr (j, 1), (false, right s)))
let correction : G → Equiv.Perm (Fin 3) → List Operation := fun r σ =>
  List.ofFn (fun y : Fin 3 => (Sum.inl (2, σ y), (false, right r)))
let schedule : RecordSymbol → RecordSymbol → RecordSymbol →
    Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) →
    List Operation := fun s₁ s₂ r σ₁ σ₂ σR =>
  [measure 0 (Subtype.val s₁)] ++
    gauge 0 (Subtype.val s₁) σ₁ ++
    [measure 1 (Subtype.val s₂)] ++
    gauge 1 (Subtype.val s₂) σ₂ ++
    [measure 2 (Subtype.val r)] ++ correction (Subtype.val r) σR
let run : List Operation → Operator → Operator := fun ops initial =>
  List.foldl (fun state op => onEdge op.1 op.2.2 * state) initial ops
let diagonal : (G → Complex) → LocalMatrix := fun d out inp =>
  if out = inp then d inp else 0
let phaseBranch : List Operation → List Operation → Edge → (G → Complex) → Operator :=
  fun before after e d => run after (onEdge e (diagonal d) * run before 1)
let wrongBranch : List Operation → List Operation → Fin 3 → Operator :=
  fun before after j =>
    run after (onEdge (top j) (cosetProjector c) * run before 1)
(∀ (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (j : Fin 3) (before after : List Operation),
  (if j = 0 then Subtype.val s₁
   else if j = 1 then Subtype.val s₂ else Subtype.val r) = 1 →
  schedule s₁ s₂ r σ₁ σ₂ σR =
    before ++ [(top j, (true, cosetProjector 1))] ++ after →
  onEdge (top j) (cosetProjector 1) * wrongBranch before after j * VG = 0 ∧
  P * wrongBranch before after j * VG = 0) ∧
(∀ (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List Operation) (e : Edge) (d : G → Complex),
  (∀ x : G, Star.star (d x) * d x = 1) →
  schedule s₁ s₂ r σ₁ σ₂ σR = before ++ after →
  ∃ scalar : Complex,
    P * phaseBranch before after e d * VG = scalar • (VM * K r)) ∧
(∃ (r₀ : RecordSymbol) (d : G → Complex) (scalar : Complex),
  Subtype.val r₀ = 1 ∧
  (∀ x : G, Star.star (d x) * d x = 1) ∧
  (∃ x y : G, d x ≠ d y) ∧
  scalar ≠ 0 ∧
  let accepted := P *
    phaseBranch [] (schedule r₀ r₀ r₀ 1 1 1) (top 0) d * VG
  accepted = scalar • (VM * K r₀) ∧ accepted ≠ 0)

```

Immediate internal dependencies: HeraldedCoherentCorrectnessUnderOneFault, TerminalMembershipRestoresMissingSelections, TopEdgeProjectorScalarCompression.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/WrongReadoutRejectionAndScalarAcceptedPhase.json), [proof](Proofs/WrongReadoutRejectionAndScalarAcceptedPhase.lean), [compilation evidence](evidence/WrongReadoutRejectionAndScalarAcceptedPhase-compile.json).

## TerminalMembershipRestoresMissingSelections: Terminal membership inserts the missing ideal selection for accepted diagonal faulty-instrument terms

Main result; compiled and axiom-checked.

### Article

Theorem 5.5 proof and Theorem 5.7 proof, unnumbered missing-projector insertion result — exact quotation from the matching article TeX:
“For a fault replacing a measurement, the corresponding ideal projector might
initially be absent. It can be inserted without changing accepted amplitude.
Indeed, if the first announced symbol is $s_1$, the first top edge is acted on
by right multiplication by $s_1^{-1}$ and never touched again. The terminal
$H$ test on that edge accepts exactly its earlier labels in $Hs_1$.
Likewise the second top edge's terminal $H$ test inserts $Q_{Hs_2}$, and the
last top edge's test after normalization inserts $Q_{Hr}$. Diagonal faulty
terms do not change these labels. All other ideal measurements and feed-forward
operations are those of the fixed record. A wrong valid readout symbol is
therefore either rejected or restored to the corresponding ideal branch
selection in this argument.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 3.15, p. 10:
“\label{def:parallel13}
In one simultaneous measurement layer, test $P_H$ on each of
$h_{0,2}$ and $h_{1,2}$ and measure the three-valued coarse coset
$Q_r$ on $h_{2,2}$. Accept only if the first two binary tests have
outcome ``pass''. For an accepted outcome $r$, apply the three
single-edge gates $T(r)$ in parallel. Its accepted physical branch is
\begin{equation}
 D_r=T(r)Q_{r,h_{2,2}}P_{H,h_{1,2}}P_{H,h_{0,2}}.
 \label{eq:D13}
\end{equation}
All other measurement outcomes mean abort; they do not authorize a
retry of an unknown input state.”

Hypotheses/conventions — Definition 4.1, p. 11:
“Write $B_0=P_H$, $B_1=I-P_H$, so bit zero means pass, and define
\[
 F_{i,j,r}=B_{i,h_{0,2}}B_{j,h_{1,2}}Q_{r,h_{2,2}},
 \qquad i,j\in\{0,1\},\quad r\in\mathcal R.
\]
The nine records with $(i,j)\ne(0,0)$ are preverification aborts.
For the other three records apply $T(r)$, then measure all fifteen
output checks $C_1,\ldots,C_{15}$ from Definition~\ref{def:two-encodings13}.
For a terminal failure-bit record $\kappa\in\{0,1\}^{15}$ put
\[
 \Pi_\kappa=\prod_{j=1}^{15}C_j^{1-\kappa_j}(I-C_j)^{\kappa_j}.
\]
Accept precisely $\kappa=0$, whose projector is $P=V_MV_M^*$.”

Hypotheses/conventions — Definition 5.1, p. 12:
“All recorded coset labels are canonical valid symbols in $\mathcal R$. Classical
processing is reliable and applies each recorded symbol consistently to the
corresponding complete gauge transformation or three-edge right-boundary
correction. The sequential reference has nine elementary one-edge data gates; the parallel fast path has three. A single
fault before terminal verification is either:
\begin{enumerate}
\item an arbitrary quantum operation on one data edge at any time, including
between the one-edge gates comprising a gauge transformation; or
\item replacement of one coarse-coset measurement by an arbitrary one-edge
quantum instrument, with any valid recorded symbol in $\mathcal R$.
\end{enumerate}
Each instrument Kraus operator and its inaccessible environment are included.
A valid-symbol readout substitution is a special case of the second item.
The terminal local checks are ideal, and $P=V_MV_M^*$ denotes their all-pass projector. In the counterexample below $a=(12)$ is the nonidentity element of $H$. A shared controller fault affecting
several data gates is excluded unless it is precisely the consistent
valid-symbol substitution just described.”

Theorem 5.7 proof, pp. 13–14, binary-test and final-coset insertions — exact quotation:
“For a diagonal faulty operator replacing an $H$ test,
the corresponding top edge is not touched by the fast path; its terminal
$H$ test therefore inserts the missing $P_H$ exactly. For a faulty final
coset measurement, the terminal top-right $H$ test after $R^r$ inserts
$Q_{Hr}$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Theorem 5.5 proof and Theorem 5.7 proof, unnumbered missing-projector insertion result; pp. 13–14; matching TeX english/fault-certificate.tex, line 86. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5); def:two-encodings13 = Definition 3.3 (pp. 6–7).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=13)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: the unnumbered missing-projector insertion result in the proofs of Theorems 5.5 and 5.7, pp. 13–14 of Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=13 ; matching english/fault-certificate.tex:86–98 and 139–143. Conventions come from Definitions 2.1, 3.1, 3.3, 3.11, 3.15, 4.1 and 5.1. Read the frozen PDF endpoint pages using PyMuPDF and the matching local TeX, including the actual encoding, gate, instrument and fault-model definitions. The frozen PDF was retrieved from the exact local Git object; its SHA256 is 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. The current canonical PDF has SHA256 4d54bd712558e2e97f8333baf36cae5c9d1f00522d5ccd60341d1c445f05b4ee, and its extracted endpoint-page texts are identical. The fault-certificate TeX is unchanged from the cited revision and has SHA256 403c1fee84243d5ec2c7b51f7e9ba9aed0ceebd516eeb45d153928ac98a53d37.

Checked the complete local counterpart of input.defectReport, source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567, at repository HEAD 3e795560f6f8f48f5e6e447a7302380754f433e8. Also read research/formalization-route-notes.md and source/quantum-foundations-direction.md. No statement defect or missing correction for this exact result is reported. The report's shared-controller limitation is preserved by using each canonical recorded symbol consistently in its complete gate layer. Retain the article endpoint; item.portal is null. Necessary source snapshots were accessible locally; remote URLs were not independently fetched. No unresolved source-access issue remains.

G is exactly Equiv.Perm (Fin 3), multiplying by right-to-left composition. Labels 0,1,2 represent article points 1,2,3. H and R are precisely {e,(12)} and {e,(23),(13)}. C contains the actual nine horizontal and four vertical edge labels. Its horizontal indices agree with the article; vertical first index 0,1 represents article x=1,2. Q indexes the six potentials with that same shift of internal x. The configuration z retains left potential h, right potential e, and every source-times-inverse-target edge convention. mixedTuples restricts exactly the two top internal potentials to H and leaves the other four in G. VM is the source's amplitude-1/72 output encoding, indexed by h in H. P is explicitly the true VM VM-adjoint operator: its inner orbit sum is the expansion of VM-adjoint against an arbitrary physical amplitude function, with coefficient conjugation by Star.star. It is the trusted terminal all-pass operator stipulated in Definitions 4.1 and 5.1, rather than an abstract projector assumed to satisfy insertion identities. The double orbit sums remain symbolic; the 6^13 physical configurations are never enumerated.

selector k s is the actual top-edge projector onto Hs, since x*s-inverse in H is exactly x in Hs. diagonal j d multiplies the basis amplitude by the completely arbitrary complex diagonal Kraus coefficient d of the measured edge. vertexAction implements both horizontal actions and the incoming vertical action at the relevant top vertex; W uses the inverse basis permutation on amplitude functions. T likewise pulls amplitudes back through the complete three-edge right-boundary correction. Consequently the order of sequential is exactly T(r) Q_r W_2(s_2) Q_s2 W_1(s_1) Q_s1, with precisely one selector replaced by its supplied argument X. All other selectors and complete feed-forward gates remain those of the same fixed record.

The first conjunct states, for every valid complete sequential record, each of its three measurement locations, every diagonal coefficient function and every physical input vector, equality of the two accepted output vectors when the missing ideal selector is inserted immediately beside that diagonal replacement. It is the source's accepted-amplitude insertion identity, expressed as an operator identity on the register; in particular it applies to every encoded input without a normalization restriction. No intermediate commuting calculation or scalar-compression proof step is included. The second conjunct states the parallel counterpart. fastLabels uses 1 on the first two top edges, so selector there is exactly P_H; on the final edge it uses the valid announced r. The first two reported bits are fixed to the accepted value zero/pass, as required. Rejected reported branches are outside this endpoint. Each statement is per Kraus component and hence retains any fixed inaccessible-environment index through the arbitrary d. Only a diagonal replacement on the measured edge is asserted here; rejection of off-diagonal terms and the final scalar logical-correctness certificates are separate endpoints.

Material owner clarification: input.request and source/quantum-foundations-direction.md explicitly adopt finite-dimensional quantum mechanics, including orthonormal tensor group bases and the Kraus measurement interpretation. The theorem is the exact linear-algebraic insertion identity within that adopted model, with ideal terminal verification and reliable consistent canonical classical control. The clarification leaves this original mathematical endpoint unchanged; it is not an article defect or an owner amendment. No amendment request ID was supplied or invented. No circuit-level fault distance, noisy-verifier correctness, noise resilience, decoder correctness or guaranteed acceptance is asserted.

EndpointCheck.lean defines TerminalMembershipRestoresMissingSelections using exactly the returned type. It elaborated successfully as Prop through the required compile-with-slot.sh and shared lock, Lean v4.36.0-rc2, -j1, with timeout --kill-after=8s 180s placed after slot acquisition. Exit code 0; the axiom audit reports only propext, Classical.choice and Quot.sound. This checks statement well-formedness, not a proof of the identities; value is null. No memory failure, compiler timeout or slot-wait expiry occurred. Imports were Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic and Mathlib.Algebra.BigOperators.Group.Finset.Basic, using existing compiled outputs only. Mathlib pin is 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. No external Mackey-diagram or Physlib theorem is needed or claimed used for this statement check. The existing plan and prerequisite IDs remain unchanged; this self-contained statement introduces no new prerequisite. context.feedback contains no rejection reasons. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem TerminalMembershipRestoresMissingSelections : letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let V := C → Complex
let z : G → Q → C := fun h q =>
  (fun p =>
    if p.1 = 0 then h * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
let mixedTuples : Finset Q := Finset.filter
  (fun q => q (0, 2) ∈ H ∧ q (1, 2) ∈ H) Finset.univ
let VM : G → V := fun h w =>
  Finset.sum mixedTuples (fun q => if w = z h q then (1 / 72 : Complex) else 0)
let P : V → V := fun ψ w =>
  Finset.sum H (fun h => VM h w *
    Finset.sum mixedTuples (fun q => Star.star (1 / 72 : Complex) * ψ (z h q)))
let selector : Fin 3 → G → V → V := fun k s ψ w =>
  if w.1 (k, 2) * s⁻¹ ∈ H then ψ w else 0
let diagonal : Fin 3 → (G → Complex) → V → V := fun k d ψ w =>
  d (w.1 (k, 2)) * ψ w
let vertexAction : Fin 2 → G → C → C := fun j s w =>
  (fun p =>
    if p.1.val = j.val ∧ p.2 = 2 then w.1 p * s⁻¹
    else if p.1.val = j.val + 1 ∧ p.2 = 2 then s * w.1 p
    else w.1 p,
   fun p => if p = (j, 1) then w.2 p * s⁻¹ else w.2 p)
let W : Fin 2 → G → V → V := fun j s ψ w => ψ (vertexAction j s⁻¹ w)
let boundaryAction : G → C → C := fun r w =>
  ((fun p => if p.1 = 2 then w.1 p * r⁻¹ else w.1 p), w.2)
let T : G → V → V := fun r ψ w => ψ (boundaryAction r⁻¹ w)
let selected : (Fin 3 → G) → Fin 3 → (V → V) → Fin 3 → V → V :=
  fun s j X k => if k = j then X else selector k (s k)
let sequential : (Fin 3 → G) → Fin 3 → (V → V) → V → V := fun s j X ψ =>
  T (s 2) (selected s j X 2
    (W 1 (s 1) (selected s j X 1
      (W 0 (s 0) (selected s j X 0 ψ)))))
let fastLabels : G → Fin 3 → G := fun r k => if k = 2 then r else 1
let parallel : G → Fin 3 → (V → V) → V → V := fun r j X ψ =>
  T r (selected (fastLabels r) j X 2
    (selected (fastLabels r) j X 1 (selected (fastLabels r) j X 0 ψ)))
(∀ s : Fin 3 → G, (∀ k : Fin 3, s k ∈ R) →
  ∀ (j : Fin 3) (d : G → Complex) (ψ : V),
    P (sequential s j (diagonal j d) ψ) =
      P (sequential s j (fun v => diagonal j d (selector j (s j) v)) ψ)) ∧
(∀ r : G, r ∈ R → ∀ (j : Fin 3) (d : G → Complex) (ψ : V),
    P (parallel r j (diagonal j d) ψ) =
      P (parallel r j (fun v => diagonal j d (selector j (fastLabels r j) v)) ψ))
```

Immediate internal dependencies: RefinementToTheDesiredInstrument, TopVertexPotentialUpdate, LocalChecksSpecifyExactlyTheEndpointCodes, RightBoundaryTranslationOfPotentials.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/TerminalMembershipRestoresMissingSelections.json), [proof](Proofs/TerminalMembershipRestoresMissingSelections.lean), [compilation evidence](evidence/TerminalMembershipRestoresMissingSelections-compile.json).

## SingleFaultCertificateForTheParallelFastPath: Theorem 5.7: Single-fault certificate for the parallel fast path

Main result; compiled and axiom-checked.

### Article

Theorem 5.7 — exact quotation from the matching article TeX:
“In the same restricted noise model, allow an arbitrary one-edge instrument
to replace either binary $H$ test, with an arbitrary reported accept/reject
bit, or to replace the final coarse-coset measurement, with any valid
recorded $r\in\mathcal R$. For every accepted reported branch and every fault Kraus
index $\alpha$,
\[
 P T_{r,\alpha}^{\rm fast}V_G
      =\mu_{r,\alpha}V_MK_r.
\]
The same conclusion holds for one arbitrary one-edge quantum fault anywhere
before terminal verification, including during the three separate final
correction gates.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 3.15, p. 10:
“\label{def:parallel13}
In one simultaneous measurement layer, test $P_H$ on each of
$h_{0,2}$ and $h_{1,2}$ and measure the three-valued coarse coset
$Q_r$ on $h_{2,2}$. Accept only if the first two binary tests have
outcome ``pass''. For an accepted outcome $r$, apply the three
single-edge gates $T(r)$ in parallel. Its accepted physical branch is
\begin{equation}
 D_r=T(r)Q_{r,h_{2,2}}P_{H,h_{1,2}}P_{H,h_{0,2}}.
 \label{eq:D13}
\end{equation}
All other measurement outcomes mean abort; they do not authorize a
retry of an unknown input state.”

Hypotheses/conventions — Definition 4.1, p. 11:
“Write $B_0=P_H$, $B_1=I-P_H$, so bit zero means pass, and define
\[
 F_{i,j,r}=B_{i,h_{0,2}}B_{j,h_{1,2}}Q_{r,h_{2,2}},
 \qquad i,j\in\{0,1\},\quad r\in\mathcal R.
\]
The nine records with $(i,j)\ne(0,0)$ are preverification aborts.
For the other three records apply $T(r)$, then measure all fifteen
output checks $C_1,\ldots,C_{15}$ from Definition~\ref{def:two-encodings13}.
For a terminal failure-bit record $\kappa\in\{0,1\}^{15}$ put
\[
 \Pi_\kappa=\prod_{j=1}^{15}C_j^{1-\kappa_j}(I-C_j)^{\kappa_j}.
\]
Accept precisely $\kappa=0$, whose projector is $P=V_MV_M^*$.”

Hypotheses/conventions — Definition 5.1, p. 12:
“All recorded coset labels are canonical valid symbols in $\mathcal R$. Classical
processing is reliable and applies each recorded symbol consistently to the
corresponding complete gauge transformation or three-edge right-boundary
correction. The sequential reference has nine elementary one-edge data gates; the parallel fast path has three. A single
fault before terminal verification is either:
\begin{enumerate}
\item an arbitrary quantum operation on one data edge at any time, including
between the one-edge gates comprising a gauge transformation; or
\item replacement of one coarse-coset measurement by an arbitrary one-edge
quantum instrument, with any valid recorded symbol in $\mathcal R$.
\end{enumerate}
Each instrument Kraus operator and its inaccessible environment are included.
A valid-symbol readout substitution is a special case of the second item.
The terminal local checks are ideal, and $P=V_MV_M^*$ denotes their all-pass projector. In the counterexample below $a=(12)$ is the nonidentity element of $H$. A shared controller fault affecting
several data gates is excluded unless it is precisely the consistent
valid-symbol substitution just described.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Theorem 5.7; p. 13; matching TeX english/fault-certificate.tex, line 112. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5); def:two-encodings13 = Definition 3.3 (pp. 6–7).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=13)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Theorem 5.7, “Single-fault certificate for the parallel fast path,” p. 13 of Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026): https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=13 . Read this frozen PDF page, retrieved from the exact local Git object, and the matching english/fault-certificate.tex:112–124. The frozen PDF SHA256 is 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. Read the needed conventions in Definitions 2.1, 3.1, 3.3, 3.15, 4.1 and 5.1 through their local matching TeX. At observed project HEAD 5f688461c29d660a5455d981c3423744499f1f6c, fault-certificate.tex, physical-construction.tex and complete-instrument.tex are byte-identical to that frozen revision. Their respective SHA256 values are 403c1fee84243d5ec2c7b51f7e9ba9aed0ceebd516eeb45d153928ac98a53d37, 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280 and 964eb6967c8ab57a2db2e373e65654f51f19fd43a055a77c2b973953c1e94db1.

Checked the complete local counterpart of input.defectReport, source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It reports no statement defect or missing correction for this exact theorem. Also read research/formalization-route-notes.md and research/fault-testing/ENGLISH_REVIEW.md. The latter explicitly confirms the parallel binary-instrument extension and arbitrary one-edge Kraus scope. Its historical editorial recommendations do not amend Theorem 5.7. Trusted terminal verification and reliable consistent canonical-symbol control remain essential scope conventions. The shared-controller counterexample concerns an excluded model, not a defect in this theorem. Accordingly source is article; item.portal is null and no Alphabeta portal item is substituted. No required source was inaccessible, and no missing correction was found. Sources were accessed through the matching local repository and frozen Git object; live remote URLs were not independently fetched.

Owner conventions: input.request, source/quantum-foundations-direction.md (SHA256 9c5a9d405e19c5655845ea43f214cd641fe4ad63ce412819b8583e1ba7425a5a), and evidence/owner-quantum-foundations-extension.json adopt finite-dimensional quantum mechanics, orthonormal tensor group bases and the Born/Kraus interpretation. This is a material physical-foundation clarification, not an article defect or a mathematical amendment to this endpoint. No applicable amendment request ID was supplied; none is invented. The statement retains ideal terminal checks, microscopic one-edge operations and the restricted controller model. It makes no assertion of circuit-level fault distance, noisy-verifier correctness, noise resilience, decoder correctness, guaranteed success, or recovery of rejected unknown states.

G is the actual Equiv.Perm (Fin 3), with right-to-left composition. Lean labels 0,1,2 represent article labels 1,2,3; a,b,c are exactly (12),(23),(13). H={1,a} and representatives={1,b,c}. RecordSymbol restricts the announced r to this canonical set without treating it as a group. Logical is the actual H carrier. Edge contains exactly nine horizontal and four vertical edges. Sum.inl (x,y) denotes h_(x,y); Sum.inr (j,y) denotes v_(j+1,y). Potential contains the six internal group labels, with columns 0,1 representing article columns 1,2. z uses precisely source potential times inverse target potential, left boundary g and right boundary identity. VG retains amplitude 1/216 on all six G potentials. VM retains amplitude 1/72, both top potentials in H and four lower potentials unrestricted in G. All these finite sums and the mixedTuples filter remain symbolic.

Complex functions are amplitudes in the stipulated orthonormal configuration basis. P is explicitly VM VM-adjoint, with coefficient conjugation by Star.star, on the entire physical space. This is the source's ideal fifteen-check all-pass operator, not an arbitrary projector assumed to obey the certificate. K r evaluates phi at h*r, exactly the coefficient action of J_r-adjoint for J_r|h>=|h*r>. Thus the right-coset convention, translation side and relative phases are preserved. Local matrices have output index first; onEdge applies the given matrix on precisely one edge and identity on the other twelve factors using Function.update and a symbolic six-term sum.

schedule is exactly the accepted fast path: P_H on h_(0,2), P_H on h_(1,2), Q_r on h_(2,2), then the three separate right multiplications x -> x*r-inverse on h_(2,y). Q_r tests x*r-inverse in H. sigmaM and sigmaR allow every ordering within these disjoint simultaneous layers and expose every elementary fault location. The same canonical recorded r consistently controls all three correction gates. The Boolean tag in Operation marks measurement versus gate metadata; it is not an extra physical system. run executes the chronological list.

Only reported accepted branches occur in this endpoint. Both reported binary bits are therefore fixed to zero/pass and the terminal failure record to all-pass. An arbitrary reported reject bit produces an abort, to which this theorem makes no correctness claim. For a faulty reported-pass measurement, the replacement conjunct removes its ideal projector completely and substitutes an arbitrary local matrix on that measured edge; it does not assume a hidden successful H or coset test. The other measurements and all subsequent correction gates still use the fixed announced record. This covers either binary instrument and the final coarse-coset instrument, including valid-symbol readout substitutions.

The first conjunct inserts an arbitrary local fault on any data edge at every cut of the schedule, including before the first operation, between correction gates and after the last preverification gate. The second replaces any actual elementary operation. Its measurement occurrences give the arbitrary instrument replacements; its gate occurrences explicitly include arbitrary faulty implementations of each separate correction gate. These are alternative permitted single faults, not two simultaneous faults. The list decompositions define the actual faulty branch operators and allowed positions; they do not add conclusions about individual proof steps.

For each fixed r, location and local fault matrix, one scalar is chosen before quantifying all six-dimensional logical amplitude vectors phi. The equality is therefore precisely the operator identity P*T_fast*VG = scalar*VM*K_r, with scalar independent of the retained qubit and its amplitudes. Quantifying an arbitrary fault matrix is the componentwise Kraus formulation: each reported outcome and each inaccessible-environment/Kraus index selects one such matrix, with no averaging or discarding of that index. Completeness of the full instrument does not constrain this homogeneous per-component identity; the unrestricted matrix formulation also permits unnormalized linear components. It adds no correctness or normalization assumption about a decoder or channel. The scalar may be zero and may depend on r, location and Kraus index. Equality on every input vector is the full linear-map identity and hence retains its ordinary tensor-identity interpretation for an external reference. No separate reference theorem, distance conclusion, ideal success probability, example, missing-selector lemma or proof-step assertion is appended.

Validation: EndpointCheck.lean defines SingleFaultCertificateForTheParallelFastPath : Prop using exactly the returned expression. Its shared-slot Lean check exited 0 with no warnings or errors. The definition's axiom audit reports only propext, Classical.choice and Quot.sound. This validates statement elaboration, not a proof of Theorem 5.7; value is null. The sole Lean check used bash compile-with-slot.sh with lock /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, timeout --kill-after=8s 180s placed after slot acquisition, the requested Lean v4.36.0-rc2 binary, and -j1. No memory failure, compiler timeout or separate slot-wait expiry occurred. The expression contains no sorry, new axiom or native_decide. The 6^13 configuration space was not enumerated and no upstream package was rebuilt.

Specific imports were Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic, Mathlib.Data.Matrix.Basic and Mathlib.Data.List.OfFn, using existing compiled outputs. The actual Mathlib checkout pin was verified as 048fffa1dbcd080d3058fab41d8c188168595c22, licensed Apache-2.0. Actual APIs used include Equiv.Perm, Equiv.swap, Finset.filter, Finset.sum, Matrix, Star.star, Function.update, List.ofFn, List.foldl, Fin.castSucc and Fin.succ. No Xiao or Physlib declaration is used or claimed as a proof supplier for this statement-only check. The existing prerequisite plan and IDs are unchanged; no new prerequisite is introduced. context.feedback is empty. All newly written artifacts are confined to the temporary workspace, including EndpointCheck.lean, EndpointCheck.log and proposal.json. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem SingleFaultCertificateForTheParallelFastPath : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let RecordSymbol := {r : G // r ∈ representatives}
let Logical := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Vector := Configuration → Complex
let Potential := Fin 2 × Fin 3 → G
let LocalMatrix := Matrix G G Complex
let Operation := Edge × (Bool × LocalMatrix)
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let z : G → Potential → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let inputBasis : G → Vector := fun g d =>
  (1 / 216 : Complex) * Finset.sum Finset.univ
    (fun q : Potential => if d = z g q then (1 : Complex) else 0)
let outputBasis : Logical → Vector := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if d = z (Subtype.val h) q then (1 : Complex) else 0)
let VG : (G → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun g : G => inputBasis g d * φ g)
let VM : (Logical → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d * φ h)
let K : RecordSymbol → (G → Complex) → Logical → Complex :=
  fun r φ h => φ (Subtype.val h * Subtype.val r)
let P : Vector → Vector := fun ψ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d *
    Finset.sum Finset.univ (fun d' : Configuration =>
      Star.star (outputBasis h d') * ψ d'))
let onEdge : Edge → LocalMatrix → Vector → Vector := fun e m ψ d =>
  Finset.sum Finset.univ (fun t : G =>
    m (d e) t * ψ (Function.update d e t))
let right : G → LocalMatrix := fun s x y =>
  if x = y * s⁻¹ then 1 else 0
let cosetProjector : G → LocalMatrix := fun r x y =>
  if x = y ∧ x * r⁻¹ ∈ H then 1 else 0
let measure : Fin 3 → G → Operation := fun x r =>
  (top x, (true, cosetProjector r))
let correction : G → Equiv.Perm (Fin 3) → List Operation := fun r σ =>
  List.ofFn (fun y : Fin 3 => (Sum.inl (2, σ y), (false, right r)))
let schedule : RecordSymbol → Equiv.Perm (Fin 3) →
    Equiv.Perm (Fin 3) → List Operation := fun r σM σR =>
  List.ofFn (fun i : Fin 3 =>
    measure (σM i) (if σM i = 2 then Subtype.val r else 1)) ++
    correction (Subtype.val r) σR
let run : List Operation → Vector → Vector := fun ops ψ =>
  List.foldl (fun state op => onEdge op.1 op.2.2 state) ψ ops
∀ (r : RecordSymbol) (σM σR : Equiv.Perm (Fin 3)),
  let ops := schedule r σM σR
  (∀ (before after : List Operation) (e : Edge) (fault : LocalMatrix),
    ops = before ++ after →
    ∃ scalar : Complex, ∀ φ : G → Complex,
      P (run after (onEdge e fault (run before (VG φ)))) =
        scalar • VM (K r φ)) ∧
  (∀ (before after : List Operation) (op : Operation) (fault : LocalMatrix),
    ops = before ++ [op] ++ after →
    ∃ scalar : Complex, ∀ φ : G → Complex,
      P (run after (onEdge op.1 fault (run before (VG φ)))) =
        scalar • VM (K r φ))

```

Immediate internal dependencies: OffDiagonalFaultTermsAreRejected, TerminalMembershipRestoresMissingSelections, ParallelProtectedEndpointPrototypeWithHonestCost, BothEndpointCodesHaveQuantumDistanceThree, DedicatedAncillaFaultAndExcludedCommonControl.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixUnitBasis, MathlibReferenceTensorComposition, MathlibReferenceTensorScalar, MathlibPermutedTupleOrder (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/SingleFaultCertificateForTheParallelFastPath.json), [proof](Proofs/SingleFaultCertificateForTheParallelFastPath.lean), [compilation evidence](evidence/SingleFaultCertificateForTheParallelFastPath-compile.json).

## FaultyBinaryAcceptReportIsFilteredByTerminalChecks: Example 5.8: Terminal checks filter a faulty membership-test accept report

Main result; pending.

### Article

Example 5.8 — exact quotation from the matching article TeX:
“A failed first membership test could report acceptance without actually
projecting. If its diagonal component has support outside $H$, the reliable
terminal membership test removes that component. If it has an off-diagonal
component, terminal flatness removes that component. Its remaining accepted
component acts as a scalar on the protected retained qubit. This argument
does not make a faulty terminal membership test reliable; those checks
remain assumptions of the certificate.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 3.15, p. 10:
“\label{def:parallel13}
In one simultaneous measurement layer, test $P_H$ on each of
$h_{0,2}$ and $h_{1,2}$ and measure the three-valued coarse coset
$Q_r$ on $h_{2,2}$. Accept only if the first two binary tests have
outcome ``pass''. For an accepted outcome $r$, apply the three
single-edge gates $T(r)$ in parallel. Its accepted physical branch is
\begin{equation}
 D_r=T(r)Q_{r,h_{2,2}}P_{H,h_{1,2}}P_{H,h_{0,2}}.
 \label{eq:D13}
\end{equation}
All other measurement outcomes mean abort; they do not authorize a
retry of an unknown input state.”

Hypotheses/conventions — Definition 4.1, p. 11:
“Write $B_0=P_H$, $B_1=I-P_H$, so bit zero means pass, and define
\[
 F_{i,j,r}=B_{i,h_{0,2}}B_{j,h_{1,2}}Q_{r,h_{2,2}},
 \qquad i,j\in\{0,1\},\quad r\in\mathcal R.
\]
The nine records with $(i,j)\ne(0,0)$ are preverification aborts.
For the other three records apply $T(r)$, then measure all fifteen
output checks $C_1,\ldots,C_{15}$ from Definition~\ref{def:two-encodings13}.
For a terminal failure-bit record $\kappa\in\{0,1\}^{15}$ put
\[
 \Pi_\kappa=\prod_{j=1}^{15}C_j^{1-\kappa_j}(I-C_j)^{\kappa_j}.
\]
Accept precisely $\kappa=0$, whose projector is $P=V_MV_M^*$.”

Hypotheses/conventions — Definition 5.1, p. 12:
“All recorded coset labels are canonical valid symbols in $\mathcal R$. Classical
processing is reliable and applies each recorded symbol consistently to the
corresponding complete gauge transformation or three-edge right-boundary
correction. The sequential reference has nine elementary one-edge data gates; the parallel fast path has three. A single
fault before terminal verification is either:
\begin{enumerate}
\item an arbitrary quantum operation on one data edge at any time, including
between the one-edge gates comprising a gauge transformation; or
\item replacement of one coarse-coset measurement by an arbitrary one-edge
quantum instrument, with any valid recorded symbol in $\mathcal R$.
\end{enumerate}
Each instrument Kraus operator and its inaccessible environment are included.
A valid-symbol readout substitution is a special case of the second item.
The terminal local checks are ideal, and $P=V_MV_M^*$ denotes their all-pass projector. In the counterexample below $a=(12)$ is the nonidentity element of $H$. A shared controller fault affecting
several data gates is excluded unless it is precisely the consistent
valid-symbol substitution just described.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 5.8; p. 13; matching TeX english/fault-certificate.tex, line 126. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5); def:two-encodings13 = Definition 3.3 (pp. 6–7).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=13)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Example 5.8, p. 13, Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=13 . Read page 13 of that frozen PDF through the exact local Git object and PyMuPDF, and the matching english/fault-certificate.tex, including the example at lines 126–134 and the surrounding fault-model conventions. The PDF SHA256 is 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. At observed project HEAD 5f688461c29d660a5455d981c3423744499f1f6c, fault-certificate.tex and physical-construction.tex are byte-identical to that frozen revision, with SHA256 403c1fee84243d5ec2c7b51f7e9ba9aed0ceebd516eeb45d153928ac98a53d37 and 4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280 respectively. Read the defining lattice, encoding, local projector and accepted-branch conventions in physical-construction.tex and the terminal all-pass convention in complete-instrument.tex; the supplied Definition 2.1 quotation fixes the logical right-coset map.

Checked the full local counterpart of input.defectReport, source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It reports no defective statement or missing correction for this exact example. The distinction between the all-pass operator and differing rejected implementations is preserved. Also consulted the relevant fault-scope and terminal-check passages in research/formalization-route-notes.md and research/fault-testing/ENGLISH_REVIEW.md. The latter finds no blocking defect in the arbitrary-one-edge Kraus argument and confirms the explicit binary-instrument extension. No proof concern was used to alter the endpoint. item.portal is null; no portal or external-literature theorem is substituted. All necessary sources were accessible through the local repository and frozen Git object; live remote URLs were not fetched independently. No missing correction was found.

Owner conventions: applied input.request's distinction between ideal coherence, microscopic one-edge implementation, encoded distance and circuit-level fault distance. Also read the material physical-foundation clarification source/quantum-foundations-direction.md (SHA256 9c5a9d405e19c5655845ea43f214cd641fe4ad63ce412819b8583e1ba7425a5a) and evidence/owner-quantum-foundations-extension.json. Standard finite-dimensional quantum mechanics, orthonormal tensor group bases and the componentwise Born/Kraus interpretation are adopted conventions, not consequences of group algebra or new Lean axioms. That clarification explicitly preserves this original mathematical endpoint; it is not an article defect or an owner amendment of Example 5.8. No applicable amendment request ID was supplied, and none is invented.

G is Equiv.Perm (Fin 3), composed right to left. Lean labels 0,1,2 correspond to article labels 1,2,3; a,b,c are exactly its (12),(23),(13). H is {1,a}; RecordSymbol restricts r to {1,b,c}, without a quotient-group structure. Logical is the H carrier. Edge is the actual thirteen-edge set: nine horizontal edges and four vertical edges. Sum.inr (x,y) is article v_(x+1,y), so Potential's two columns represent its internal columns 1 and 2. z retains source potential times inverse target potential, left boundary g and right boundary identity. VG has amplitude 1/216 on all six unrestricted potentials; VM has amplitude 1/72 with exactly the two top potentials in H. Complex-valued functions represent amplitudes in the stipulated orthonormal bases. K r evaluates the input at h*r, precisely the coefficient formula for J_r-adjoint. P is explicitly VM VM-adjoint on the full physical register, using coefficient conjugation; Definition 4.1 identifies this with the ideal terminal all-pass operator.

LocalMatrix has output row and input column. onEdge applies the matrix on exactly one edge, retaining the other twelve coordinates through Function.update. reportedPassBranch is T(r) Q_r P_(H,h_(1,2)) F_(h_(0,2)): the first binary instrument reports pass but is replaced completely by the arbitrary matrix fault. There is no ideal first membership projector hidden before or after this faulty matrix. The other binary test reports pass, the coarse outcome is the canonical r, and all three right-boundary gates consistently use that r. right implements x -> x*r-inverse; correction applies it separately on h_(2,0), h_(2,1), h_(2,2). This is the complete parallel correction layer; its disjoint factors commute. Only the example's first membership-test replacement is quantified, rather than all locations or both binary instruments from its parent theorem. Each reported-outcome/environment Kraus index is represented by one arbitrary local matrix; no stochastic or diagonal restriction on the fault is imposed. Matrix normalization is unnecessary for the homogeneous componentwise equalities.

The three conjuncts translate precisely the example's three claims. diagonalOutsideH extracts the diagonal entries with their common group label outside H; the actual terminal membership projector on h_(0,2) annihilates that branch on every encoded input. offDiagonal extracts all unequal-index entries; terminalFlatness annihilates that branch on every encoded input. terminalFlatness is the product of the six actual diagonal plaquette projectors, expressed as their simultaneous identity-word predicate: two left triangular, two middle quadrilateral and two right triangular conditions, with the printed orientation and inverses. These are conclusions stated by Example 5.8 itself, not translations of its following proof steps. The final conjunct says the full surviving accepted branch is scalar times VM K_r. Choosing the scalar before quantifying every input amplitude vector makes it independent of the retained qubit and its superposition. It may depend on r and the fault Kraus component and may be zero. By linearity the identity retains its ordinary reference-identity interpretation. No reference theorem or proof-step conclusion is added.

Reliable terminal membership and flatness are the explicitly defined ideal projectors; the last conjunct uses the specified ideal full all-pass P. The example makes no assertion for faulty terminal checks. The accepted report, reliable consistent canonical-symbol processing and single replaced one-edge instrument retain the restricted noise model. There is no claim of guaranteed success, recovery of a rejected unknown state, decoder correctness, general noisy-verifier resilience or circuit-level fault tolerance. Resource counts, endpoint distance and the general single-fault theorem are not appended as conclusions or assumed as arbitrary certificate hypotheses.

Validation: EndpointCheck.lean defines the Prop-valued expression under the exact internal ID FaultyBinaryAcceptReportIsFilteredByTerminalChecks. Its single Lean check exited 0 with no warnings or errors; the axiom audit reports only propext, Classical.choice and Quot.sound. This validates the returned statement's elaboration, not a theorem proof; value is null. The invocation used bash /home/lazyinspirit/Projects/workflow-engines/tools/lean-workflow/compile-with-slot.sh, lock /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, timeout --kill-after=8s 180s after slot acquisition, the required Lean v4.36.0-rc2 executable and -j1. No memory failure, compiler timeout or separate slot-wait expiry occurred. All finite domains, filters and sums remained symbolic; no configuration-space enumeration or upstream rebuild was performed. Specific imports were Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic and Mathlib.Data.Matrix.Basic. The actual Mathlib checkout pin is 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. Actual APIs include Equiv.Perm, Equiv.swap, Matrix, Finset.filter/sum/univ, Fin.castSucc, Fin.succ, Function.update and Star.star. No Xiao or Physlib declaration is used or claimed as a proof supplier for this statement-only translation. Existing prerequisite SingleFaultCertificateForTheParallelFastPath supplied the already translated setup conventions; no new prerequisite or plan item was added. context.feedback is empty. All written artifacts are inside the temporary workspace; no agents were spawned and no remote repository was modified. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem FaultyBinaryAcceptReportIsFilteredByTerminalChecks : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let RecordSymbol := {r : G // r ∈ representatives}
let Logical := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Vector := Configuration → Complex
let Potential := Fin 2 × Fin 3 → G
let LocalMatrix := Matrix G G Complex
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let z : G → Potential → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let inputBasis : G → Vector := fun g d =>
  (1 / 216 : Complex) * Finset.sum Finset.univ
    (fun q : Potential => if d = z g q then (1 : Complex) else 0)
let outputBasis : Logical → Vector := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if d = z (Subtype.val h) q then (1 : Complex) else 0)
let VG : (G → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun g : G => inputBasis g d * φ g)
let VM : (Logical → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d * φ h)
let K : RecordSymbol → (G → Complex) → Logical → Complex :=
  fun r φ h => φ (Subtype.val h * Subtype.val r)
let P : Vector → Vector := fun ψ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d *
    Finset.sum Finset.univ (fun d' : Configuration =>
      Star.star (outputBasis h d') * ψ d'))
let onEdge : Edge → LocalMatrix → Vector → Vector := fun e m ψ d =>
  Finset.sum Finset.univ (fun t : G =>
    m (d e) t * ψ (Function.update d e t))
let right : G → LocalMatrix := fun s x y =>
  if x = y * s⁻¹ then 1 else 0
let cosetProjector : G → LocalMatrix := fun r x y =>
  if x = y ∧ x * r⁻¹ ∈ H then 1 else 0
let membership : LocalMatrix := fun x y =>
  if x = y ∧ x ∈ H then 1 else 0
let terminalMembership : Vector → Vector := fun ψ d =>
  if d (top 0) ∈ H then ψ d else 0
let flat : Configuration → Prop := fun d => ∀ y : Fin 2,
  d (Sum.inl (0, Fin.castSucc y)) * d (Sum.inr (0, y)) *
      (d (Sum.inl (0, Fin.succ y)))⁻¹ = 1 ∧
  d (Sum.inl (1, Fin.castSucc y)) * d (Sum.inr (1, y)) *
      (d (Sum.inl (1, Fin.succ y)))⁻¹ * (d (Sum.inr (0, y)))⁻¹ = 1 ∧
  d (Sum.inl (2, Fin.castSucc y)) *
      (d (Sum.inl (2, Fin.succ y)))⁻¹ * (d (Sum.inr (1, y)))⁻¹ = 1
let terminalFlatness : Vector → Vector := fun ψ d =>
  if flat d then ψ d else 0
let correction : G → Vector → Vector := fun r ψ =>
  onEdge (Sum.inl (2, 2)) (right r)
    (onEdge (Sum.inl (2, 1)) (right r)
      (onEdge (Sum.inl (2, 0)) (right r) ψ))
let reportedPassBranch : RecordSymbol → LocalMatrix → Vector → Vector :=
  fun r fault ψ => correction (Subtype.val r)
    (onEdge (top 2) (cosetProjector (Subtype.val r))
      (onEdge (top 1) membership (onEdge (top 0) fault ψ)))
let diagonalOutsideH : LocalMatrix → LocalMatrix := fun fault x y =>
  if x = y ∧ x ∉ H then fault x y else 0
let offDiagonal : LocalMatrix → LocalMatrix := fun fault x y =>
  if x = y then 0 else fault x y
∀ (r : RecordSymbol) (fault : LocalMatrix),
  (∀ φ : G → Complex,
    terminalMembership
      (reportedPassBranch r (diagonalOutsideH fault) (VG φ)) = 0) ∧
  (∀ φ : G → Complex,
    terminalFlatness
      (reportedPassBranch r (offDiagonal fault) (VG φ)) = 0) ∧
  (∃ scalar : Complex, ∀ φ : G → Complex,
    P (reportedPassBranch r fault (VG φ)) = scalar • VM (K r φ))

```

Immediate internal dependencies: SingleFaultCertificateForTheParallelFastPath, OffDiagonalFaultTermsAreRejected, TerminalMembershipRestoresMissingSelections.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FaultyBinaryAcceptReportIsFilteredByTerminalChecks.json), [proof](Proofs/FaultyBinaryAcceptReportIsFilteredByTerminalChecks.lean), [compilation evidence](evidence/FaultyBinaryAcceptReportIsFilteredByTerminalChecks-compile.json).

## SharedClassicalControlCanInvalidateTheCertificate: Theorem 5.9: Shared classical control can invalidate the certificate

Main result; compiled and axiom-checked.

### Article

Theorem 5.9 — exact quotation from the matching article TeX:
“If one faulty common controller can apply $R^a$ to all three rightmost edges
after a valid normalization, that single controller fault passes every
terminal check and acts as logical $\ket h\mapsto\ket{ha}$.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 3.15, p. 10:
“\label{def:parallel13}
In one simultaneous measurement layer, test $P_H$ on each of
$h_{0,2}$ and $h_{1,2}$ and measure the three-valued coarse coset
$Q_r$ on $h_{2,2}$. Accept only if the first two binary tests have
outcome ``pass''. For an accepted outcome $r$, apply the three
single-edge gates $T(r)$ in parallel. Its accepted physical branch is
\begin{equation}
 D_r=T(r)Q_{r,h_{2,2}}P_{H,h_{1,2}}P_{H,h_{0,2}}.
 \label{eq:D13}
\end{equation}
All other measurement outcomes mean abort; they do not authorize a
retry of an unknown input state.”

Hypotheses/conventions — Definition 4.1, p. 11:
“Write $B_0=P_H$, $B_1=I-P_H$, so bit zero means pass, and define
\[
 F_{i,j,r}=B_{i,h_{0,2}}B_{j,h_{1,2}}Q_{r,h_{2,2}},
 \qquad i,j\in\{0,1\},\quad r\in\mathcal R.
\]
The nine records with $(i,j)\ne(0,0)$ are preverification aborts.
For the other three records apply $T(r)$, then measure all fifteen
output checks $C_1,\ldots,C_{15}$ from Definition~\ref{def:two-encodings13}.
For a terminal failure-bit record $\kappa\in\{0,1\}^{15}$ put
\[
 \Pi_\kappa=\prod_{j=1}^{15}C_j^{1-\kappa_j}(I-C_j)^{\kappa_j}.
\]
Accept precisely $\kappa=0$, whose projector is $P=V_MV_M^*$.”

Hypotheses/conventions — Definition 5.1, p. 12:
“All recorded coset labels are canonical valid symbols in $\mathcal R$. Classical
processing is reliable and applies each recorded symbol consistently to the
corresponding complete gauge transformation or three-edge right-boundary
correction. The sequential reference has nine elementary one-edge data gates; the parallel fast path has three. A single
fault before terminal verification is either:
\begin{enumerate}
\item an arbitrary quantum operation on one data edge at any time, including
between the one-edge gates comprising a gauge transformation; or
\item replacement of one coarse-coset measurement by an arbitrary one-edge
quantum instrument, with any valid recorded symbol in $\mathcal R$.
\end{enumerate}
Each instrument Kraus operator and its inaccessible environment are included.
A valid-symbol readout substitution is a special case of the second item.
The terminal local checks are ideal, and $P=V_MV_M^*$ denotes their all-pass projector. In the counterexample below $a=(12)$ is the nonidentity element of $H$. A shared controller fault affecting
several data gates is excluded unless it is precisely the consistent
valid-symbol substitution just described.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Theorem 5.9; p. 14; matching TeX english/fault-certificate.tex, line 151. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5); def:two-encodings13 = Definition 3.3 (pp. 6–7).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=14)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article endpoint: Theorem 5.9, “Shared classical control can invalidate the certificate,” page 14 of Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=14 ; matching english/fault-certificate.tex:151–155. Read the original PDF page 14 recovered from that exact local Git revision, the matching local TeX, and the concrete setup in english/physical-construction.tex:18–145 and context.item.article. The original PDF SHA256 is 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. The fault-certificate TeX SHA256 is 403c1fee84243d5ec2c7b51f7e9ba9aed0ceebd516eeb45d153928ac98a53d37; its local bytes equal the cited revision. Remote GitHub URLs were not independently fetched; their exact local source counterparts were accessible.

Checked the complete local counterpart of input.defectReport, source/status-and-corrections.md, at observed repository HEAD 5f688461c29d660a5455d981c3423744499f1f6c, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It records this shared-fanout logical fault as a proved limitation, not a defect requiring a different endpoint. Read the fault-testing English review, the relevant construction-review section, and research/formalization-route-notes.md. Both reviews explicitly confirm this exact counterexample. Their editorial qualifications concern other statements or terminology and do not correct Theorem 5.9. No statement defect, inaccessible necessary local source, or missing correction affecting this endpoint was found. Retain the article source; item.portal is null and no Alphabeta portal substitution applies.

G is the actual permutation group on Fin 3 with right-to-left composition. Point indices 0,1,2 correspond to article labels 1,2,3; a is (12), H is precisely {e,a}, and M is the actual two-element logical subtype H. E contains all nine horizontal and four vertical oriented edges, and C is the full physical group-configuration basis. Internal column indices 0,1 represent article columns 1,2. Horizontal coordinates retain their article values. Fin.castSucc and Fin.succ select adjacent rows without wraparound. z uses the left boundary potential g, right boundary identity, and the precise oriented noncommutative products. mixedTuples restricts exactly the two top potentials to H, leaving all four lower potentials arbitrary in G. VM is the actual output encoding with coefficient 1/72, not an unspecified encoding satisfying an assumed branch identity. Complex coefficient functions with their orthonormal configuration basis represent the full physical Hilbert space; matrix rows are outputs and columns are inputs.

boundaryAction r right-multiplies exactly the three h_(2,y) labels by r inverse and fixes every other edge. fault is its permutation matrix at a, representing the single shared-controller event in the theorem. Since a is an involution, this is exactly the printed R^a on all three rightmost edges. logicalRightA has entry one precisely when its output logical label is its input label times a, so it is the actual logical ket h to ket ha permutation, exchanging e and a. The first conclusion asserts the physical/logical intertwining identity on every complex logical vector, retaining arbitrary relative phase and allowing unnormalized branch vectors. The hypothesis “after a valid normalization” is expressed by taking the fault's input to be VM applied to an arbitrary logical vector: this is the normalized mixed output code, including any branch scalar. It does not require the preverification input to be an arbitrary physical vector. No extra restriction to one record, one logical basis state, or a known input is imposed. The earlier canonical coset records and normalization circuit are not parameters of this post-normalization operation. The common controller's extra a command is explicitly outside the reliable canonical-symbol controller model; it is not silently treated as a permitted one-edge fault or as a valid canonical readout substitution.

outputChecks is the actual fifteen-check list: six identity-flux matrices using all six printed plaquette words; six vertex-average matrices, with H at the two top vertices and G at the other four; and all three top-edge H membership projectors. src, tgt and action include every incident horizontal and vertical edge, with outgoing left multiplication and incoming inverse right multiplication. The second conclusion states that each of these fifteen operators individually fixes the faulty encoded vector. Thus all ideal terminal checks pass, rather than merely asserting membership in an unspecified accepted space. Combined with the explicit logical permutation, these are exactly the theorem's two conclusions. No potential-translation proof step, adjacent Bell-state example, broader fault certificate, distance theorem, or verifier implementation claim is added.

Applied input.request's scope conventions: this is an ideal microscopic counterexample to unrestricted shared classical fanout protection. It does not establish noisy-terminal-verifier correctness, circuit-level fault distance, noise resilience or decoder correctness. Read source/quantum-foundations-direction.md and evidence/owner-quantum-foundations-extension.json. The material owner clarification explicitly adopts finite-dimensional quantum mechanics, orthonormal group bases and Born/Kraus measurement semantics while leaving the original mathematical endpoints unchanged. It is recorded as a physical-foundation clarification, not an article defect or mathematical amendment to this theorem. No amendment request ID for Theorem 5.9 was supplied or invented. The type introduces no physical postulate as a new Lean axiom; certainty of ideal checks has its exact fixed-vector meaning.

EndpointCheck.lean successfully elaborated this exact returned expression as the Prop-valued declaration SharedClassicalControlCanInvalidateTheCertificate, using its internal prerequisite ID. The axiom audit reports only propext, Classical.choice and Quot.sound. This checks statement well-formedness, not a proof of Theorem 5.9; value is null. The Lean invocation used bash compile-with-slot.sh with the supplied /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, then timeout --kill-after=8s 180s, Lean v4.36.0-rc2 and -j1. The compiler timeout began after slot acquisition; it exited 0 without warnings. No memory failure, compiler timeout or separate slot-wait expiry occurred. Imports were the existing compiled Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic and Mathlib.LinearAlgebra.Matrix.ConjTranspose. All configuration sums and the filtered potential domain stayed symbolic; no upstream rebuild was performed. The checked Mathlib revision is 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. Actual statement APIs include Equiv.Perm, Equiv.swap, Finset.filter, Finset.sum, Finset.card and Matrix.mulVec. No Physlib or Xiao declaration is needed or claimed used for this statement-only elaboration. Existing planned dependencies RightBoundaryTranslationOfPotentials and LocalChecksSpecifyExactlyTheEndpointCodes remain unchanged as proof suppliers; they are not added as hypotheses. No new prerequisite IDs, axioms or proof obligations are introduced. context.feedback is empty. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem SharedClassicalControlCanInvalidateTheCertificate : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let O := Sum (Sum F V) (Fin 3)
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
let B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
let avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
let membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
let outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let boundaryAction : G → C → C := fun r d e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then d e * r⁻¹ else d e
  | Sum.inr _ => d e
let fault : Matrix C C Complex := fun out inp =>
  if out = boundaryAction a inp then 1 else 0
let logicalRightA : Matrix M M Complex := fun out inp =>
  if Subtype.val out = Subtype.val inp * a then 1 else 0
∀ ψ : M → Complex,
  Matrix.mulVec fault (Matrix.mulVec VM ψ) =
    Matrix.mulVec VM (Matrix.mulVec logicalRightA ψ) ∧
  ∀ i : O,
    Matrix.mulVec (outputChecks i) (Matrix.mulVec fault (Matrix.mulVec VM ψ)) =
      Matrix.mulVec fault (Matrix.mulVec VM ψ)
```

Immediate internal dependencies: RightBoundaryTranslationOfPotentials, LocalChecksSpecifyExactlyTheEndpointCodes.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/SharedClassicalControlCanInvalidateTheCertificate.json), [proof](Proofs/SharedClassicalControlCanInvalidateTheCertificate.lean), [compilation evidence](evidence/SharedClassicalControlCanInvalidateTheCertificate-compile.json).

## CommonControllerUndetectedBellStateFlip: Example 5.10: An accepted orthogonal Bell-state flip caused by common control

Main result; compiled and axiom-checked.

### Article

Example 5.10 — exact quotation from the matching article TeX:
“On the ideal branch $r=e$, a command $a$ instead of $e$ takes the retained
reference Bell state to its orthogonal bit-flipped Bell state, with unchanged
reported coset and certain terminal acceptance. Protecting the output quantum
code does not protect an arbitrary controller with unbounded data fanout.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 3.15, p. 10:
“\label{def:parallel13}
In one simultaneous measurement layer, test $P_H$ on each of
$h_{0,2}$ and $h_{1,2}$ and measure the three-valued coarse coset
$Q_r$ on $h_{2,2}$. Accept only if the first two binary tests have
outcome ``pass''. For an accepted outcome $r$, apply the three
single-edge gates $T(r)$ in parallel. Its accepted physical branch is
\begin{equation}
 D_r=T(r)Q_{r,h_{2,2}}P_{H,h_{1,2}}P_{H,h_{0,2}}.
 \label{eq:D13}
\end{equation}
All other measurement outcomes mean abort; they do not authorize a
retry of an unknown input state.”

Hypotheses/conventions — Definition 4.1, p. 11:
“Write $B_0=P_H$, $B_1=I-P_H$, so bit zero means pass, and define
\[
 F_{i,j,r}=B_{i,h_{0,2}}B_{j,h_{1,2}}Q_{r,h_{2,2}},
 \qquad i,j\in\{0,1\},\quad r\in\mathcal R.
\]
The nine records with $(i,j)\ne(0,0)$ are preverification aborts.
For the other three records apply $T(r)$, then measure all fifteen
output checks $C_1,\ldots,C_{15}$ from Definition~\ref{def:two-encodings13}.
For a terminal failure-bit record $\kappa\in\{0,1\}^{15}$ put
\[
 \Pi_\kappa=\prod_{j=1}^{15}C_j^{1-\kappa_j}(I-C_j)^{\kappa_j}.
\]
Accept precisely $\kappa=0$, whose projector is $P=V_MV_M^*$.”

Hypotheses/conventions — Definition 5.1, p. 12:
“All recorded coset labels are canonical valid symbols in $\mathcal R$. Classical
processing is reliable and applies each recorded symbol consistently to the
corresponding complete gauge transformation or three-edge right-boundary
correction. The sequential reference has nine elementary one-edge data gates; the parallel fast path has three. A single
fault before terminal verification is either:
\begin{enumerate}
\item an arbitrary quantum operation on one data edge at any time, including
between the one-edge gates comprising a gauge transformation; or
\item replacement of one coarse-coset measurement by an arbitrary one-edge
quantum instrument, with any valid recorded symbol in $\mathcal R$.
\end{enumerate}
Each instrument Kraus operator and its inaccessible environment are included.
A valid-symbol readout substitution is a special case of the second item.
The terminal local checks are ideal, and $P=V_MV_M^*$ denotes their all-pass projector. In the counterexample below $a=(12)$ is the nonidentity element of $H$. A shared controller fault affecting
several data gates is excluded unless it is precisely the consistent
valid-symbol substitution just described.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 5.10; p. 14; matching TeX english/fault-certificate.tex, line 156. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5); def:two-encodings13 = Definition 3.3 (pp. 6–7).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=14)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Example 5.10, page 14 of Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=14 ; matching english/fault-certificate.tex:156–161. Read the original PDF from this exact local Git revision, including pages 2, 6–7, 10–12 and 14 for the applicable conventions, reference-entangled branch, terminal projector and controller limitation. PDF SHA256: 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. Read the corresponding local TeX; fault-certificate.tex SHA256 is 403c1fee84243d5ec2c7b51f7e9ba9aed0ceebd516eeb45d153928ac98a53d37. Both fault-certificate.tex and physical-construction.tex agree byte-for-byte with the frozen revision. The local original PDF was read with PyMuPDF. Live HTTP URLs were not independently fetched; their exact local counterparts were accessible. No necessary source was inaccessible.

Checked the entire local counterpart of input.defectReport, source/status-and-corrections.md, at observed HEAD 5f688461c29d660a5455d981c3423744499f1f6c, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It records the shared-fanout logical fault as a proved limitation, not a statement defect. Also read the relevant controller sections in research/fault-testing/ENGLISH_REVIEW.md and research/construction/ENGLISH_REVIEW.md, and research/formalization-route-notes.md. Both reviews confirm the accepted orthogonal Bell-state flip. No statement defect or missing correction affecting this exact example was found. The original article endpoint is retained. item.portal is null; no Alphabeta portal item or substitution reason applies.

G is the actual symmetric group Equiv.Perm (Fin 3), with right-to-left composition. Lean points 0,1,2 represent article points 1,2,3. Thus a,b,c are precisely (12),(23),(13), H={e,a}, and symbol maps record indices 0,1,2 to the canonical symbols e,b,c. label maps logical indices 0,1 to e,a, enumerating exactly the original logical space C[H]. E contains all nine horizontal and four vertical oriented edges. Sum.inl (x,y) represents h_(x,y); Sum.inr (x,y) represents v_(x+1,y). Internal potential column indices 0,1 represent physical columns 1,2. z uses exactly the article's left boundary g, right boundary e and oriented products u_source*u_target inverse. Fin.castSucc and Fin.succ select the adjacent rows without wraparound. mixedTuples restricts precisely the two top potentials to H and leaves the other four arbitrary in G. VM has the exact coefficient 1/72 on that orbit, with no abstract isometry or desired action assumed.

J represents the canonical three-valued recorded coset, the original six-level reference C[G], and the full thirteen-edge physical Hilbert space, using orthonormal coordinate bases. The reference has not been replaced by a smaller system: only its e and a coordinates are occupied in this conditional branch. bell is exactly the normalized retained state on the ideal r=e branch: the classical record is e and the quantum state is (|e>_R V_M|e> + |a>_R V_M|a>)/sqrt(2). This is the conditional normalization of the accepted reference-entangled state displayed in Example 3.18, not an assertion of deterministic branch success. Its input preparation, all-record branch identity and success probability are not additional endpoints here.

boundary r performs precisely the three right-boundary gates T(r): it right-multiplies each h_(2,y) label by r inverse, leaving all other edges fixed. faulty is the actual coefficient action of T(a), obtained by pulling back through boundary (a inverse). This inverse is required when permutation gates act on coefficient functions. The record and reference coordinates are unchanged by this operation. The ideal command on the selected branch is e; replacing that command by a therefore gives exactly faulty. a is the noncanonical element of H and is not treated as an allowed canonical readout symbol or as a one-edge quantum fault.

flippedBell is explicitly (|e>_R V_M|a> + |a>_R V_M|e>)/sqrt(2), with the same recorded e. The conclusions give the exact state equality, unit squared norms and zero complex inner product. They express an orthogonal bit-flipped Bell state with the actual complex amplitudes, rather than only a basis-population change. P is the coordinate formula for V_M V_M adjoint, including coefficient conjugation. By Definition 4.1 it is the ideal terminal fifteen-check all-pass projector. terminal applies P only to the data, preserving reference and record. Its fixed-vector conclusion, together with unit norm, states certain terminal acceptance under the adopted Born rule. The final equality gives the recorded coset's full probability distribution after the faulty command: probability one for canonical e and zero for b and c. The initial bell already has exactly that record, so the reported coset is unchanged. No arbitrary accepted-space predicate, noise resilience, decoder correctness or desired fault identity appears as a hypothesis. No individual potential-update, orbit-bijection or other proof step is translated.

Applied input.request's explicit owner conventions: distinguish ideal coherence, microscopic implementation, encoded distance and circuit-level fault distance. This example demonstrates a specific excluded common-controller fault before trusted terminal verification. It does not assert a circuit-level fault-tolerance theorem, noisy-verifier correctness, or protection against arbitrary shared classical control. Read source/quantum-foundations-direction.md, evidence/owner-quantum-foundations-extension.json and the physical-model portion of english/quantum-foundations.tex. The material owner clarification adopts finite-dimensional quantum mechanics, orthonormal tensor bases, reference-identity extension and Born/Kraus semantics. It changes no mathematical endpoint here and introduces no Lean axiom. This is a scope/foundation clarification, not an original-article defect or a mathematical owner amendment to Example 5.10; no separate amendment request ID was supplied or invented.

EndpointCheck.lean successfully elaborated exactly this returned type as the Prop-valued declaration CommonControllerUndetectedBellStateFlip, using the selected internal ID. The final compiler invocation exited 0 without warnings. Its expression axiom audit reports only propext, Classical.choice and Quot.sound. This checks the statement's well-formedness, not a proof of the theorem; value is null. Every Lean check used the prescribed bash compile-with-slot.sh wrapper, shared lock /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, timeout --kill-after=8s 180s after slot acquisition, Lean v4.36.0-rc2 and -j1. No memory failure, compiler timeout or separate slot-wait expiry occurred. All finite sums, the full configuration domain and mixed-potential filter remained symbolic. Existing compiled outputs were used without an upstream rebuild.

The final specific imports were Mathlib.GroupTheory.Perm.Fin, Mathlib.Basic.Complex.Basic, Mathlib.Analysis.Real.Sqrt and Mathlib.Data.Matrix.Basic. The actual Mathlib checkout is 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. Actual statement APIs include Equiv.Perm, Equiv.swap, Matrix, Finset.filter, Finset.sum, Real.sqrt and Star.star. The reference/record identity extension is written directly in coordinates; Matrix.mul_kronecker_mul is not needed for statement elaboration and no proof use is claimed. No Physlib or Xiao declaration is used or credited by this statement-only check. SharedClassicalControlCanInvalidateTheCertificate remains the existing planned proof supplier, not an assumption in the type. No new prerequisite ID or plan item is introduced. context.feedback is empty, so there are no supplied rejection reasons to repair. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem CommonControllerUndetectedBellStateFlip : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let symbol : Fin 3 → G := fun r => if r = 0 then 1 else if r = 1 then b else c
let label : Fin 2 → G := fun h => if h = 0 then 1 else a
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VM : Matrix C (Fin 2) Complex := fun cfg h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if cfg = z (label h) q then 1 else 0)
let boundary : G → C → C := fun r cfg e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then cfg e * r⁻¹ else cfg e
  | Sum.inr _ => cfg e
let P : (C → Complex) → (C → Complex) := fun ψ cfg =>
  Finset.sum Finset.univ (fun h : Fin 2 => VM cfg h *
    Finset.sum Finset.univ (fun d : C => Star.star (VM d h) * ψ d))
let J := Fin 3 × (G × C)
let β : Complex := ((Real.sqrt 2 : Real) : Complex)⁻¹
let bell : J → Complex := fun x =>
  if x.1 = 0 then β * Finset.sum Finset.univ (fun h : Fin 2 =>
    if x.2.1 = label h then VM x.2.2 h else 0) else 0
let flippedBell : J → Complex := fun x =>
  if x.1 = 0 then β * Finset.sum Finset.univ (fun h : Fin 2 =>
    if x.2.1 = label h then VM x.2.2 (if h = 0 then 1 else 0) else 0) else 0
let faulty : J → Complex := fun x =>
  bell (x.1, (x.2.1, boundary (a⁻¹) x.2.2))
let inner : (J → Complex) → (J → Complex) → Complex := fun ψ φ =>
  Finset.sum Finset.univ (fun x : J => Star.star (ψ x) * φ x)
let terminal : (J → Complex) → (J → Complex) := fun ψ x =>
  P (fun cfg => ψ (x.1, (x.2.1, cfg))) x.2.2
faulty = flippedBell ∧
inner bell bell = 1 ∧
inner flippedBell flippedBell = 1 ∧
inner bell flippedBell = 0 ∧
terminal faulty = faulty ∧
∀ r : Fin 3,
  Finset.sum Finset.univ (fun x : G × C =>
    Star.star (faulty (r, x)) * faulty (r, x)) =
      if symbol r = 1 then 1 else 0
```

Immediate internal dependencies: SharedClassicalControlCanInvalidateTheCertificate, LocalChecksSpecifyExactlyTheEndpointCodes.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixKroneckerComposition (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/CommonControllerUndetectedBellStateFlip.json), [proof](Proofs/CommonControllerUndetectedBellStateFlip.lean), [compilation evidence](evidence/CommonControllerUndetectedBellStateFlip-compile.json).

## TriangularFluxAncillaExtraction: Example 6.2: Three-control extraction of a triangular flux word

Main result; compiled and axiom-checked.

### Article

Example 6.2 — exact quotation from the matching article TeX:
“A triangular flux word $xyz^{-1}$ can be accumulated into a group
ancilla initially $e$ using three reversible controlled multiplications.
Right multiplication by $x$, then by $y$, then by $z^{-1}$ yields that
word. Accepting the ancilla value $e$ projects onto exactly the flat
basis configurations without distinguishing their individual labels.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 6.1, p. 14:
“A six-level group register, a binary flag and a three-valued coset
register are native systems. One controlled group multiplication between
two group registers counts as one two-system gate. A reversible controlled
binary-predicate write or controlled coset-label addition into its smaller
ancilla also counts as one two-system gate; these are distinct native
permutations, not multiplications in $S_3$ on a binary or ternary set. Arbitrary single-register
basis changes, preparations and readouts are counted separately. This is
a finite-group circuit budget, rather than a compilation into physical
qubit gates. Each check has a dedicated ancilla during its extraction.
The two $H$-vertex ancillas use two-dimensional $H$ registers;
the other vertex and flux ancillas use six-dimensional group registers.
All gates and readouts in the terminal verifier are trusted here.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 6.2; p. 14; matching TeX english/trusted-verifier.tex, line 16. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=14)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Original article endpoint: Example 6.2, p. 14, Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=14 ; matching english/trusted-verifier.tex:16-22. Read the local PDF page 14, Definition 2.1 on page 2, and the matching TeX, including Definition 6.1. The PDF SHA256 is 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. The local PDF and trusted-verifier.tex have no difference from the cited pinned revision. The article endpoint is authoritative; item.portal is null and no portal substitution is made.

Checked the complete input.defectReport through its local counterpart source/status-and-corrections.md at repository HEAD baacf5ff0b52741c653a11c00188abc73348791c, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It reports no statement defect or correction to Example 6.2. Read the relevant native-gate clarification in research/construction/ENGLISH_REVIEW.md, research/formalization-route-notes.md, research/diagram-adjoint-conventions.md, and source/quantum-foundations-direction.md. The earlier resource-budget wording concern was resolved in the frozen Definition 6.1; it does not change this three-group-multiplication example. The diagram-adjoint qualification does not alter these explicitly defined same-side physical operations. No necessary source was inaccessible and no missing correction was identified. GitHub sources were checked via local repository snapshots, not a live HTTP request. PDF text was read using PyMuPDF after pdftotext was found unavailable.

G is exactly Equiv.Perm (Fin 3), with right-to-left permutation composition; identity 1 represents e. C is the ordered triple of local data labels, with q 0=x, q 1=y, q 2=z. A is that triple together with its dedicated six-level group ancilla. The word is exactly x*y*z inverse, without commuting factors. Matrices are coordinates in the stipulated orthonormal product group basis, so conjugate-transpose identities express genuine unitary reversibility. These are the local triangle factors; their maps extend by the identity on the other lattice registers. The subgroup, coset representatives, gauge operators and code encodings in the supplied contextual conventions do not occur in this local flux-extraction endpoint and are not substituted for its three independent group labels.

The three concrete gate matrices preserve every data label. Gate k updates only the ancilla, by right multiplication controlled only by data factor k: x at k=0, y at k=1, and z inverse at k=2. This explicit dependence and the identity on all other data factors specify exactly one native two-system controlled multiplication per gate, as in Definition 6.1. Unitarity of every one of these three actual matrices is a conclusion, not an assumed circuit property. circuit=gate 2*(gate 1*gate 0) applies the gates in the article's chronological order. prepare initializes the ancilla to e, readIdentity contracts only its e basis outcome, and flat is independently the diagonal matrix selecting word=e. These matrices and every finite sum implicit in their products stay symbolic; no dense matrix or configuration enumeration is performed.

The coherent accumulation equation holds for every complex data-amplitude function, including arbitrary superpositions, and leaves all data amplitudes unchanged while recording their word in the ancilla. The accepted Kraus equality is readIdentity*(circuit*prepare)=flat. Self-adjointness and idempotence state that flat is an orthogonal projector, and the final arbitrary-amplitude formula retains exactly every flat amplitude with its original phase. In particular there is no measurement of the individual data labels and no extra dephasing within the flat sector. No normalization assumption is necessary for a linear-operator equality; it applies in particular to normalized physical states. Only the selected example's operational statement is translated, not the neighboring resource-count proposition or the individual steps of its proof.

Material owner scope clarification from input.request and source/quantum-foundations-direction.md: this is an ideal microscopic local-operation implementation using trusted gates/readout and the adopted finite-dimensional Hilbert-space, unitary-ancilla and Born/Kraus measurement conventions. The identification of an ancilla contraction with an accepted physical branch uses that adopted quantum model. It supplies no encoded-distance theorem, noisy-verifier guarantee, circuit-level fault distance, noise-resilience assumption, or decoder-correctness assumption. This clarification is not an original-article defect or a mathematical owner amendment. No amendment request ID was supplied or invented. No rejection reasons were supplied in context.feedback.

EndpointCheck.lean elaborated the exact returned expression as the proposition TriangularFluxAncillaExtraction. The successful shared-slot check used the required compile-with-slot.sh wrapper, Lean v4.36.0-rc2, -j1, and a 180-second compiler timeout beginning after slot acquisition; it exited 0 without warnings. The recursive proposition-expression axiom audit reports only propext, Classical.choice and Quot.sound. This validates the statement expression, not a proof of its conclusions; value is null. An initial import-path check failed because Mathlib.LinearAlgebra.Matrix.Mul does not exist; the import was repaired to Mathlib.Data.Matrix.Mul before the successful check. No memory failure, compiler timeout or slot-wait deadline occurred. Final specific imports are Mathlib.GroupTheory.Perm.Fin, Mathlib.LinearAlgebra.Matrix.ConjTranspose, Mathlib.Data.Matrix.Mul and Mathlib.Basic.Complex.Basic. Existing compiled outputs were used without rebuilding upstream. Mathlib is pinned at 048fffa1dbcd080d3058fab41d8c188168595c22, licensed Apache-2.0; actual APIs include Equiv.Perm, Matrix, Matrix.conjTranspose and Matrix.mulVec. The registered FiniteProjectiveMeasurement definition is not needed to state this concrete ancilla/projector identity; its projective-measurement convention is expressed explicitly by the actual matrices. No new prerequisite ID, axiom, assumed helper theorem, sorry or native_decide is introduced. No physicslib or external Mackey-diagram declaration is used or claimed as a supplier for this endpoint. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem TriangularFluxAncillaExtraction : let G := Equiv.Perm (Fin 3)
let C := Fin 3 → G
let A := C × G
let word : C → G := fun q => q 0 * q 1 * (q 2)⁻¹
let gate : Fin 3 → Matrix A A Complex := fun k p q =>
  if p.1 = q.1 ∧
      p.2 = q.2 * (if k = 2 then (q.1 k)⁻¹ else q.1 k) then
    (1 : Complex)
  else 0
let circuit : Matrix A A Complex := gate 2 * (gate 1 * gate 0)
let prepare : Matrix A C Complex := fun p q =>
  if p = (q, 1) then (1 : Complex) else 0
let readIdentity : Matrix C A Complex := fun p q =>
  if q = (p, 1) then (1 : Complex) else 0
let flat : Matrix C C Complex := fun p q =>
  if p = q ∧ word q = 1 then (1 : Complex) else 0
(∀ k : Fin 3,
  Matrix.conjTranspose (gate k) * gate k = 1 ∧
    gate k * Matrix.conjTranspose (gate k) = 1) ∧
(∀ ψ : C → Complex,
  Matrix.mulVec (circuit * prepare) ψ =
    fun p : A => if p.2 = word p.1 then ψ p.1 else 0) ∧
readIdentity * (circuit * prepare) = flat ∧
Matrix.conjTranspose flat = flat ∧
flat * flat = flat ∧
(∀ ψ : C → Complex,
  Matrix.mulVec (readIdentity * (circuit * prepare)) ψ =
    fun q : C => if word q = 1 then ψ q else 0)
```

Immediate internal dependencies: FiniteProjectiveMeasurement.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/TriangularFluxAncillaExtraction.json), [proof](Proofs/TriangularFluxAncillaExtraction.lean), [compilation evidence](evidence/TriangularFluxAncillaExtraction-compile.json).

## LocalCheckExtractionAndResourceCount: Proposition 6.3: Local check extraction and resource count

Main result; compiled and axiom-checked.

### Article

Proposition 6.3 — exact quotation from the matching article TeX:
“The joint all-pass operator of the fifteen output checks has an exact ideal ancilla implementation
using 43 controlled two-system gates, fifteen ancilla preparations and
fifteen readouts, together with six inverse basis changes before the
vertex-ancilla readouts. The largest check touches four data edges.
The parallel preverification part adds three controlled two-system gates,
three preparations, three readouts and three single-data permutations.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 3.15, p. 10:
“\label{def:parallel13}
In one simultaneous measurement layer, test $P_H$ on each of
$h_{0,2}$ and $h_{1,2}$ and measure the three-valued coarse coset
$Q_r$ on $h_{2,2}$. Accept only if the first two binary tests have
outcome ``pass''. For an accepted outcome $r$, apply the three
single-edge gates $T(r)$ in parallel. Its accepted physical branch is
\begin{equation}
 D_r=T(r)Q_{r,h_{2,2}}P_{H,h_{1,2}}P_{H,h_{0,2}}.
 \label{eq:D13}
\end{equation}
All other measurement outcomes mean abort; they do not authorize a
retry of an unknown input state.”

Hypotheses/conventions — Definition 4.1, p. 11:
“Write $B_0=P_H$, $B_1=I-P_H$, so bit zero means pass, and define
\[
 F_{i,j,r}=B_{i,h_{0,2}}B_{j,h_{1,2}}Q_{r,h_{2,2}},
 \qquad i,j\in\{0,1\},\quad r\in\mathcal R.
\]
The nine records with $(i,j)\ne(0,0)$ are preverification aborts.
For the other three records apply $T(r)$, then measure all fifteen
output checks $C_1,\ldots,C_{15}$ from Definition~\ref{def:two-encodings13}.
For a terminal failure-bit record $\kappa\in\{0,1\}^{15}$ put
\[
 \Pi_\kappa=\prod_{j=1}^{15}C_j^{1-\kappa_j}(I-C_j)^{\kappa_j}.
\]
Accept precisely $\kappa=0$, whose projector is $P=V_MV_M^*$.”

Hypotheses/conventions — Definition 6.1, p. 14:
“A six-level group register, a binary flag and a three-valued coset
register are native systems. One controlled group multiplication between
two group registers counts as one two-system gate. A reversible controlled
binary-predicate write or controlled coset-label addition into its smaller
ancilla also counts as one two-system gate; these are distinct native
permutations, not multiplications in $S_3$ on a binary or ternary set. Arbitrary single-register
basis changes, preparations and readouts are counted separately. This is
a finite-group circuit budget, rather than a compilation into physical
qubit gates. Each check has a dedicated ancilla during its extraction.
The two $H$-vertex ancillas use two-dimensional $H$ registers;
the other vertex and flux ancillas use six-dimensional group registers.
All gates and readouts in the terminal verifier are trusted here.”

Proposition 6.3 proof, p. 15 (accepted operator and rejected-instrument qualification) — exact quotation:
“For each plaquette, accumulate its stated oriented word into a fresh
$|e\rangle$ ancilla by one controlled multiplication per boundary edge
and accept only value $e$. This accepted Kraus operator is exactly its
flatness projector. For each top membership constraint, compute the
binary indicator of $G\setminus H$ reversibly into a zero flag and
accept zero, giving $P_H$. Each construction is unitary before its
ancilla readout. Their all-pass product equals $P$ since the checks
commute. Rejected fine records give a trace-preserving completion;
its aggregate rejected CP map need not be a L\"uders projection.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Proposition 6.3; p. 14; matching TeX english/trusted-verifier.tex, line 23. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5); def:two-encodings13 = Definition 3.3 (pp. 6–7).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=14)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Proposition 6.3, “Local check extraction and resource count,” page 14 of Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=14 . Read the actual pinned PDF pages 14–15 using PyMuPDF and the matching english/trusted-verifier.tex, including Definition 6.1 and the qualification distinguishing the accepted operator from the rejected instrument. The PDF was obtained from the exact local Git object; SHA256 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. The current canonical PDF has SHA256 4d54bd712558e2e97f8333baf36cae5c9d1f00522d5ccd60341d1c445f05b4ee, with identical extracted text on both endpoint pages. The matching trusted-verifier.tex is unchanged from that pinned revision, SHA256 018f0f7e4672867894bdc70143ac81826b80a45c33fa030e3b6a93b302e68679. The physical graph, check operators and encoding conventions are the supplied article Definitions 2.1, 3.1, 3.3, 3.11, 3.15 and 4.1, also retained in the existing dependency translations.

Checked the complete local counterpart of input.defectReport, source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567, at repository HEAD 5f688461c29d660a5455d981c3423744499f1f6c. It reports no statement defect for this exact proposition. Inspected the relevant trusted-verifier findings in research/construction/ENGLISH_REVIEW.md, research/fault-testing/ENGLISH_REVIEW.md and research/diagram-bridge/ENGLISH_REVIEW.md. Their suggested native-predicate gate definition, all-pass headline and two-dimensional H-register clarification are already present in the pinned article. No necessary correction is missing. Sources were accessible through local repository snapshots; live HTTP was not independently fetched. No necessary source was inaccessible. The article is authoritative; item.portal is null, so no Alphabeta portal substitution applies.

G is the actual symmetric group Equiv.Perm (Fin 3), with right-to-left composition; Lean points 0,1,2 represent article points 1,2,3. H is exactly {e,(12)}. E has the nine horizontal and four vertical oriented edges; Sum.inl (x,y) is h_(x,y), and Sum.inr (j,y) is v_(j+1,y). V indexes the six internal vertices with the same one-column shift. The six face words, incoming/outgoing vertex actions, two top H vertex averages, four remaining G vertex averages and three top membership projectors are specified concretely. VM is exactly the amplitude-1/72 output encoding with both top internal potentials in H. Its potential filter and orbit sums remain symbolic. Matrix row indices are output configurations, column indices input configurations, and Matrix.conjTranspose is the Hilbert adjoint in the orthonormal group bases.

O labels precisely the fifteen checks. Each check has its own Ancilla i during extraction. Flux ancillas range over all G, vertex ancillas over their actual J (H on top and G elsewhere), and membership flags over a two-element alphabet encoded by H. For a membership flag, identity represents binary zero and a represents binary one; multiplying this encoded flag by a is exactly a binary flip, counted as the native predicate-write primitive, not as ordinary multiplication of S_3 on a binary register. amplitude prepares identity for flux/flags and the normalized uniform state for vertices. controls lists the actual incident edges and oriented flux factors. Each gate matrix acts on one data edge and that check's ancilla. The vertex controls use left multiplication on outgoing edges and right inverse multiplication on incoming edges. Flux controls accumulate the actual oriented word by right multiplication; membership controls write the G-minus-H indicator.

The existential basis matrices certify physical preparation/readout in orthonormal ancilla bases: they are unitary and have amplitude as their identity column, with identity matrices for flux and membership checks. Thus prepare is the prepared-ancilla embedding and its adjoint is the accepted computational-zero readout after the inverse basis change. The unitary-control requirement is part of the ideal implementation witness. circuit composes its listed native controls in execution order. allPass contracts every ancilla onto its specified accepted state and composes all fifteen accepted maps. Its equality with jointCheck and with VM times VM-adjoint is the requested exact joint all-pass conclusion on the entire physical Hilbert space. No encoded-input restriction or arbitrary projector satisfying the conclusion is assumed. The circuit and state definitions specify the implementation witness; individual intermediate extraction equalities and proof calculations are not separate translated endpoints.

terminalResources explicitly records (controlled two-system gates, ancilla preparations, readouts, inverse vertex basis changes) = (43,15,15,6). Each entry of order consumes one dedicated prepared ancilla and one readout; only its six vertex entries require the inverse preparation basis change. The support-cardinality clauses assert that every check touches at most four distinct data edges and that some check touches four. preReadouts explicitly consists of two binary indicator couplings and one ternary right-coset-label addition. cosetLabel labels H,Hb,Hc by 0,1,2; its fiber identity uses actual right cosets, without a quotient-group structure on the representatives. The couplings are required to be bijections, so they define native permutation unitaries. For every canonical accepted r in {e,b,c}, preCorrections lists the three distinct rightmost-edge permutations x maps to x*r-inverse. parallelResources explicitly records (controls, preparations, readouts, single-data permutations) = (3,3,3,3). These are the article's native finite-group costs, with preparations counted separately from the six inverse basis changes; no qubit-gate compilation or input-encoding preparation cost is inserted.

The endpoint concerns the exact ideal accepted verifier with trusted terminal gates/readouts. It does not assert that its aggregate rejected map is a Lüders projection or that its full fine-record instrument equals the abstract fifteen-bit joint PVM. No separate storage-count result, compute-copy-uncompute theorem, microscopic fault certificate, noise resilience, decoder correctness or circuit-level fault distance is added. Applied input.request's explicit physical-scope conventions. Also read source/quantum-foundations-direction.md, SHA256 9c5a9d405e19c5655845ea43f214cd641fe4ad63ce412819b8583e1ba7425a5a: the material owner clarification makes finite-dimensional quantum mechanics, orthonormal tensor bases and the Born/Kraus interpretation explicit. It leaves this proposition unchanged and is not an article defect or owner amendment to its statement. No separate owner-amendment request ID was supplied or invented. No new physical Lean axiom is used.

The existing plan and prerequisites LocalChecksSpecifyExactlyTheEndpointCodes, TriangularFluxAncillaExtraction and ParallelAndSequentialPreverificationResourceCounts are retained. Their conclusions are not assumed as extra hypotheses. No new prerequisite ID or plan item is introduced. context.feedback is empty.

EndpointCheck.lean defines the exact returned Prop under the internal ID LocalCheckExtractionAndResourceCount. The final version elaborated successfully through the mandated shared compile-with-slot.sh and lock, timeout --kill-after=8s 180s beginning after slot acquisition, Lean v4.36.0-rc2, -j1. Exit code 0 with no warnings; the axiom audit reports only propext, Classical.choice and Quot.sound. This verifies statement elaboration, not a proof of the proposition; value is null. No memory failure, compiler timeout, separate slot-wait expiry, sorry, new axiom, native_decide or upstream rebuild occurred. Imports are Mathlib.GroupTheory.Perm.Fin, Mathlib.LinearAlgebra.Matrix.ConjTranspose, Mathlib.Basic.Complex.Basic, Mathlib.Analysis.Real.Sqrt and Mathlib.Data.ZMod.Basic, using existing compiled outputs. Mathlib's actual pin is 048fffa1dbcd080d3058fab41d8c188168595c22 (Apache-2.0). The statement actually uses its permutation, finite-set, matrix-adjoint, square-root and modular-register APIs. No Physlib or Xiao theorem is needed or claimed used in this statement-only check; no unnecessary upstream connection was rebuilt. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem LocalCheckExtractionAndResourceCount : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
let B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
let avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
let membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
let outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let J : V → Finset G := fun v => if v.2 = 2 then H else Finset.univ
let alphabet : O → Finset G := fun i =>
  match i with
  | Sum.inl (Sum.inl _) => Finset.univ
  | Sum.inl (Sum.inr v) => J v
  | Sum.inr _ => H
let Ancilla : O → Type := fun i => {s : G // s ∈ alphabet i}
let amplitude : (i : O) → Ancilla i → Complex := fun i s =>
  match i with
  | Sum.inl (Sum.inr v) =>
    Complex.ofReal ((Real.sqrt (Finset.card (J v) : Real))⁻¹)
  | _ => if Subtype.val s = 1 then 1 else 0
let fluxEdges : F → List (E × Bool) := fun p =>
  let y := p.2
  if p.1 = 0 then
    [(Sum.inl (0, Fin.castSucc y), false),
     (Sum.inr (0, y), false),
     (Sum.inl (0, Fin.succ y), true)]
  else if p.1 = 1 then
    [(Sum.inl (1, Fin.castSucc y), false),
     (Sum.inr (1, y), false),
     (Sum.inl (1, Fin.succ y), true),
     (Sum.inr (0, y), true)]
  else
    [(Sum.inl (2, Fin.castSucc y), false),
     (Sum.inl (2, Fin.succ y), true),
     (Sum.inr (1, y), true)]
let vertexEdges : V → List (E × Bool) := fun v =>
  [(Sum.inl (Fin.castSucc v.1, v.2), false),
   (Sum.inl (Fin.succ v.1, v.2), true)] ++
  (if v.2 = 0 then [(Sum.inr (v.1, 0), true)]
   else if v.2 = 1 then
     [(Sum.inr (v.1, 0), false), (Sum.inr (v.1, 1), true)]
   else [(Sum.inr (v.1, 1), false)])
let controls : O → List (E × Bool) := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => fluxEdges p
  | Sum.inl (Sum.inr v) => vertexEdges v
  | Sum.inr x => [(Sum.inl (x, 2), false)]
let gate : (i : O) → E × Bool →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i t out inp =>
  match i with
  | Sum.inl (Sum.inl _) =>
    if out.1 = inp.1 ∧ Subtype.val out.2 = Subtype.val inp.2 *
        (if t.2 then (inp.1 t.1)⁻¹ else inp.1 t.1) then 1 else 0
  | Sum.inl (Sum.inr _) =>
    if out.2 = inp.2 ∧ out.1 = Function.update inp.1 t.1
        (if t.2 then Subtype.val inp.2 * inp.1 t.1
         else inp.1 t.1 * (Subtype.val inp.2)⁻¹) then 1 else 0
  | Sum.inr _ =>
    if out.1 = inp.1 ∧ Subtype.val out.2 =
        Subtype.val inp.2 * (if inp.1 t.1 ∈ H then 1 else a) then 1 else 0
let circuit : (i : O) → Matrix (C × Ancilla i) (C × Ancilla i) Complex :=
  fun i => List.foldl (fun U t => gate i t * U) 1 (controls i)
let prepare : (i : O) → Matrix (C × Ancilla i) C Complex :=
  fun i out inp => if out.1 = inp then amplitude i out.2 else 0
let accepted : O → Matrix C C Complex := fun i =>
  Matrix.conjTranspose (prepare i) * (circuit i * prepare i)
let order : List O := Finset.toList Finset.univ
let allPass : Matrix C C Complex :=
  List.foldl (fun U i => accepted i * U) 1 order
let jointCheck : Matrix C C Complex :=
  List.foldl (fun U i => outputChecks i * U) 1 order
let isUnitary : {n : Type} → [Fintype n] → [DecidableEq n] →
    Matrix n n Complex → Prop := fun U =>
  Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
let R : Finset G := {1, Equiv.swap 1 2, Equiv.swap 0 2}
let cosetLabel : G → ZMod 3 := fun x =>
  if x ∈ H then 0 else if x * (Equiv.swap 1 2)⁻¹ ∈ H then 1 else 2
let binaryCoupling : G × ZMod 2 → G × ZMod 2 :=
  fun p => (p.1, p.2 + if p.1 ∈ H then 0 else 1)
let cosetCoupling : G × ZMod 3 → G × ZMod 3 :=
  fun p => (p.1, p.2 + cosetLabel p.1)
let Readout := E × Sum (G × ZMod 2 → G × ZMod 2)
  (G × ZMod 3 → G × ZMod 3)
let preReadouts : List Readout :=
  [(Sum.inl (0, 2), Sum.inl binaryCoupling),
   (Sum.inl (1, 2), Sum.inl binaryCoupling),
   (Sum.inl (2, 2), Sum.inr cosetCoupling)]
let preCorrections : G → List (E × (G → G)) := fun r =>
  [(Sum.inl (2, 0), fun x => x * r⁻¹),
   (Sum.inl (2, 1), fun x => x * r⁻¹),
   (Sum.inl (2, 2), fun x => x * r⁻¹)]
let terminalResources : Nat × Nat × Nat × Nat :=
  (List.sum (List.map (fun i => List.length (controls i)) order),
   List.length order, List.length order,
   List.countP (fun i => match i with
     | Sum.inl (Sum.inr _) => true
     | _ => false) order)
let parallelResources : G → Nat × Nat × Nat × Nat := fun r =>
  (List.length preReadouts, List.length preReadouts,
   List.length preReadouts, List.length (preCorrections r))
(∃ basis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex,
  (∀ i : O, isUnitary (basis i)) ∧
  (∀ (i : O) (zero : Ancilla i), Subtype.val zero = 1 →
    ∀ s : Ancilla i, basis i s zero = amplitude i s) ∧
  (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
  (∀ x : Fin 3, basis (Sum.inr x) = 1) ∧
  (∀ (i : O) (t : E × Bool), t ∈ controls i → isUnitary (gate i t)) ∧
  allPass = jointCheck ∧ allPass = VM * Matrix.conjTranspose VM) ∧
terminalResources = (43, 15, 15, 6) ∧
(∀ i : O, Finset.card (List.toFinset (List.map Prod.fst (controls i))) ≤ 4) ∧
(∃ i : O, Finset.card (List.toFinset (List.map Prod.fst (controls i))) = 4) ∧
Function.Bijective binaryCoupling ∧ Function.Bijective cosetCoupling ∧
(∀ x y : G, cosetLabel x = cosetLabel y ↔ x * y⁻¹ ∈ H) ∧
(∀ r : G, r ∈ R → parallelResources r = (3, 3, 3, 3) ∧
  ∀ t ∈ preCorrections r, Function.Bijective t.2)
```

Immediate internal dependencies: LocalChecksSpecifyExactlyTheEndpointCodes, TriangularFluxAncillaExtraction, ParallelAndSequentialPreverificationResourceCounts, QutritCosetReadoutIsUnitary.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixAdjointProduct, MathlibOrthonormalPrescribedIndexExtension, MathlibOrthonormalCoordinatesConjTransposeMul, MathlibOrthonormalCoordinatesMulConjTranspose (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/LocalCheckExtractionAndResourceCount.json), [proof](Proofs/LocalCheckExtractionAndResourceCount.lean), [compilation evidence](evidence/LocalCheckExtractionAndResourceCount-compile.json).

## ExplicitVertexAndFluxAcceptedExtraction: Example 6.4: Explicit H-vertex accepted operator and nontrivial-flux rejection

Main result; compiled and axiom-checked.

### Article

Example 6.4 — exact quotation from the matching article TeX:
“At $(1,2)$ prepare $(|e\rangle+|a\rangle)/\sqrt2$ in its group
ancilla, control the three actions on $h_{0,2},h_{1,2},v_{1,1}$,
and project the ancilla back onto that same uniform vector. Its accepted
data operator is $(I+A_{(1,2)}^{(a)})/2=A_{(1,2)}^H$.
For a triangle with word $a\ne e$, the group-basis flux readout rejects
with certainty. Thus neither the gauge check nor the flux check is
being replaced by a full data-basis readout.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 6.1, p. 14:
“A six-level group register, a binary flag and a three-valued coset
register are native systems. One controlled group multiplication between
two group registers counts as one two-system gate. A reversible controlled
binary-predicate write or controlled coset-label addition into its smaller
ancilla also counts as one two-system gate; these are distinct native
permutations, not multiplications in $S_3$ on a binary or ternary set. Arbitrary single-register
basis changes, preparations and readouts are counted separately. This is
a finite-group circuit budget, rather than a compilation into physical
qubit gates. Each check has a dedicated ancilla during its extraction.
The two $H$-vertex ancillas use two-dimensional $H$ registers;
the other vertex and flux ancillas use six-dimensional group registers.
All gates and readouts in the terminal verifier are trusted here.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 6.4; p. 14; matching TeX english/trusted-verifier.tex, line 31. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=14)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Example 6.4, page 14 of Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=14 ; matching english/trusted-verifier.tex, lines 31–39. Read the actual pinned PDF page and matching TeX, together with Definition 2.1 on page 2, the oriented face words and gauge-action conventions on page 6, and Definition 6.1 on page 14. The pinned PDF was read from its exact local Git object, SHA256 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. The current canonical PDF has identical extracted text on page 14. The matching trusted-verifier.tex is unchanged from the cited revision, SHA256 018f0f7e4672867894bdc70143ac81826b80a45c33fa030e3b6a93b302e68679.

Checked the complete local counterpart of input.defectReport, source/status-and-corrections.md, at repository HEAD 5f688461c29d660a5455d981c3423744499f1f6c, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. No statement defect is reported for this exact example. Relevant passages in research/construction/ENGLISH_REVIEW.md, research/fault-testing/ENGLISH_REVIEW.md and research/diagram-bridge/ENGLISH_REVIEW.md confirm the incident vertical edge, the uniform-ancilla contraction and flux extraction. The earlier register-alphabet and accepted-verifier clarifications are present in the cited article. No necessary correction is missing. Required sources were accessible through local repository copies and the pinned Git object; live HTTP was not independently fetched. The article is authoritative; item.portal is null, so no Alphabeta portal substitution applies.

G is the actual symmetric group Equiv.Perm (Fin 3), composing permutations right to left. Lean points 0,1,2 represent article points 1,2,3, so a is exactly (12). H is exactly {e,a}; M is its two-dimensional orthonormal group register as required by Definition 6.1. C indexes every configuration of the actual thirteen-edge patch, without a flatness or encoded-input assumption. Sum.inl (x,y) denotes h_(x,y); Sum.inr (j,y) denotes v_(j+1,y). The full physical Hilbert space is represented in its orthonormal configuration coordinates, and matrices have output rows and input columns. Tensor products with the dedicated ancilla use product indices. Matrix.conjTranspose is the Hilbert adjoint.

incident lists precisely h_(0,2), h_(1,2), v_(1,1). vertexGate controls the incoming right-inverse multiplications on the first and third edges and the outgoing left multiplication on the second edge, from the same H ancilla. vertexPrepare embeds the data with amplitude 1/sqrt(2) at each of e,a, exactly (|e>+|a>)/sqrt(2). vertexAccepted contracts the composed three-action circuit back onto that same vector. A is independently defined as the full vertex permutation, and avg as the exact H-average. The two equalities state precisely vertexAccepted=(I+A^(a))/2=A^H; they are conclusions, not assumptions.

T indexes the four actual truncated triangles: t.1=0 selects the left triangle and t.1=1 the right triangle, with t.2 selecting y=0,1. word retains their respective ordered words h_(0,y)*v_(1,y)*h_(0,y+1)^(-1) and h_(2,y)*h_(2,y+1)^(-1)*v_(2,y)^(-1). triangleEdges specifies the same three oriented factors. fluxCircuit accumulates them by right multiplication into a fresh G ancilla initially e. fluxRead r projects only that ancilla onto its group-basis outcome r. The final conclusion is the exact deterministic-readout identity on any data amplitude function supported on word=a: outcome a returns the entire amplitude function and every other outcome, including the accepted identity outcome, is zero. Together with a≠e this gives certain rejection by the Born/Kraus rule, while retaining coherence among data configurations. No normalization hypothesis is needed for this linear identity; it applies in particular to all normalized states with the stated support. Neither readout measures the full data basis. These local circuit definitions specify the selected example's operations; no individual proof steps or other endpoints are translated.

Applied input.request's physical-scope conventions: this is an exact ideal local ancilla extraction with trusted terminal operations, not a noise-resilience, decoder-correctness or circuit-level fault-distance assertion. Read the material owner clarification source/quantum-foundations-direction.md, SHA256 9c5a9d405e19c5655845ea43f214cd641fe4ad63ce412819b8583e1ba7425a5a. It makes the finite-dimensional quantum model, orthonormal tensor coordinates and Born/Kraus interpretation explicit and leaves this endpoint unchanged. It is not an article defect or a statement amendment. No separate owner-amendment request ID was supplied or invented.

The existing prerequisite LocalCheckExtractionAndResourceCount is retained; its result is not assumed as an added hypothesis. No new prerequisite ID or plan item is introduced. context.feedback is empty. EndpointCheck.lean checks the exact returned type as a Prop under the internal declaration name ExplicitVertexAndFluxAcceptedExtraction. The final check succeeded without warnings through the mandated shared compile-with-slot.sh and lock, with timeout --kill-after=8s 180s starting after slot acquisition, Lean v4.36.0-rc2, -j1. The axiom audit reports only propext, Classical.choice and Quot.sound. This is statement elaboration, not a proof of the theorem; value is null. No memory failure, compiler timeout, separate slot-wait expiry, sorry, new axiom, native_decide or upstream rebuild occurred. Specific imports are Mathlib.GroupTheory.Perm.Fin, Mathlib.LinearAlgebra.Matrix.ConjTranspose, Mathlib.Analysis.Real.Sqrt and Mathlib.Basic.Complex.Basic, using existing compiled outputs. Mathlib pin 048fffa1dbcd080d3058fab41d8c188168595c22 is the supplied pinned environment (Apache-2.0); the translation actually uses its permutation, finite-set, complex-matrix, adjoint and square-root APIs. No Physlib or Xiao declaration is needed or claimed used by this statement-only check. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem ExplicitVertexAndFluxAcceptedExtraction : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {s : G // s ∈ H}
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let incident : Fin 3 → E := fun k =>
  if k = 0 then Sum.inl (0, 2)
  else if k = 1 then Sum.inl (1, 2) else Sum.inr (0, 1)
let action : G → C → C := fun s d e =>
  if e = Sum.inl (1, 2) then s * d e
  else if e = Sum.inl (0, 2) ∨ e = Sum.inr (0, 1) then d e * s⁻¹
  else d e
let A : G → Matrix C C Complex := fun s out inp =>
  if out = action s inp then 1 else 0
let avg : Matrix C C Complex := fun out inp =>
  (Finset.card H : Complex)⁻¹ * Finset.sum H (fun s => A s out inp)
let vertexGate : Fin 3 → Matrix (C × M) (C × M) Complex := fun k out inp =>
  if out.2 = inp.2 ∧ out.1 = Function.update inp.1 (incident k)
      (if k = 1 then Subtype.val inp.2 * inp.1 (incident k)
       else inp.1 (incident k) * (Subtype.val inp.2)⁻¹) then 1 else 0
let vertexCircuit : Matrix (C × M) (C × M) Complex :=
  vertexGate 2 * (vertexGate 1 * vertexGate 0)
let vertexPrepare : Matrix (C × M) C Complex := fun out inp =>
  if out.1 = inp then Complex.ofReal ((Real.sqrt 2)⁻¹) else 0
let vertexAccepted : Matrix C C Complex :=
  Matrix.conjTranspose vertexPrepare * (vertexCircuit * vertexPrepare)
let T := Fin 2 × Fin 2
let triangleEdges : T → List (E × Bool) := fun t =>
  let y := t.2
  if t.1 = 0 then
    [(Sum.inl (0, Fin.castSucc y), false),
     (Sum.inr (0, y), false),
     (Sum.inl (0, Fin.succ y), true)]
  else
    [(Sum.inl (2, Fin.castSucc y), false),
     (Sum.inl (2, Fin.succ y), true),
     (Sum.inr (1, y), true)]
let word : T → C → G := fun t d =>
  let y := t.2
  if t.1 = 0 then
    d (Sum.inl (0, Fin.castSucc y)) * d (Sum.inr (0, y)) *
      (d (Sum.inl (0, Fin.succ y)))⁻¹
  else
    d (Sum.inl (2, Fin.castSucc y)) *
      (d (Sum.inl (2, Fin.succ y)))⁻¹ * (d (Sum.inr (1, y)))⁻¹
let fluxGate : E × Bool → Matrix (C × G) (C × G) Complex := fun t out inp =>
  if out.1 = inp.1 ∧ out.2 = inp.2 *
      (if t.2 then (inp.1 t.1)⁻¹ else inp.1 t.1) then 1 else 0
let fluxCircuit : T → Matrix (C × G) (C × G) Complex := fun t =>
  List.foldl (fun U e => fluxGate e * U) 1 (triangleEdges t)
let fluxPrepare : Matrix (C × G) C Complex := fun out inp =>
  if out = (inp, 1) then 1 else 0
let fluxRead : G → Matrix C (C × G) Complex := fun r out inp =>
  if inp = (out, r) then 1 else 0
let fluxOutcome : T → G → Matrix C C Complex := fun t r =>
  fluxRead r * (fluxCircuit t * fluxPrepare)
a ≠ 1 ∧
vertexAccepted = (1 / 2 : Complex) • ((1 : Matrix C C Complex) + A a) ∧
vertexAccepted = avg ∧
(∀ (t : T) (ψ : C → Complex),
  (∀ d : C, word t d ≠ a → ψ d = 0) →
  ∀ r : G, Matrix.mulVec (fluxOutcome t r) ψ = if r = a then ψ else 0)
```

Immediate internal dependencies: LocalCheckExtractionAndResourceCount, TriangularFluxAncillaExtraction.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ExplicitVertexAndFluxAcceptedExtraction.json), [proof](Proofs/ExplicitVertexAndFluxAcceptedExtraction.lean), [compilation evidence](evidence/ExplicitVertexAndFluxAcceptedExtraction-compile.json).

## TerminalFineRecordStorageCount: Fine-record storage uses 35 terminal bits and 39 bits including the fast path

Main result; compiled and axiom-checked.

### Article

Section 6, unnumbered classical storage count — exact quotation from the matching article TeX:
“The six vertex readout alphabets have sizes $2,2,6,6,6,6$;
the six flux readouts each have six outcomes, and the three membership
readouts are binary. Storing every terminal fine record in fixed-width
binary form therefore uses $10\cdot3+5=35$ classical bits.
The fast-path record adds two binary bits and one trit, stored in four
bits, for 39 bits in total when all records are retained. These storage
counts do not imply uniform outcome probabilities or protection against
classical faults. Input encoding preparation is supplied and is not
included in the gadget budget.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 3.15, p. 10:
“\label{def:parallel13}
In one simultaneous measurement layer, test $P_H$ on each of
$h_{0,2}$ and $h_{1,2}$ and measure the three-valued coarse coset
$Q_r$ on $h_{2,2}$. Accept only if the first two binary tests have
outcome ``pass''. For an accepted outcome $r$, apply the three
single-edge gates $T(r)$ in parallel. Its accepted physical branch is
\begin{equation}
 D_r=T(r)Q_{r,h_{2,2}}P_{H,h_{1,2}}P_{H,h_{0,2}}.
 \label{eq:D13}
\end{equation}
All other measurement outcomes mean abort; they do not authorize a
retry of an unknown input state.”

Hypotheses/conventions — Definition 4.1, p. 11:
“Write $B_0=P_H$, $B_1=I-P_H$, so bit zero means pass, and define
\[
 F_{i,j,r}=B_{i,h_{0,2}}B_{j,h_{1,2}}Q_{r,h_{2,2}},
 \qquad i,j\in\{0,1\},\quad r\in\mathcal R.
\]
The nine records with $(i,j)\ne(0,0)$ are preverification aborts.
For the other three records apply $T(r)$, then measure all fifteen
output checks $C_1,\ldots,C_{15}$ from Definition~\ref{def:two-encodings13}.
For a terminal failure-bit record $\kappa\in\{0,1\}^{15}$ put
\[
 \Pi_\kappa=\prod_{j=1}^{15}C_j^{1-\kappa_j}(I-C_j)^{\kappa_j}.
\]
Accept precisely $\kappa=0$, whose projector is $P=V_MV_M^*$.”

Hypotheses/conventions — Definition 6.1, p. 14:
“A six-level group register, a binary flag and a three-valued coset
register are native systems. One controlled group multiplication between
two group registers counts as one two-system gate. A reversible controlled
binary-predicate write or controlled coset-label addition into its smaller
ancilla also counts as one two-system gate; these are distinct native
permutations, not multiplications in $S_3$ on a binary or ternary set. Arbitrary single-register
basis changes, preparations and readouts are counted separately. This is
a finite-group circuit budget, rather than a compilation into physical
qubit gates. Each check has a dedicated ancilla during its extraction.
The two $H$-vertex ancillas use two-dimensional $H$ registers;
the other vertex and flux ancillas use six-dimensional group registers.
All gates and readouts in the terminal verifier are trusted here.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Section 6, unnumbered classical storage count; p. 15; matching TeX english/trusted-verifier.tex, line 76. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5); def:two-encodings13 = Definition 3.3 (pp. 6–7).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=15)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Section 6, unnumbered classical storage count, p. 15 of Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=15 ; matching english/trusted-verifier.tex:76–84. Read the original pinned PDF page 15 with PyMuPDF and the matching TeX, obtained from the exact local Git objects. PDF SHA256: 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. Matching TeX SHA256: 018f0f7e4672867894bdc70143ac81826b80a45c33fa030e3b6a93b302e68679. Also read Definition 6.1 and the surrounding implementation qualifications.

Checked the entire local counterpart of input.defectReport, source/status-and-corrections.md, at observed repository HEAD 5f688461c29d660a5455d981c3423744499f1f6c, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It reports no statement defect for this exact endpoint. The fine-record concern in research/diagram-bridge/ENGLISH_REVIEW.md, section 3, is resolved in the frozen article by specifying native two-dimensional H-vertex ancillas and the readout alphabets. No necessary correction is missing. Required sources were accessible through local repository snapshots; live HTTP was not independently fetched. item.portal is null; no Alphabeta portal substitution applies.

G is the actual S_3, Equiv.Perm (Fin 3), whose multiplication composes right to left. Lean points 0,1,2 represent printed points 1,2,3, so a is (12), and H is exactly the two-element subgroup {e,a}. vertexAlphabets lists the two top H-vertex readouts first, followed by the four other G-vertex readouts. Readout symbols label an orthonormal ancilla readout basis; using H or G as its index set does not assume measurement of individual data group labels. The six flux alphabets are G, and the three membership alphabets are binary. The fast-path record has two binary indicators and one trit, labeling the three right cosets H,Hb,Hc as in the article. Fin 3 is only the classical three-element readout alphabet; no quotient-group operation is introduced.

fixedWidthBits sums Nat.clog 2 (Nat.card A) separately for every retained readout field. Nat.clog is the ceiling logarithm, hence specifies the ordinary minimum fixed binary width for one alphabet. This preserves the article's per-readout fixed-width convention. All fifteen terminal fine outcomes are retained, including rejected fine records: ten six-outcome fields take three bits each, and five binary fields take one each. The conclusions give 35 terminal bits, four additional fast-path bits, and 39 combined bits. The alphabet cardinalities are also retained as stated in the selected paragraph. No branch-dependent early abort or joint compression policy is introduced. The terminal fine record is the counted ancilla circuit's record; it is distinct from the abstract fifteen failure bits of the joint PVM completion. The source's supplied input-encoding preparation is outside this storage budget.

Applied input.request's physical-scope conventions. This endpoint is a classical storage count and asserts neither uniform outcome probabilities, protection against classical faults, decoder correctness, noise resilience nor circuit-level fault distance. Read source/quantum-foundations-direction.md, SHA256 9c5a9d405e19c5655845ea43f214cd641fe4ad63ce412819b8583e1ba7425a5a. Its material owner clarification explicitly adopts the finite-dimensional quantum-mechanical model and Born/Kraus interpretation; it leaves this storage endpoint unchanged and is not an article defect. No separate owner-amendment request ID was supplied or invented. The quantum operator conventions in the supplied definitions remain those of the article; they do not add hypotheses to this purely alphabet-based count. No individual extraction proof step or separate circuit theorem is translated.

EndpointCheck.lean defines the returned Prop under the internal ID TerminalFineRecordStorageCount. The exact expression elaborated successfully with exit code 0 and no warnings using the required shared compile-with-slot.sh and lock, timeout --kill-after=8s 180s beginning after slot acquisition, Lean v4.36.0-rc2, -j1. Its axiom audit lists only propext, Classical.choice and Quot.sound. This is a statement elaboration check, not a proof of the theorem; value is null. No memory failure, compiler timeout, slot-wait expiry, sorry, new axiom, native_decide or upstream rebuild occurred. Specific imports: Mathlib.GroupTheory.Perm.Fin, Mathlib.SetTheory.Cardinal.Finite, Mathlib.Data.Nat.Log and Mathlib.Algebra.BigOperators.Group.List.Basic. Existing compiled Mathlib outputs at pin 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0, supplied the permutation, finite-cardinality, list-sum and ceiling-logarithm APIs. No Physlib or Xiao result is needed or claimed used for this statement-only storage calculation. The existing dependency LocalCheckExtractionAndResourceCount and proof plan are retained; its conclusion is not assumed as a new hypothesis, and no prerequisite ID or plan item is introduced. context.feedback is empty. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem TerminalFineRecordStorageCount : let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap (0 : Fin 3) (1 : Fin 3)
let H := {g : G // g = 1 ∨ g = a}
let vertexAlphabets : List Type := [H, H, G, G, G, G]
let fluxAlphabets : List Type := List.replicate 6 G
let membershipAlphabets : List Type := List.replicate 3 Bool
let fastPathAlphabets : List Type := [Bool, Bool, Fin 3]
let terminalAlphabets : List Type :=
  vertexAlphabets ++ fluxAlphabets ++ membershipAlphabets
let fixedWidthBits : List Type → Nat := fun alphabets =>
  List.sum (List.map (fun A => Nat.clog 2 (Nat.card A)) alphabets)
List.map Nat.card vertexAlphabets = [2, 2, 6, 6, 6, 6] ∧
List.map Nat.card fluxAlphabets = List.replicate 6 6 ∧
List.map Nat.card membershipAlphabets = List.replicate 3 2 ∧
List.map Nat.card fastPathAlphabets = [2, 2, 3] ∧
fixedWidthBits terminalAlphabets = 35 ∧
fixedWidthBits fastPathAlphabets = 4 ∧
fixedWidthBits (terminalAlphabets ++ fastPathAlphabets) = 39
```

Immediate internal dependencies: LocalCheckExtractionAndResourceCount.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/TerminalFineRecordStorageCount.json), [proof](Proofs/TerminalFineRecordStorageCount.lean), [compilation evidence](evidence/TerminalFineRecordStorageCount-compile.json).

## BinaryLudersVerifierAndCompletionDistinction: Exact binary Lüders extraction and the distinction between rejected completions

Main result; pending.

### Article

Section 6, unnumbered exact binary Lüders implementation — exact quotation from the matching article TeX:
“For clarity, the joint PVM completion in Section 4 is an
abstract physical implementation with those projectors. The counted
circuit implements precisely its all-pass operator, and a potentially
different rejected instrument. Either completion has the same accepted
branch and the same certificate. An exact binary L\"uders measurement of
a vertex projector can instead be obtained by coherently preparing the
group ancilla, controlling the gauge action, undoing preparation,
copying its zero/nonzero indicator to a flag, and uncomputing the entire
coherent block before measuring that flag. If $U$ is the coherent block,
then $U^*P_{\mathrm{anc}=0}U$ restricted to an initially zero ancilla is
$A_v^J$, because $\langle0|U|0\rangle=A_v^J$ is itself a projector;
the zero block and its orthogonal block have no leakage from that initial
subspace. This version has extra gates and is not assigned the 43-gate
budget. No version here establishes robustness to faulty verifier
ancillas, faulty readout or correlated common-control faults.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 4.1, p. 11:
“Write $B_0=P_H$, $B_1=I-P_H$, so bit zero means pass, and define
\[
 F_{i,j,r}=B_{i,h_{0,2}}B_{j,h_{1,2}}Q_{r,h_{2,2}},
 \qquad i,j\in\{0,1\},\quad r\in\mathcal R.
\]
The nine records with $(i,j)\ne(0,0)$ are preverification aborts.
For the other three records apply $T(r)$, then measure all fifteen
output checks $C_1,\ldots,C_{15}$ from Definition~\ref{def:two-encodings13}.
For a terminal failure-bit record $\kappa\in\{0,1\}^{15}$ put
\[
 \Pi_\kappa=\prod_{j=1}^{15}C_j^{1-\kappa_j}(I-C_j)^{\kappa_j}.
\]
Accept precisely $\kappa=0$, whose projector is $P=V_MV_M^*$.”

Hypotheses/conventions — Definition 6.1, p. 14:
“A six-level group register, a binary flag and a three-valued coset
register are native systems. One controlled group multiplication between
two group registers counts as one two-system gate. A reversible controlled
binary-predicate write or controlled coset-label addition into its smaller
ancilla also counts as one two-system gate; these are distinct native
permutations, not multiplications in $S_3$ on a binary or ternary set. Arbitrary single-register
basis changes, preparations and readouts are counted separately. This is
a finite-group circuit budget, rather than a compilation into physical
qubit gates. Each check has a dedicated ancilla during its extraction.
The two $H$-vertex ancillas use two-dimensional $H$ registers;
the other vertex and flux ancillas use six-dimensional group registers.
All gates and readouts in the terminal verifier are trusted here.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Section 6, unnumbered exact binary Lüders implementation; p. 15; matching TeX english/trusted-verifier.tex, line 86. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: def:two-encodings13 = Definition 3.3 (pp. 6–7).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=15)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article source: BinaryLudersVerifierAndCompletionDistinction, the unnumbered exact binary Lüders implementation paragraph in Section 6, p. 15 of Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=15 . Read page 15 from the exact frozen PDF obtained through its local Git object (SHA256 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1) and the complete matching english/trusted-verifier.tex, especially its paragraph beginning at line 86. The current TeX is byte-for-byte identical to that frozen revision, SHA256 018f0f7e4672867894bdc70143ac81826b80a45c33fa030e3b6a93b302e68679. Also read the necessary graph, gauge-action, output-check and encoding definitions in english/physical-construction.tex and the joint completion in english/complete-instrument.tex. These are the article endpoint and its setup; item.portal is null and no Alphabeta portal endpoint is substituted.

Defect check: read the complete local counterpart of input.defectReport, source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567, at observed project HEAD 5f688461c29d660a5455d981c3423744499f1f6c. It reports no defective statement for this exact original result and explicitly retains the distinction between the two completions. Checked the relevant findings in research/construction/ENGLISH_REVIEW.md, research/fault-testing/ENGLISH_REVIEW.md and research/diagram-bridge/ENGLISH_REVIEW.md. Their native-predicate, accepted-verifier and H-ancilla clarifications are already incorporated into the frozen matching TeX. No necessary correction is missing. Necessary sources were accessible locally; live remote URLs were not independently fetched. No proof concern is used to change the theorem statement.

Conventions: G is the actual Equiv.Perm (Fin 3), with right-to-left composition; article labels 1,2,3 become 0,1,2. H is exactly {1,(0 1)}. E has all nine horizontal and four vertical oriented edges, V has the six internal vertices, and C is the entire configuration basis E → G. Sum.inr (x,y) is the article's vertical edge v_(x+1,y). action applies left multiplication on outgoing edges and right inverse multiplication on incoming edges, with the exact incidences. The six flux words, two top H-vertex averages, four other G-vertex averages and three top H-membership projectors are concrete. VM is exactly the amplitude-1/72 encoding with the two top internal potentials restricted to H. All configuration domains, sums, filters and record spaces remain symbolic. Matrices use output rows and input columns in orthonormal bases; Matrix.conjTranspose is the complex Hilbert adjoint.

The first part represents precisely the completion distinction. Ancilla i is a separate register for each of the fifteen checks: H for the two top vertices and the three binary membership flags, and G for the other vertex and flux checks. The binary membership flag is encoded by identity/ a in H, so multiplying the flag by a means the reversible binary flip. It does not use a quotient-group interpretation of H. controls and gate specify the actual incident-edge controlled gauge actions, oriented flux accumulation and native membership-indicator write. circuit composes those specified gates in execution order. validBasis requires unitary preparation/readout bases, the normalized uniform identity column for a vertex, and identity bases for flux and membership readouts. An existence clause supplies these bases; the conclusions hold for every such choice, so the universal claims are not vacuous or restricted to an assumed correct implementation.

coherent is inverse preparation after the specified controlled circuit after preparation. fine contracts it with an initially identity ancilla and its actual computational fine readout. counted retains every fine record, including zero-probability records, and composes the fifteen local maps. joint retains the abstract fifteen-bit PVM record, using C_i for bit zero and I-C_i for bit one. order lists every check once; their commutation makes the choice of enumeration immaterial. Both actual record families satisfy full-register Kraus completeness, and their all-pass operators equal P=VM*VM-adjoint. Thus arbitrary states entering the terminal verifier have the same accepted operator in both completions. In particular, inserting either completion after the unchanged preverification maps preserves the accepted branches and the existing conditional certificate, including for off-code intermediate states. This is not a second translation of the certificate or its proof. The two rejected families are defined separately: no equality or strict inequality of their rejected CP maps is claimed. 'Potentially different' does not mean they must differ for every input or basis choice.

The second part retains the subgroup parameter: for every subgroup L ≤ S_3 and every internal vertex, subgroupAverage is exactly |L| inverse times the sum of the actual gauge permutations. The printed J is named L locally to avoid confusing it with the earlier function choosing H or G for the counted checks. Its ancilla has orthonormal basis L and distinguished identity, with an actually supplied unitary basis change preparing the normalized uniform state. subgroupCoherent is preparation, controlled gauge action and inverse preparation. The no-leakage equality is an equality into the full data-plus-ancilla space for both zero and nonzero ancilla sectors; it is stronger than merely taking a compressed matrix element. It says those two sectors act as A and I-A with the ancilla still initialized.

binaryOutcome is the actual flag-readout contraction of the larger circuit: initialize data/ancilla/flag, apply the coherent block, reversibly copy the zero/nonzero ancilla indicator into a binary flag, apply the adjoint of the entire coherent block, then read the flag. Its two Kraus maps are exactly subgroupInitialize*A and subgroupInitialize*(I-A). This is the binary Lüders instrument with no ancilla leakage on arbitrary physical data, and therefore also preserves arbitrary reference entanglement. No separate compression calculation or individual proof step is appended as another endpoint. The unitary coherent-block conclusion records the ideal implementation witness. The larger circuit is explicitly distinct from circuit used by counted; the article assigns it no 43-gate budget, and this translation invents no numerical cost for it. The 43-gate resource proposition, storage counts and fault theorems remain separate endpoints.

Applied input.request's distinction between ideal coherence, microscopic operations, encoded distance and circuit-level fault distance. Read the material owner clarification source/quantum-foundations-direction.md (SHA256 9c5a9d405e19c5655845ea43f214cd641fe4ad63ce412819b8583e1ba7425a5a) and evidence/owner-quantum-foundations-extension.json: finite-dimensional quantum mechanics, tensor composition, unitary evolution with initialized ancillas and Born/Kraus interpretation are adopted physical conventions, not consequences of subgroup algebra. The clarification leaves this original endpoint unchanged; it is not an article defect or an owner amendment to this statement. No endpoint amendment request ID was supplied or invented. All terminal operations and readouts here are ideal/trusted. No noise resilience, decoder correctness, robustness to faulty verifier ancillas/readout/common control, encoded-distance conclusion or circuit-level fault-tolerance conclusion is assumed or asserted.

Validation: EndpointCheck.lean defines precisely the returned Prop expression under the internal declaration name BinaryLudersVerifierAndCompletionDistinction. The final shared-slot compilation exited 0 without warnings or errors; its axiom audit reports only propext, Classical.choice and Quot.sound. This is statement elaboration, not a proof of the theorem, hence value=null. All Lean invocations used the mandated compile-with-slot.sh and /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, with timeout --kill-after=8s 180s after acquiring the slot, Lean v4.36.0-rc2 and -j1. An initial reserved local identifier was repaired before the successful checks; the final version also retains arbitrary subgroups. There was no memory failure, compiler timeout or separate slot-wait expiry. No sorry, new axiom, native_decide, new prerequisite ID, plan change or upstream rebuild was introduced. context.feedback is empty.

Specific imports are Mathlib.GroupTheory.Perm.Fin, Mathlib.LinearAlgebra.Matrix.ConjTranspose, Mathlib.Basic.Complex.Basic and Mathlib.Analysis.Real.Sqrt, using existing compiled outputs at verified Mathlib pin 048fffa1dbcd080d3058fab41d8c188168595c22 (Apache-2.0). Actual APIs used include Equiv.Perm/swap, Subgroup, finite subtype bases, Finset.sum/filter/card/toList, Real.sqrt, Function.update, List.foldl and Matrix.conjTranspose with matrix arithmetic. The defining setups agree with the supplied LocalCheckExtractionAndResourceCount and CompletePhysicalQuantumInstrument translations. No prerequisite theorem is assumed as an extra correctness hypothesis, and no external Xiao or Physlib result is claimed as a theorem supplier for this statement-only check. All written files are in the temporary workspace; no agents were spawned and no remote repository was modified. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem BinaryLudersVerifierAndCompletionDistinction : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
let B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
let avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
let membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
let outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let J : V → Finset G := fun v => if v.2 = 2 then H else Finset.univ
let alphabet : O → Finset G := fun i =>
  match i with
  | Sum.inl (Sum.inl _) => Finset.univ
  | Sum.inl (Sum.inr v) => J v
  | Sum.inr _ => H
let Ancilla : O → Type := fun i => {s : G // s ∈ alphabet i}
let amplitude : (i : O) → Ancilla i → Complex := fun i s =>
  match i with
  | Sum.inl (Sum.inr v) =>
    Complex.ofReal ((Real.sqrt (Finset.card (J v) : Real))⁻¹)
  | _ => if Subtype.val s = 1 then 1 else 0
let fluxEdges : F → List (E × Bool) := fun p =>
  let y := p.2
  if p.1 = 0 then
    [(Sum.inl (0, Fin.castSucc y), false),
     (Sum.inr (0, y), false),
     (Sum.inl (0, Fin.succ y), true)]
  else if p.1 = 1 then
    [(Sum.inl (1, Fin.castSucc y), false),
     (Sum.inr (1, y), false),
     (Sum.inl (1, Fin.succ y), true),
     (Sum.inr (0, y), true)]
  else
    [(Sum.inl (2, Fin.castSucc y), false),
     (Sum.inl (2, Fin.succ y), true),
     (Sum.inr (1, y), true)]
let vertexEdges : V → List (E × Bool) := fun v =>
  [(Sum.inl (Fin.castSucc v.1, v.2), false),
   (Sum.inl (Fin.succ v.1, v.2), true)] ++
  (if v.2 = 0 then [(Sum.inr (v.1, 0), true)]
   else if v.2 = 1 then
     [(Sum.inr (v.1, 0), false), (Sum.inr (v.1, 1), true)]
   else [(Sum.inr (v.1, 1), false)])
let controls : O → List (E × Bool) := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => fluxEdges p
  | Sum.inl (Sum.inr v) => vertexEdges v
  | Sum.inr x => [(Sum.inl (x, 2), false)]
let gate : (i : O) → E × Bool →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i t out inp =>
  match i with
  | Sum.inl (Sum.inl _) =>
    if out.1 = inp.1 ∧ Subtype.val out.2 = Subtype.val inp.2 *
        (if t.2 then (inp.1 t.1)⁻¹ else inp.1 t.1) then 1 else 0
  | Sum.inl (Sum.inr _) =>
    if out.2 = inp.2 ∧ out.1 = Function.update inp.1 t.1
        (if t.2 then Subtype.val inp.2 * inp.1 t.1
         else inp.1 t.1 * (Subtype.val inp.2)⁻¹) then 1 else 0
  | Sum.inr _ =>
    if out.1 = inp.1 ∧ Subtype.val out.2 =
        Subtype.val inp.2 * (if inp.1 t.1 ∈ H then 1 else a) then 1 else 0
let circuit : (i : O) → Matrix (C × Ancilla i) (C × Ancilla i) Complex :=
  fun i => List.foldl (fun U t => gate i t * U) 1 (controls i)
let zero : (i : O) → Ancilla i := fun i =>
  ⟨1, by cases i with
    | inl j => cases j with
      | inl p => exact Finset.mem_univ 1
      | inr v =>
        change (1 : G) ∈ (if v.2 = 2 then H else Finset.univ)
        split
        · simp [H]
        · exact Finset.mem_univ 1
    | inr x => simp [alphabet, H]⟩
let Operator := Matrix C C Complex
let isUnitary : {n : Type} → [Fintype n] → [DecidableEq n] →
    Matrix n n Complex → Prop := fun U =>
  Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
let Bases := (i : O) → Matrix (Ancilla i) (Ancilla i) Complex
let validBasis : Bases → Prop := fun basis =>
  (∀ i : O, isUnitary (basis i)) ∧
  (∀ (i : O) (s : Ancilla i), basis i s (zero i) = amplitude i s) ∧
  (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
  (∀ x : Fin 3, basis (Sum.inr x) = 1)
let initialEmbedding : (i : O) → Matrix (C × Ancilla i) C Complex :=
  fun i out inp => if out = (inp, zero i) then 1 else 0
let read : (i : O) → Ancilla i → Matrix C (C × Ancilla i) Complex :=
  fun i s out inp => if inp = (out, s) then 1 else 0
let liftBasis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
let coherent : Bases → (i : O) →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun basis i =>
  Matrix.conjTranspose (liftBasis i (basis i)) * circuit i * liftBasis i (basis i)
let fine : Bases → (i : O) → Ancilla i → Operator := fun basis i s =>
  read i s * coherent basis i * initialEmbedding i
let order : List O := Finset.toList Finset.univ
let FineRecord := (i : O) → Ancilla i
let counted : Bases → FineRecord → Operator := fun basis κ =>
  List.foldl (fun U i => fine basis i (κ i) * U) 1 order
let BinaryRecord := O → Fin 2
let joint : BinaryRecord → Operator := fun κ =>
  List.foldl (fun U i =>
    (if κ i = 0 then outputChecks i else 1 - outputChecks i) * U) 1 order
let P : Operator := VM * Matrix.conjTranspose VM
let subgroupZero : (L : Subgroup G) → L := fun L => ⟨1, L.one_mem⟩
let subgroupAmplitude : (L : Subgroup G) → Complex := fun L =>
  Complex.ofReal ((Real.sqrt (Fintype.card L : Real))⁻¹)
let validSubgroupBasis : (L : Subgroup G) → Matrix L L Complex → Prop :=
  fun L B => isUnitary B ∧ ∀ s : L, B s (subgroupZero L) = subgroupAmplitude L
let subgroupInitialize : (L : Subgroup G) → Matrix (C × L) C Complex :=
  fun L out inp => if out = (inp, subgroupZero L) then 1 else 0
let subgroupLift : (L : Subgroup G) → Matrix L L Complex →
    Matrix (C × L) (C × L) Complex := fun L B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
let controlledGauge : (L : Subgroup G) → V → Matrix (C × L) (C × L) Complex :=
  fun L v out inp =>
    if out.2 = inp.2 ∧ out.1 = action v (Subtype.val inp.2) inp.1 then 1 else 0
let subgroupCoherent : (L : Subgroup G) → Matrix L L Complex → V →
    Matrix (C × L) (C × L) Complex := fun L B v =>
  Matrix.conjTranspose (subgroupLift L B) * controlledGauge L v * subgroupLift L B
let subgroupAverage : (L : Subgroup G) → V → Operator := fun L v out inp =>
  (Fintype.card L : Complex)⁻¹ * Finset.sum Finset.univ (fun s : L =>
    if out = action v (Subtype.val s) inp then 1 else 0)
let subgroupZeroProjector : (L : Subgroup G) → Matrix (C × L) (C × L) Complex :=
  fun L out inp => if out = inp ∧ inp.2 = subgroupZero L then 1 else 0
let liftFlag : (L : Subgroup G) → Matrix (C × L) (C × L) Complex →
    Matrix ((C × L) × Fin 2) ((C × L) × Fin 2) Complex :=
  fun L U out inp => if out.2 = inp.2 then U out.1 inp.1 else 0
let copyIndicator : (L : Subgroup G) →
    Matrix ((C × L) × Fin 2) ((C × L) × Fin 2) Complex :=
  fun L out inp =>
    if out.1 = inp.1 ∧ out.2 =
      (if inp.1.2 = subgroupZero L then inp.2 else if inp.2 = 0 then 1 else 0)
    then 1 else 0
let flagInitialize : (L : Subgroup G) → Matrix ((C × L) × Fin 2) C Complex :=
  fun L out inp => if out = ((inp, subgroupZero L), 0) then 1 else 0
let flagRead : (L : Subgroup G) → Fin 2 →
    Matrix (C × L) ((C × L) × Fin 2) Complex :=
  fun L b out inp => if inp = (out, b) then 1 else 0
let binaryOutcome : (L : Subgroup G) → Matrix L L Complex → V → Fin 2 →
    Matrix (C × L) C Complex := fun L B v b =>
  flagRead L b *
    (Matrix.conjTranspose (liftFlag L (subgroupCoherent L B v)) *
      copyIndicator L * liftFlag L (subgroupCoherent L B v)) * flagInitialize L
((∃ basis : Bases, validBasis basis) ∧
  ∀ basis : Bases, validBasis basis →
    counted basis zero = P ∧ joint (fun _ => 0) = P ∧
    (Finset.sum Finset.univ (fun κ : FineRecord =>
      Matrix.conjTranspose (counted basis κ) * counted basis κ) = (1 : Operator)) ∧
    (Finset.sum Finset.univ (fun κ : BinaryRecord =>
      Matrix.conjTranspose (joint κ) * joint κ) = (1 : Operator))) ∧
(∀ L : Subgroup G,
  (∃ B : Matrix L L Complex, validSubgroupBasis L B) ∧
  ∀ B : Matrix L L Complex, validSubgroupBasis L B →
  ∀ v : V,
    let U := subgroupCoherent L B v
    let A := subgroupAverage L v
    isUnitary U ∧
    (∀ b : Fin 2,
      Matrix.conjTranspose U *
        (if b = 0 then subgroupZeroProjector L else 1 - subgroupZeroProjector L) *
          subgroupInitialize L =
        subgroupInitialize L * (if b = 0 then A else 1 - A)) ∧
    (∀ b : Fin 2,
      binaryOutcome L B v b = subgroupInitialize L * (if b = 0 then A else 1 - A)))

```

Immediate internal dependencies: LocalCheckExtractionAndResourceCount, CompletePhysicalQuantumInstrument, FiniteProjectiveMeasurement, LocalChecksSpecifyExactlyTheEndpointCodes.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixAdjointProduct (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/BinaryLudersVerifierAndCompletionDistinction.json), [proof](Proofs/BinaryLudersVerifierAndCompletionDistinction.lean), [compilation evidence](evidence/BinaryLudersVerifierAndCompletionDistinction-compile.json).

## CompletelyEvaluatedNonstabilizerOutput: Example 7.1: A completely evaluated nonstabilizer output

Main result; pending.

### Article

Example 7.1 — exact quotation from the matching article TeX:
“Let $G$ permute the coordinates of the zero-sum plane in $\mathbb R^3$,
with orthonormal basis
\[
 v_1=(2,-1,-1)/\sqrt6,\qquad v_2=(0,1,-1)/\sqrt2.
\]
The standard representation's real matrix coefficient
$f(g)=\langle v_1,gv_1\rangle$ is $1$ when $g$ fixes coordinate $1$,
and $-1/2$ otherwise. Thus, in our six-element convention,
\[
\begin{array}{c|rrrrrr}
g&e&a&b&ab&ba&c\\\hline
f(g)&1&-1/2&1&-1/2&-1/2&-1/2
\end{array}
\]
Indeed, a permutation fixing that coordinate leaves $v_1$ fixed; otherwise
the dot product of two permutations of $(2,-1,-1)$ is $-3$, divided by $6$.
The vector
\[
 |F\rangle=\frac1{\sqrt3}\sum_{g\in G}f(g)|g\rangle
\]
has norm one since $\sum_gf(g)^2=2+4/4=3$. The exact branch table is
\[
\begin{array}{c|c|c}
 r&K_r|F\rangle&\|K_r|F\rangle\|^2\\\hline
 e&( |e\rangle-\tfrac12|a\rangle)/\sqrt3&5/12\\
 b&( |e\rangle-\tfrac12|a\rangle)/\sqrt3&5/12\\
 c&-(|e\rangle+|a\rangle)/(2\sqrt3)&1/6
\end{array}
\]
The amplitudes sum in squared norm to one, with the $c$ branch also equal
to $-|+\rangle/\sqrt6$. On records $e$ and $b$, the normalized retained
state is
\[
 |M\rangle=(2|0\rangle-|1\rangle)/\sqrt5,
 \qquad (\langle X\rangle,\langle Y\rangle,\langle Z\rangle)
          =(-4/5,0,3/5),
\]
where $|0\rangle=|e\rangle$, $|1\rangle=|a\rangle$.
For a pure one-qubit stabilizer state the Bloch vector lies on a coordinate
axis. This vector does not; more strongly its absolute-coordinate sum
is $7/5>1$, outside the convex stabilizer octahedron.

In the parallel thirteen-edge prototype, accepting the herald and retaining
only $r=e,b$ has total probability
\[
 \frac19\left(\frac5{12}+\frac5{12}\right)=\frac5{54}.
\]
Independent preparations of the \emph{known} encoded input $V_G|F\rangle$
therefore require a mean $54/5$ preparations per such output. The remaining
probability is not free: it includes abort data and accepted $c$ outputs
which this application does not retain.

The encoded Fourier input is a supplied resource. Its preparation cost,
verification, and noise are not established by this calculation, so this
example does not create magic from pure Clifford resources for free.
Prior $S_3$-based magic extraction appears in Huang, Warman,
Sch\"afer-Nameki and Chen~\cite{HybridRough}, arXiv:2510.20890v3,
\S6.6.2, equations (6.45)--(6.52). That construction starts from a
$\mathbb Z_3$ Fourier stabilizer, transfers to an $S_3$ input by a rough
interface, then uses diagonal-$\mathbb Z_2$ gauging, another boundary
gauging and postselection. Its displayed final state is
$(|0\rangle+e^{2\pi i/3}|1\rangle)/\sqrt2$, a different state from $|M\rangle$.
The present calculation is an application of the explicitly evaluated
boundary-restriction instrument to a specified input; no new magic-state
or protocol-priority claim is made.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 3.15, p. 10:
“\label{def:parallel13}
In one simultaneous measurement layer, test $P_H$ on each of
$h_{0,2}$ and $h_{1,2}$ and measure the three-valued coarse coset
$Q_r$ on $h_{2,2}$. Accept only if the first two binary tests have
outcome ``pass''. For an accepted outcome $r$, apply the three
single-edge gates $T(r)$ in parallel. Its accepted physical branch is
\begin{equation}
 D_r=T(r)Q_{r,h_{2,2}}P_{H,h_{1,2}}P_{H,h_{0,2}}.
 \label{eq:D13}
\end{equation}
All other measurement outcomes mean abort; they do not authorize a
retry of an unknown input state.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Example 7.1; pp. 15–16; matching TeX english/fourier-application.tex, line 3. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=15)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint retained: Example 7.1, “A completely evaluated nonstabilizer output,” pp. 15–16 of Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=15 . I extracted and read those pages from the exact local Git object, PDF SHA256 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. I read english/fourier-application.tex completely and the necessary defining passages of english/diagram-maps.tex and english/physical-construction.tex (Definitions 2.1, 3.1, 3.3 and 3.15). The application TeX is byte-identical to the frozen revision, SHA256 9ded2074b158b813778cc0467e615b03e440aa9369f79fe75c74cdaa020a3864. Observed project HEAD is 5f688461c29d660a5455d981c3423744499f1f6c. item.portal is null; no Alphabeta portal endpoint or external-literature replacement is used.

Checked the complete accessible local counterpart of input.defectReport, source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It reports no defective statement or missing correction for this exact example, and explicitly retains its useful yield 5/54 and supplied-input qualification. The relevant passages of research/construction/ENGLISH_REVIEW.md and research/diagram-bridge/ENGLISH_REVIEW.md also confirm the coefficient convention, branch probabilities, Bloch coordinates and mean 54/5. Consulted research/formalization-route-notes.md and the independent-repeat interpretation in research/width-yield-proof.md. No necessary local source was inaccessible and no missing correction was identified. The live remote report and URLs were not independently retrieved; exact frozen article bytes and local source/report counterparts were accessible. PDF extraction used PyMuPDF after finding pdftotext unavailable. No prior-art article was independently read or used as a theorem supplier.

Concrete conventions: G is Equiv.Perm (Fin 3), with right-to-left composition. Printed coordinate labels 1,2,3 become 0,1,2, so a=(0 1), b=(1 2), c=(0 2). H is exactly {1,a}; the three right-coset representatives are exactly {1,b,c}. The qubit uses Fin 2 with hLabel 0=identity and hLabel 1=a. The stated real vectors v1 and v2 define planeBasis, and permutationAction g sends coordinate vector v to i ↦ v(g inverse i), the usual active permutation representation on the invariant zero-sum plane. standardRepresentation is its matrix in that basis; f is its (0,0) coefficient, rather than a function defined by the desired answer. F is f/sqrt 3. J sends the qubit basis vector i to the group basis hLabel i*r; K is its actual complex conjugate transpose. All basis coordinates are orthonormal; matrix output indices come first.

The conclusion retains the coordinate-fixing formula, all six printed coefficient values, input normalization, every exact unnormalized branch and probability, their total probability one, and the c-branch equality -plus/sqrt 6 with its sign. Normalization divides actual branch coordinates by the positive real square root of their actual squared norm; e and b give magic=(2 ket0-ket1)/sqrt 5 as vectors, not merely matching distributions. pauli contains the actual X,Y,Z matrices, and bloch computes the real parts of their actual expectation values in magic. The conclusion gives (-4/5,0,3/5), excludes all six pure stabilizer Bloch vertices, gives absolute-coordinate sum 7/5>1, and excludes every convex combination of the six signed coordinate-axis vertices. stabilizerOctahedron is defined by nonnegative weights summing to one on exactly those six vertices. Thus the nonstabilizer assertion is about the retained pure qubit and its exclusion from the mixed stabilizer polytope, not an uninterpreted predicate.

The microscopic portion retains all thirteen oriented edges and six potentials. Internal columns Fin 2 stand for printed columns 1 and 2. z has the exact left boundary g, right boundary identity and oriented labels u_s*u_t inverse. VG has the uniform amplitude 1/216 over all six potentials. VM has amplitude 1/72, restricting exactly the two top potentials to H. P and Q are the actual diagonal membership/right-coset selectors, T right-multiplies all three rightmost horizontal labels by r inverse, and D=T*Q*P1*P0. encodedF and physicalBranch are their actual matrix-vector images. No abstract encoding or branch identity is assumed. The normalized physical e,b outputs are VM applied to magic. usefulProbability is the sum of their actual Born squared norms and is asserted equal to the displayed (1/9)(5/12+5/12)=5/54. Accepted c outcomes are excluded from this application's useful event; aborts are likewise not counted as useful.

The retry conclusion explicitly assumes measurable independent Boolean readouts for fresh preparations of the fixed supplied known encodedF input, each with success probability equal to the actual usefulProbability. The nonnegative tail-indicator series counts all preparations through and including the first useful output, with infinity for no success. Its actual expectation is asserted equal to 54/5. Independence is a hypothesis; neither the mean nor the success probability is assumed. This models known-resource preparation only, without authorizing a retry, reset or copying operation on an unknown aborted input. No preparation circuit, resource verification, noise model, decoder correctness, circuit-level fault distance, noise resilience, free Clifford-to-magic construction or priority claim is assumed or concluded. The source's preparation-cost and prior-art qualifications remain scope metadata; they are not turned into new mathematical endpoints. The dot-product calculation and sum-of-coefficient-squares justification are source proof steps and are not appended as separate obligations.

Applied input.request's physical-scope conventions and the material owner clarification in source/quantum-foundations-direction.md, SHA256 9c5a9d405e19c5655845ea43f214cd641fe4ad63ce412819b8583e1ba7425a5a, with evidence/owner-quantum-foundations-extension.json, SHA256 f348a8b4bbce18ed96a00bd3c82fff92dc2f1de4c388741d6a04b487623f4262. Finite-dimensional Hilbert coordinates and Born/Kraus probabilities are adopted physical conventions. This clarification leaves Example 7.1 unchanged and does not invent an original-article defect. No owner statement amendment is applied; no amendment request ID for this endpoint was supplied or invented.

Validation: EndpointCheck.lean defines CompletelyEvaluatedNonstabilizerOutput : Prop using exactly the returned type expression. Its final check exited 0 without warnings or errors, and #print axioms reports only propext, Classical.choice and Quot.sound. This validates statement elaboration, not a theorem proof; value is null. Initial checks exposed a missing Complex import and then an unused basis binding; both were repaired without changing or weakening the mathematical endpoint. Every Lean check used the prescribed bash compile-with-slot.sh with /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock and timeout --kill-after=8s 180s after slot acquisition, followed by Lean v4.36.0-rc2 -j1. No memory failure, compiler timeout or separate slot-wait expiry occurred.

Specific imports: Mathlib.Basic.Complex.Basic, Mathlib.GroupTheory.Perm.Fin, Mathlib.Analysis.SpecialFunctions.Sqrt, Mathlib.LinearAlgebra.Matrix.ConjTranspose, Mathlib.Probability.Independence.Basic and Mathlib.MeasureTheory.Integral.Lebesgue.Basic. Existing compiled Mathlib outputs were used at verified pin 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. Actual APIs include Equiv.Perm, Equiv.swap, Finset.sum/filter/image, Matrix.conjTranspose/mulVec, Complex.normSq, Real.sqrt, ProbabilityTheory.iIndepFun, MeasureTheory.lintegral and ENNReal.ofReal. No Xiao or Physlib declaration is used or credited as proof support for this statement elaboration. The existing prerequisite plan is unchanged; no new prerequisite ID, proof assumption, sorry, new axiom, native_decide or upstream rebuild is introduced. context.feedback is empty. All new files were written only in the temporary workspace. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem CompletelyEvaluatedNonstabilizerOutput : letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let usefulRecords : Finset G := {1, b}
let hLabel : Fin 2 → G := fun i => if i = 0 then 1 else a
let v1 : Fin 3 → Real := fun i => (if i = 0 then 2 else -1) / Real.sqrt 6
let v2 : Fin 3 → Real := fun i =>
  (if i = 0 then 0 else if i = 1 then 1 else -1) / Real.sqrt 2
let planeBasis : Fin 2 → Fin 3 → Real := fun i => if i = 0 then v1 else v2
let permutationAction : G → (Fin 3 → Real) → Fin 3 → Real :=
  fun g v i => v (g⁻¹ i)
let standardRepresentation : G → Matrix (Fin 2) (Fin 2) Real := fun g i j =>
  Finset.sum Finset.univ (fun k =>
    planeBasis i k * permutationAction g (planeBasis j) k)
let f : G → Real := fun g => standardRepresentation g 0 0
let F : G → Complex := fun g => ((f g / Real.sqrt 3 : Real) : Complex)
let normSq := fun {ι : Type} [Fintype ι] (ψ : ι → Complex) =>
  Finset.sum Finset.univ (fun i => Complex.normSq (ψ i))
let ket : Fin 2 → Fin 2 → Complex := fun i j => if j = i then 1 else 0
let J : G → Matrix G (Fin 2) Complex := fun r g i =>
  if g = hLabel i * r then 1 else 0
let K : G → Matrix (Fin 2) G Complex := fun r => Matrix.conjTranspose (J r)
let branch : G → Fin 2 → Complex := fun r => Matrix.mulVec (K r) F
let plus : Fin 2 → Complex := fun i =>
  (ket 0 i + ket 1 i) / ((Real.sqrt 2 : Real) : Complex)
let magic : Fin 2 → Complex := fun i =>
  (2 * ket 0 i - ket 1 i) / ((Real.sqrt 5 : Real) : Complex)
let normalizedBranch : G → Fin 2 → Complex := fun r i =>
  branch r i / ((Real.sqrt (normSq (branch r)) : Real) : Complex)
let pauli : Fin 3 → Matrix (Fin 2) (Fin 2) Complex := fun k i j =>
  if k = 0 then (if i ≠ j then 1 else 0)
  else if k = 1 then
    (if i = 0 ∧ j = 1 then -Complex.I
     else if i = 1 ∧ j = 0 then Complex.I else 0)
  else (if i = j then (if i = 0 then 1 else -1) else 0)
let bloch : Fin 3 → Real := fun k => Complex.re
  (Finset.sum Finset.univ (fun i =>
    starRingEnd Complex (magic i) * Matrix.mulVec (pauli k) magic i))
let stabilizerVertex : (Fin 3 × Bool) → Fin 3 → Real := fun s k =>
  if k = s.1 then (if s.2 then 1 else -1) else 0
let stabilizerOctahedron : Set (Fin 3 → Real) :=
  {w | ∃ weights : (Fin 3 × Bool) → Real,
    (∀ s, 0 ≤ weights s) ∧
    Finset.sum Finset.univ weights = 1 ∧
    ∀ k, w k = Finset.sum Finset.univ (fun s => weights s * stabilizerVertex s k)}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Operator := Matrix Configuration Configuration Complex
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if out = z g q then 1 else 0)
let VM : Matrix Configuration (Fin 2) Complex := fun out i =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if out = z (hLabel i) q then 1 else 0)
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let P : Fin 3 → Operator := fun j out inp =>
  if out = inp ∧ inp (Sum.inl (j, 2)) ∈ H then 1 else 0
let Q : G → Operator := fun r out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset r then 1 else 0
let boundaryAction : G → Configuration → Configuration := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let D : G → Operator := fun r => T r * Q r * P 1 * P 0
let encodedF : Configuration → Complex := Matrix.mulVec VG F
let physicalBranch : G → Configuration → Complex := fun r =>
  Matrix.mulVec (D r) encodedF
let usefulProbability : Real :=
  Finset.sum usefulRecords (fun r => normSq (physicalBranch r))
(∀ g : G, f g = if g 0 = 0 then 1 else -(1 / 2 : Real)) ∧
f 1 = 1 ∧ f a = -(1 / 2 : Real) ∧ f b = 1 ∧
f (a * b) = -(1 / 2 : Real) ∧ f (b * a) = -(1 / 2 : Real) ∧
f c = -(1 / 2 : Real) ∧
normSq F = 1 ∧
branch 1 = (fun i =>
  (ket 0 i - (1 / 2 : Complex) * ket 1 i) / ((Real.sqrt 3 : Real) : Complex)) ∧
branch b = (fun i =>
  (ket 0 i - (1 / 2 : Complex) * ket 1 i) / ((Real.sqrt 3 : Real) : Complex)) ∧
branch c = (fun i =>
  -(ket 0 i + ket 1 i) / (2 * ((Real.sqrt 3 : Real) : Complex))) ∧
branch c = (fun i => -plus i / ((Real.sqrt 6 : Real) : Complex)) ∧
normSq (branch 1) = (5 / 12 : Real) ∧
normSq (branch b) = (5 / 12 : Real) ∧
normSq (branch c) = (1 / 6 : Real) ∧
Finset.sum representatives (fun r => normSq (branch r)) = 1 ∧
normalizedBranch 1 = magic ∧ normalizedBranch b = magic ∧
normSq magic = 1 ∧
bloch 0 = -(4 / 5 : Real) ∧ bloch 1 = 0 ∧ bloch 2 = (3 / 5 : Real) ∧
(¬ ∃ s : Fin 3 × Bool, bloch = stabilizerVertex s) ∧
Finset.sum Finset.univ (fun k => |bloch k|) = (7 / 5 : Real) ∧
(1 : Real) < Finset.sum Finset.univ (fun k => |bloch k|) ∧
bloch ∉ stabilizerOctahedron ∧
normSq encodedF = 1 ∧
(∀ r ∈ usefulRecords,
  (fun cfg => physicalBranch r cfg /
    ((Real.sqrt (normSq (physicalBranch r)) : Real) : Complex)) =
    Matrix.mulVec VM magic) ∧
usefulProbability = (1 / 9 : Real) * ((5 / 12 : Real) + (5 / 12 : Real)) ∧
usefulProbability = (5 / 54 : Real) ∧
(∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
  MeasureTheory.IsProbabilityMeasure μ →
  ∀ trial : Nat → Ω → Bool,
  (∀ k : Nat, Measurable (trial k)) →
  ProbabilityTheory.iIndepFun trial μ →
  (∀ k : Nat, μ {ω : Ω | trial k ω = true} = ENNReal.ofReal usefulProbability) →
  MeasureTheory.lintegral μ (fun ω : Ω =>
    tsum (fun k : Nat =>
      if ∀ j : Fin k, trial (Fin.val j) ω = false
      then (1 : ENNReal) else 0)) = (54 / 5 : ENNReal))

```

Immediate internal dependencies: RefinementToTheDesiredInstrument, ParallelProtectedEndpointPrototypeWithHonestCost, KnownInputRetryCostAndWidthDependentYield.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/CompletelyEvaluatedNonstabilizerOutput.json), [proof](Proofs/CompletelyEvaluatedNonstabilizerOutput.lean), [compilation evidence](evidence/CompletelyEvaluatedNonstabilizerOutput-compile.json).

## ExactFiniteConfigurationAudit: Exact finite configuration counts supporting the microscopic construction

Main result; compiled and axiom-checked.

### Article

Section 8, unnumbered finite-audit results — exact quotation from the matching article TeX:
“Two independent exact-integer implementations accompany the paper.
\path{research/construction/explore_ladder.py} checks the actual
potential configurations and branch maps.
\path{research/fault-testing/microscopic_audit.py} independently
checks all $279936=6^7$ input configurations, the 54 nonzero sequential
branch columns, all 92 edge supports of size at most two, and 1296
valid-trit readout-fault cases. For the parallel instrument there are
31104 accepted input configurations and six nonzero logical branch
columns, each covering all 5184 configurations of its output orbit.
The scripts also check all 10368 mixed-code configurations under the
common-controller counterexample. These finite checks supplement the
proofs; arbitrary Kraus operators and arbitrary reference systems are
handled algebraically, rather than by sampling noise channels.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

Hypotheses/conventions — Definition 3.1, p. 5–6:
“\label{def:ladder13}
Let $G=S_3$, $a=(12)$, $b=(23)$, $c=(13)$,
$H=\{e,a\}$, and $\mathcal R=\{e,b,c\}$. Permutations multiply by
right-to-left composition. The patch has horizontal edges
\[
 h_{x,y}:(x,y)\longrightarrow(x+1,y),
 \qquad 0\leq x\leq2,\quad 0\leq y\leq2,
\]
and vertical edges
\[
 v_{x,y}:(x,y)\longrightarrow(x,y+1),
 \qquad x\in\{1,2\},\quad y\in\{0,1\}.
\]
Its six gauge vertices are $(x,y)$ with $x\in\{1,2\}$ and
$y\in\{0,1,2\}$. Its left and right boundaries are rough; its top
and bottom boundaries are smooth. Every edge has physical Hilbert space
$\mathbb C[G]$ with orthonormal group basis. There are four triangular
truncated plaquettes at the rough boundaries and two quadrilateral
plaquettes in the middle column.

For $g\in G$ and six potentials $q=(q_{x,y})$, assign potentials
$u_{0,y}=g$, $u_{3,y}=e$, and $u_{x,y}=q_{x,y}$ internally, and write
$z(g,q)$ for the edge configuration
\begin{equation}
 z_{s\to t}(g,q)=u_su_t^{-1}.
 \label{eq:potential-labels13}
\end{equation}
Thus
\[
 h_{0,y}=gq_{1,y}^{-1},\quad
 h_{1,y}=q_{1,y}q_{2,y}^{-1},\quad
 h_{2,y}=q_{2,y},\quad
 v_{x,y}=q_{x,y}q_{x,y+1}^{-1}.
\]”

Hypotheses/conventions — Section 3.1, p. 6, equations (2)–(4) and the vertex/membership operator conventions:
“For complete specificity, define the plaquette projectors diagonally
by the following words, each required to equal $e$:
\begin{align}
 h_{0,y}v_{1,y}h_{0,y+1}^{-1}&=e,
 &&y=0,1,\\
 h_{1,y}v_{2,y}h_{1,y+1}^{-1}v_{1,y}^{-1}&=e,
 &&y=0,1,\\
 h_{2,y}h_{2,y+1}^{-1}v_{2,y}^{-1}&=e,
 &&y=0,1.
 \label{eq:flat-words13}
\end{align}
These are oriented products of the actual triangular and quadrilateral
plaquettes. Their identity conditions are unchanged by a cyclic change
of basepoint.
For $s\in G$, the vertex permutation $A_v^{(s)}$ applies
$L^s|x\rangle=|sx\rangle$ on outgoing edges and
$R^s|x\rangle=|xs^{-1}\rangle$ on incoming edges. For a subgroup
$J\leq G$, put
\[
 A_v^J=|J|^{-1}\sum_{s\in J}A_v^{(s)},\qquad
 P_{H,f}=\sum_{h\in H}|h\rangle_f\langle h|.
\]”

Hypotheses/conventions — Definition 3.3, p. 6–7:
“\label{def:two-encodings13}
The input encoding and output encoding are
\begin{align}
 V_G|g\rangle
 &=\frac1{216}\sum_{q\in G^6}|z(g,q)\rangle,
 &&g\in G,\label{eq:VG13}\\
 V_M|h\rangle
 &=\frac1{72}
 \sum_{\substack{q_{1,2},q_{2,2}\in H\\
                  q_{1,0},q_{2,0},q_{1,1},q_{2,1}\in G}}
 |z(h,q)\rangle,
 &&h\in H.\label{eq:VM13}
\end{align}
The input checks are the six flatness projectors and all six $A_v^G$.
The mixed output checks are the same six flatness projectors,
$A_{(1,2)}^H,A_{(2,2)}^H$, the other four $A_v^G$, and
$P_{H,h_{0,2}},P_{H,h_{1,2}},P_{H,h_{2,2}}$.”

Hypotheses/conventions — Definition 3.11, p. 9:
“\label{def:branches13}
For $s\in\mathcal R$ put
$Q_s=\sum_{x\in Hs}|x\rangle\langle x|$.
A native coarse readout can be implemented with a qutrit: choose
$f:G\to\mathbb Z/3$ labeling the three right cosets, initialize
$|0\rangle$, apply
\[
 U_f|x,z\rangle=|x,z+f(x)\rangle,
\]
and measure the qutrit in its computational basis. This formula
defines a unitary without treating $\mathcal R$ as a group.
Let $W_j(s)=A_{(j,2)}^{(s)}$, for $j=1,2$, and put
\[
 T(r)=\prod_{y=0}^2 R_{h_{2,y}}^r.
\]
For $s_1,s_2,r\in\mathcal R$ the sequential physical branch is
\begin{equation}
 B_{s_1,s_2,r}
 =T(r) Q_{r,h_{2,2}} W_2(s_2) Q_{s_2,h_{1,2}}
     W_1(s_1) Q_{s_1,h_{0,2}}.
 \label{eq:B13}
\end{equation}
The logical Kraus maps $K_r$ are those of Section~\ref{sec:diagram-bridge}.”

Hypotheses/conventions — Definition 3.15, p. 10:
“\label{def:parallel13}
In one simultaneous measurement layer, test $P_H$ on each of
$h_{0,2}$ and $h_{1,2}$ and measure the three-valued coarse coset
$Q_r$ on $h_{2,2}$. Accept only if the first two binary tests have
outcome ``pass''. For an accepted outcome $r$, apply the three
single-edge gates $T(r)$ in parallel. Its accepted physical branch is
\begin{equation}
 D_r=T(r)Q_{r,h_{2,2}}P_{H,h_{1,2}}P_{H,h_{0,2}}.
 \label{eq:D13}
\end{equation}
All other measurement outcomes mean abort; they do not authorize a
retry of an unknown input state.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Section 8, unnumbered finite-audit results; pp. 16–17; matching TeX english/s3-young-boundary-recovery.tex, line 86. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators. Original TeX cross-references: sec:diagram-bridge = Section 2 (pp. 2–5).](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=16)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Section 8, unnumbered exact finite-audit results, pages 16–17 of Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=16 ; matching english/s3-young-boundary-recovery.tex:86–98. Read the actual original PDF pages 2, 16 and 17 using PyMuPDF, the quoted definitions in context.item.article, the matching physical-construction.tex definitions and fault-certificate.tex counterexample, both complete exact-integer scripts cited by the article, their saved result files, the relevant construction and fault-testing reviews, and research/formalization-route-notes.md. The pinned PDF was recovered read-only from its exact local Git object: SHA256 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. The pinned main TeX has SHA256 f65598b3caf8ce18b37dbb9f7d6e656a5c0569f0d93089ef52939a1b5ed30b18; the audit paragraph is byte-identical in the current TeX. Both scripts and the physical-construction and fault-certificate fragments are unchanged from the original pin. Local source hashes are recorded in source-evidence.json. GitHub URLs were resolved through these local repository snapshots rather than independently fetched over HTTP.

Checked all of the local counterpart of input.defectReport, source/status-and-corrections.md, at observed repository HEAD 5f688461c29d660a5455d981c3423744499f1f6c, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It explicitly confirms the exact finite counts and distinguishes these checks from an enumeration of arbitrary quantum channels. Neither this report nor the supporting reviews reports a statement defect or missing correction for this original audit endpoint. Retain the article; item.portal is null, so no Alphabeta portal substitution applies. The optional LADDER_AUDIT.md named in microscopic_audit.py's introductory docstring is absent from research/fault-testing. This stale documentation reference was inaccessible; the actual script, saved results, fault-model sources and reviews were accessible and specify the audited experiment. No required mathematical correction is missing.

The type states the mathematical content of this selected finite audit. It does not assert that a Python interpreter has been verified or that the theorem has been proved in Lean. G is exactly Equiv.Perm (Fin 3), with right-to-left multiplication; points 0,1,2 denote article points 1,2,3. Thus a=(12), b=(23), c=(13), H={e,a}, R={e,b,c}. Representatives are a set of canonical right-coset symbols, never a quotient group. The first summand of E is the nine horizontal edges h_(x,y); the second is the four vertical edges v_(x+1,y). Q contains precisely the six internal potentials q_(x+1,y). C retains all thirteen edge labels. z uses left-boundary potential g, right-boundary identity, and exactly u_source*u_target^(-1). W j is the complete vertex operation at article (j+1,2), including the incoming vertical edge; T r right-multiplies precisely all three rightmost horizontal edges by r inverse. All label orders and translation sides are retained.

inputs counts logical labels and gauge tuples, and inputConfigurations separately counts their distinct physical configurations; both are 279936=6^7. mixedTuples restricts exactly the two top potentials to H and leaves the four lower potentials arbitrary in G. orbit h is the actual mixed-code support of V_M|h>, with 5184 distinct configurations, and the e and a orbits are disjoint. Nonzero sequential columns are the pairs (g,complete record) with a nonempty selected input set. Each selection is evaluated at the actual successive measurement times, followed by the full W,W,T permutation. The conclusions give 54 columns, nine per logical basis input, the 5184 selected configurations per nonzero column, and its complete output orbit with logical value g*r^(-1). The parallel selection tests the first two ORIGINAL top labels in H and the third original label in Hr; only T follows. Its accepted input tuples and distinct physical inputs both number 31104. There are exactly six nonzero parallel columns, one per logical basis label, each mapping all 5184 selected tuples onto the entire corresponding output orbit. Since all encoding amplitudes on the selected supports are the same nonzero 1/216, these are precisely the nonzero logical branch columns; no unspecified encoding, cancellation assumption or desired branch identity is added as a hypothesis. This endpoint is about configuration counts and coverage; the separate normalized quantum branch theorems are not appended.

supports contains every distinct subset of the thirteen edges of cardinality at most two, including the empty subset: 1+13+78=92. graph collapses the rough boundaries to L and B (B denotes the article's right vertex R), retains all six internal vertices, and forgets orientation only for graph connectivity. For every such support the complement is connected, the support alone has no boundary-to-boundary path, and its two mixed-code logical configurations have identical exact label histograms. marginalCount is an integer histogram over distinct actual orbit configurations, without assuming independent or product marginals.

The 1296 readoutCases are all 6^3 choices of g and the two top potentials, all three readout locations, and either of the two incorrect canonical symbols at that location. initialRow is the actual top row, rowW is the restriction of the physical gauge action, and faultyRow computes the entire sequential top-row circuit with exactly one incorrect announcement and correct subsequent measurements of the current labels. The alternative symbol is compared to the ideal record at that location, whose preceding readouts are fault-free. Each case concludes that at least one final top edge fails H membership, exactly the rejection checked by the script; all four lower potentials are unrestricted and irrelevant to this top-label check. The script orders its two nonidentity representatives oppositely to Definition 2.1 and calls (12) s; quantifying over the actual alternative symbols preserves all cases independently of this enumeration. This is a finite valid-trit fault audit, not an assertion covering arbitrary Kraus faults by enumeration. Finally mixedConfigurations counts all 10368 distinct configurations across both output logical orbits, and image(T a,orbit h)=orbit(h*a) is the exact common-controller orbit swap checked on every one. This uses the actual three-edge controller operation, outside the one-data-edge fault model. Definitions of the selected experiments are retained; no intermediate proof deductions are translated as additional proof-step endpoints.

Applied input.request's distinction among ideal coherence, microscopic implementation, encoded distance and circuit-level fault distance. These finite checks supplement the algebraic proofs for arbitrary Kraus operators and arbitrary reference systems; no noise sampling, assumed noise resilience, assumed decoder correctness, or noisy-verifier certificate is asserted. Read the material owner clarification source/quantum-foundations-direction.md, SHA256 9c5a9d405e19c5655845ea43f214cd641fe4ad63ce412819b8583e1ba7425a5a, and evidence/owner-quantum-foundations-extension.json. It explicitly adopts finite-dimensional quantum mechanics, orthonormal tensor group bases and Born/Kraus measurement semantics while preserving this original mathematical endpoint. The present finite combinatorial statement needs no additional physical postulate. This clarification is not an article defect or an amendment of this statement; no amendment request ID was supplied or invented.

EndpointCheck.lean successfully elaborated exactly the returned type as the Prop-valued declaration ExactFiniteConfigurationAudit. The compiler exited 0 without warnings; its axiom audit lists only propext, Classical.choice and Quot.sound. This validates statement elaboration only; value is null. The single Lean check ran through the mandated compile-with-slot.sh and shared lock /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, then timeout --kill-after=8s 180s and Lean v4.36.0-rc2 -j1, with the compiler timeout starting after slot acquisition. No memory failure, compiler timeout or slot-wait expiry occurred. Specific existing imports were Mathlib.GroupTheory.Perm.Fin, Mathlib.Data.Finset.Powerset, Mathlib.Data.Finset.Union and Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected. The installed Mathlib revision was checked as 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. Its permutation, finite-set, graph connectivity and reachability APIs are actually used. All finite universes, images and filters remain symbolic; the physical configuration universe is never enumerated. No upstream rebuild, new prerequisite ID, new axiom, sorry or native_decide was introduced. Existing planned prerequisite IDs remain unchanged and are not assumed as hypotheses. No Physlib or Xiao result is used or claimed as proof credit in this statement-only check. context.feedback is empty. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem ExactFiniteConfigurationAudit : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let Q := Fin 2 × Fin 3 → G
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let top : Fin 3 → E := fun x => Sum.inl (x, 2)
let W : Fin 2 → G → C → C := fun j s d e =>
  match e with
  | Sum.inl (x, y) =>
    if (x, y) = (Fin.castSucc j, 2) then d e * s⁻¹
    else if (x, y) = (Fin.succ j, 2) then s * d e
    else d e
  | Sum.inr (x, y) =>
    if (x, y) = (j, 1) then d e * s⁻¹ else d e
let T : G → C → C := fun r d e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then d e * r⁻¹ else d e
  | Sum.inr _ => d e
let inputs : Finset (G × Q) := Finset.univ
let inputConfigurations : Finset C :=
  Finset.image (fun p => z p.1 p.2) inputs
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let orbit : G → Finset C := fun h => Finset.image (z h) mixedTuples
let mixedConfigurations : Finset C := Finset.biUnion H orbit
let Record := Fin 3 → G
let records : Finset Record :=
  Finset.filter (fun m => ∀ i : Fin 3, m i ∈ R) Finset.univ
let sequentialSelected : G → Record → Finset Q := fun g m =>
  Finset.filter (fun q =>
    (z g q) (top 0) * (m 0)⁻¹ ∈ H ∧
    (W 0 (m 0) (z g q)) (top 1) * (m 1)⁻¹ ∈ H ∧
    (W 1 (m 1) (W 0 (m 0) (z g q))) (top 2) * (m 2)⁻¹ ∈ H)
    Finset.univ
let sequentialOutput : Record → C → C := fun m d =>
  T (m 2) (W 1 (m 1) (W 0 (m 0) d))
let sequentialColumns : Finset (G × Record) :=
  Finset.filter (fun p => (sequentialSelected p.1 p.2).Nonempty)
    (Finset.product Finset.univ records)
let parallelSelected : G → G → Finset Q := fun g r =>
  Finset.filter (fun q =>
    (z g q) (top 0) ∈ H ∧ (z g q) (top 1) ∈ H ∧
    (z g q) (top 2) * r⁻¹ ∈ H) Finset.univ
let parallelColumns : Finset (G × G) :=
  Finset.filter (fun p => (parallelSelected p.1 p.2).Nonempty)
    (Finset.product Finset.univ R)
let acceptedInputs : Finset (G × Q) :=
  Finset.filter (fun p =>
    (z p.1 p.2) (top 0) ∈ H ∧ (z p.1 p.2) (top 1) ∈ H) inputs
let acceptedConfigurations : Finset C :=
  Finset.image (fun p => z p.1 p.2) acceptedInputs
let Vertex := Sum (Fin 2) (Fin 2 × Fin 3)
let L : Vertex := Sum.inl 0
let B : Vertex := Sum.inl 1
let src : E → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then L
    else if x = 1 then Sum.inr (0, y) else Sum.inr (1, y)
  | Sum.inr (x, y) => Sum.inr (x, Fin.castSucc y)
let tgt : E → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Sum.inr (0, y)
    else if x = 1 then Sum.inr (1, y) else B
  | Sum.inr (x, y) => Sum.inr (x, Fin.succ y)
let graph : Finset E → SimpleGraph Vertex := fun S =>
  SimpleGraph.fromRel (fun u v => ∃ e ∈ S, src e = u ∧ tgt e = v)
let supports : Finset (Finset E) :=
  Finset.filter (fun S => Finset.card S ≤ 2) (Finset.powerset Finset.univ)
let marginalCount : G → Finset E → C → Nat := fun h S labels =>
  Finset.card (Finset.filter (fun d => ∀ e ∈ S, d e = labels e) (orbit h))
let rep : G → G := fun x =>
  if x ∈ H then 1 else if x * b⁻¹ ∈ H then b else c
let Row := Fin 3 → G
let initialRow : (Fin 3 → G) → Row := fun t i =>
  if i = 0 then t 0 * (t 1)⁻¹
  else if i = 1 then t 1 * (t 2)⁻¹ else t 2
let rowW : Fin 2 → G → Row → Row := fun j s d i =>
  if i = Fin.castSucc j then d i * s⁻¹
  else if i = Fin.succ j then s * d i else d i
let idealRecord : Row → Record := fun d =>
  let s₁ := rep (d 0)
  let d₁ := rowW 0 s₁ d
  let s₂ := rep (d₁ 1)
  let d₂ := rowW 1 s₂ d₁
  fun i => if i = 0 then s₁ else if i = 1 then s₂ else rep (d₂ 2)
let faultyRow : Row → Fin 3 → G → Row := fun d location wrong =>
  let s₁ := if location = 0 then wrong else rep (d 0)
  let d₁ := rowW 0 s₁ d
  let s₂ := if location = 1 then wrong else rep (d₁ 1)
  let d₂ := rowW 1 s₂ d₁
  let r := if location = 2 then wrong else rep (d₂ 2)
  Function.update d₂ 2 (d₂ 2 * r⁻¹)
let readoutCases : Finset ((Fin 3 → G) × Fin 3 × G) :=
  Finset.filter (fun p =>
    p.2.2 ∈ R ∧ p.2.2 ≠ idealRecord (initialRow p.1) p.2.1) Finset.univ
Finset.card inputs = 279936 ∧
(6 : Nat) ^ 7 = 279936 ∧
Finset.card inputConfigurations = 279936 ∧
Finset.card sequentialColumns = 54 ∧
(∀ g : G,
  Finset.card (Finset.filter (fun m => (sequentialSelected g m).Nonempty) records) = 9) ∧
(∀ p ∈ sequentialColumns,
  p.1 * (p.2 2)⁻¹ ∈ H ∧
  Finset.card (sequentialSelected p.1 p.2) = 5184 ∧
  Finset.image (fun q => sequentialOutput p.2 (z p.1 q))
    (sequentialSelected p.1 p.2) = orbit (p.1 * (p.2 2)⁻¹)) ∧
Finset.card supports = 92 ∧
(∀ S ∈ supports,
  SimpleGraph.Connected (graph (Finset.univ \ S)) ∧
  ¬ SimpleGraph.Reachable (graph S) L B ∧
  ∀ labels : C, marginalCount 1 S labels = marginalCount a S labels) ∧
Finset.card readoutCases = 1296 ∧
(∀ p ∈ readoutCases,
  ∃ i : Fin 3, faultyRow (initialRow p.1) p.2.1 p.2.2 i ∉ H) ∧
Finset.card acceptedInputs = 31104 ∧
Finset.card acceptedConfigurations = 31104 ∧
Finset.card parallelColumns = 6 ∧
(∀ g : G,
  Finset.card (Finset.filter (fun r => (parallelSelected g r).Nonempty) R) = 1) ∧
(∀ p ∈ parallelColumns,
  p.1 * p.2⁻¹ ∈ H ∧
  Finset.card (parallelSelected p.1 p.2) = 5184 ∧
  Finset.image (fun q => T p.2 (z p.1 q)) (parallelSelected p.1 p.2) =
    orbit (p.1 * p.2⁻¹)) ∧
(∀ h ∈ H, Finset.card (orbit h) = 5184) ∧
Disjoint (orbit 1) (orbit a) ∧
Finset.card mixedConfigurations = 10368 ∧
(∀ h ∈ H, Finset.image (T a) (orbit h) = orbit (h * a))
```

Immediate internal dependencies: UniqueFlatPotentialReconstruction, EndpointOrbitSizesAndAmplitudes, FixedRecordSelectedTupleBijection, TwoEdgeErasureGraphProperties, SharedClassicalControlCanInvalidateTheCertificate.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/ExactFiniteConfigurationAudit.json), [proof](Proofs/ExactFiniteConfigurationAudit.lean), [compilation evidence](evidence/ExactFiniteConfigurationAudit-compile.json).

## RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation: Row-only product-holonomy encoding admits a weight-one logical translation

Main result; compiled and axiom-checked.

### Article

Section 8, unnumbered row-only encoding counterexample — exact quotation from the matching article TeX:
“A row-only product-holonomy
encoding has a weight-one logical translation on its last edge, so it
cannot replace the protected lattice.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Section 8, unnumbered row-only encoding counterexample; p. 17; matching TeX english/s3-young-boundary-recovery.tex, line 100. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=17)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article source: Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026), Section 8, unnumbered row-only encoding counterexample, p. 17; https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=17 . Read the exact pinned PDF's page 17 and Definition 2.1 on page 2, and the matching pinned TeX passage at english/s3-young-boundary-recovery.tex:100. The pinned PDF SHA256 is 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1. The article endpoint is authoritative; item.portal is null and no portal substitution is made.

Checked the complete input.defectReport using source/status-and-corrections.md at local repository HEAD 5838db5ec57250a8a710c5373972b48db0d59924 (SHA256 bea117772d2f65500c17b92d585cbba60a0600ebbf9ae67843f505323837baff). It explicitly records that a row-only holonomy encoding has distance one because a last-edge translation is a nontrivial logical operator. This is a retained counterexample to the project's candidate construction, not a defective statement of the selected article result or an error attributed to external literature. The report supplies no correction to this endpoint. No necessary source was inaccessible and no missing correction was identified. The linked GitHub sources were accessed through the local repository snapshots rather than a live HTTP fetch.

Read research/fault-testing/REPORT.md, in particular its conventions, normalized row definition, and row-distance-one endpoint, as well as research/formalization-route-notes.md and research/diagram-adjoint-conventions.md. The report defines V_Q|q> = |Q|^{-(L-1)/2} times the sum of all ordered Q-labelled rows of product q, for Q=G and Q=H. These passages clarify the row model named by the selected article sentence. Their sequential-circuit and other no-go endpoints are not translated. The audit also discusses a first-edge left translation; the returned endpoint retains the article's last-edge translation, with the appropriate right action.

The expression quantifies n:Nat and sets L=n+1, representing every positive row length, including L=1. G=Equiv.Perm (Fin 3) uses Mathlib permutation multiplication, so products compose right to left. Zero-based Equiv.swap 0 1 represents the article's a=(12). H=Subgroup.zpowers a is exactly the order-two Young subgroup {e,a}. The two conjuncts instantiate the same row property only for G (represented by its top subgroup) and H, as in the explicit row definition. There is no extra assumption about length, an encoding, a decoder, or a desired operator identity. The b,c representatives and coset branch maps do not enter this row counterexample.

Matrices are coordinates in the declared orthonormal group bases. C is the actual set of all L-edge row configurations; holonomy is the ordered product List.prod (List.ofFn x). V is the specified normalized encoding, with coefficient inverse(sqrt(|Q|^n)) exactly on rows of product g. Its isometry identity is a conclusion. T is the concrete basis permutation that multiplies only the final physical label by aQ on the right. R is the concrete logical basis permutation g maps to g*aQ. T's two unitary identities, singleton support, exact weight one, intertwining with V, and non-scalar compressed logical action are conclusions. In the H case the logical action swaps e and a. The non-scalar compression makes the logical translation nontrivial and establishes the obstruction to using this isolated row as the protected lattice. This is an operator statement for arbitrary coherent logical inputs, rather than a numerical check on selected basis states.

The registered LocalOperatorSupport convention is unfolded in orthonormal product-basis coordinates. supported S A means that there is one operator matrix B on exactly the S-labelled factors whose entries multiply the identity Kronecker delta on the complementary factors. The complement equality condition and both restrictions are explicit. This is precisely A=B tensor I under the canonical regrouping of the ordered factors, rather than a condition that merely permits some matrix entries to vanish. weight is the natural infimum of cardinalities of these supports. All operators have full support available, so this is the minimum supporting cardinality, including the scalar/empty-support case. The conclusion requires both support on the last singleton and exact weight one. The internal prerequisite plan is unchanged; this coordinate unfolding introduces no new prerequisite ID and does not claim use of a compiled LocalOperatorSupport declaration. All finite configuration types, sums implicit in matrix multiplication, and support sets remain symbolic; no exponential configuration enumeration or concrete matrix reduction is used.

Material owner scope clarification from input.request: the result concerns the encoded distance obstruction of the isolated row model. It supplies no microscopic fault-tolerance certificate, circuit-level fault distance, noise-resilience assumption, or assumed correctness of a decoder, and it does not lower the distance of the article's protected thirteen-edge lattice. This is a clarification of the existing owner scope, not an invented defect or a mathematical owner amendment. No amendment request ID was supplied or invented. No rejection reasons were supplied in context.feedback.

EndpointCheck.lean elaborated the exact returned expression as the proposition RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation. The final check used the prescribed shared-slot script, Lean v4.36.0-rc2, -j1, and a 180-second compiler timeout started after slot acquisition; it exited 0. A deprecated import-path warning was the only warning. The proposition-expression axiom audit lists only propext, Classical.choice and Quot.sound. This verifies elaboration of the statement, not a proof of its conclusions; value is therefore null. No new axioms, sorry, native_decide, proof assumptions, or helper obligations were introduced. Existing compiled Mathlib outputs were used without any upstream rebuild. Imports were Mathlib.LinearAlgebra.Matrix.ConjTranspose, Mathlib.Basic.Complex.Basic, Mathlib.Data.Real.Sqrt, Mathlib.GroupTheory.Perm.Fin, Mathlib.Algebra.Group.Subgroup.ZPowers.Basic, Mathlib.Data.List.OfFn, and Mathlib.Order.ConditionallyCompleteLattice.Basic. Mathlib's checked revision is 048fffa1dbcd080d3058fab41d8c188168595c22, licensed Apache-2.0. Actual statement APIs include Equiv.swap, Subgroup.zpowers, Subgroup.mem_top, Subgroup.mem_zpowers, Fintype.ofFinite, Fintype.card, List.ofFn, List.prod, Real.sqrt, Function.update, Fin.last, Matrix.conjTranspose and matrix multiplication. No external Mackey-diagram or physicslib result is required or claimed as a supplier for this endpoint. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation : ∀ (n : Nat),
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
rowFailure H ⟨a, Subgroup.mem_zpowers a⟩
```

Immediate internal dependencies: LocalOperatorSupport.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation.json), [proof](Proofs/RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation.lean), [compilation evidence](evidence/RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation-compile.json).

## FullPrefixMeasurementConcentratesUnknownState: Full group-basis prefix measurement can concentrate the unknown state on one unprotected edge

Main result; compiled and axiom-checked.

### Article

Section 8, unnumbered full-prefix measurement counterexample — exact quotation from the matching article TeX:
“Measuring a full group-basis
prefix can concentrate the unknown state on one unprotected edge.”

Hypotheses/conventions — Definition 2.1, p. 2:
“Compose permutations right to left and set
\[
 G=S_3,\qquad a=(12),\quad b=(23),\quad c=(13),\qquad
 H=\{e,a\},\quad \mathcal R=\{e,b,c\}.
\]
The group $H$ is the Young subgroup for the ordered blocks
$A_1=\{1,2\}$, $A_2=\{3\}$, of shape $(2,1)$.
All group-basis vectors are orthonormal. For $r\in\mathcal R$ define
\[
 J_r:\mathbb C[H]\longrightarrow\mathbb C[G],\quad
 J_r|h\rangle=|hr\rangle,\qquad
 K_r=J_r^\dagger=\sum_{h\in H}|h\rangle\langle hr|.
\]
The outcome is the right coset $Hr$.”

[Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026); Section 8, unnumbered full-prefix measurement counterexample; p. 17; matching TeX english/s3-young-boundary-recovery.tex, line 102. Statements are quoted verbatim in TeX notation; any additional quoted definitions retain their own printed labels and page locators.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=17)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: Section 8, unnumbered full-prefix measurement counterexample, p. 17 of Heralded boundary restriction on a thirteen-edge S_3 quantum code (4 December 2026): https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.pdf#page=17 . Read the exact pinned PDF pages 2 and 17 with PyMuPDF and the matching TeX, english/s3-young-boundary-recovery.tex:100–104. The original PDF and TeX were retrieved read-only from the exact local Git objects; their SHA256 values are 2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1 and f65598b3caf8ce18b37dbb9f7d6e656a5c0569f0d93089ef52939a1b5ed30b18, matching evidence/english-freeze.json. The failed-route paragraph is byte-identical in the current TeX. The current PDF includes a later foundation appendix; the original frozen endpoint remains the source. item.portal is null; no portal substitution applies.

Checked the complete local counterpart of input.defectReport, source/status-and-corrections.md, at observed repository HEAD 5f688461c29d660a5455d981c3423744499f1f6c, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It explicitly retains full-prefix concentration as a counterexample to the project's candidate protocol, and says that loss of redundancy does not by itself prove logical dephasing. It reports no statement defect or missing correction for this exact original result. Also read research/fault-testing/REPORT.md, including its row conventions and full-prefix endpoint at lines 124–136; research/fault-testing/ENGLISH_REVIEW.md; research/formalization-route-notes.md; and source/quantum-foundations-direction.md. REPORT.md has SHA256 09bd6a0d29693f0d46d22226183d515beae96a44df8475eec48e296b44f72d88. Its exact conditional branch, outcome probability, and one-edge bottleneck specify the mathematical meaning of the article sentence. These supporting sources clarify the selected endpoint; they do not replace it with an external literature result. No required source was inaccessible. GitHub URLs were accessed through exact local repository snapshots rather than independently fetched over HTTP.

The proposition covers every positive row length L=n+1, every complete measured prefix x in G^n, and arbitrary coherent logical inputs. G is exactly Equiv.Perm (Fin 3); Mathlib permutation multiplication composes right to left. Equiv.swap 0 1 represents the printed a=(12). C is the actual ordered row configuration basis and holonomy is its ordered product, List.prod (List.ofFn y). V is the report's specified row encoding: amplitude 6^(-n/2) on precisely the rows of product g. It is a concrete encoding, not an arbitrary map assumed to satisfy the desired identity. The full group-basis measurement P x is the projector fixing all first n edge labels to their complete outcome x and leaving the final label unmeasured. product x uses the same order as holonomy. U x is the known, outcome-controlled left multiplication by product x on the final physical edge. B x is the resulting physical branch U x * P x * V, retaining every measured data register. J x inserts a logical group vector on the final edge and fixes the entire prefix to x. This J is a local name for fixed-prefix insertion, distinct from the article's coset maps J_r. All bases use the stipulated orthonormal tensor group-basis convention; matrix rows are output labels and columns are input labels.

The first equality states the full corrected branch endpoint B x = amplitude times J x. Thus the entire unknown state, including all relative phases, resides on one final edge, with the other data edges fixed independently of the input. The second equality states that the branch effect is exactly 6^(-n) times identity. In the adopted Born/Kraus interpretation, every complete prefix has that probability for every normalized logical input. These are operator identities on the full six-dimensional logical space, so arbitrary superpositions and their reference extensions are retained. The uncorrected conditional state is represented by the explicitly defined P x * V; no intermediate prefix-product calculation or other individual proof step is appended as a conclusion. The endpoint concerns the isolated row candidate, not a prefix measurement on the protected thirteen-edge lattice.

T is the explicit physical basis permutation left-multiplying only the final edge by a. All other edge labels remain identical to their input values. R is the corresponding logical left multiplication g mapped to a*g; this local matrix name is distinct from the article's calligraphic set of coset representatives. The final branch equality T * B x = B x * R, together with R not being a scalar multiple of identity, expresses the concrete unprotected single-edge logical-fault conclusion. On each right coset Hr, left multiplication by a swaps r and ar, so this also supplies the report's retained H-qubit flip. It does not depend on a Pauli-only or stochastic noise restriction. The unused b,c, coset Kraus maps and choice of representative set do not enter this full-group-prefix endpoint; no coset is replaced by a quotient group and no translation side is changed. The n=0 case retains the legitimate one-edge row, where the measured prefix is empty. The first-edge and last-edge logical-translation statements for the original row encoding, circuit analyses, re-encoding arguments and universal decoder impossibility discussion are not added as separate endpoints.

Applied input.request's distinctions among ideal coherence, physical implementation, encoded distance and circuit-level fault distance. This result asserts an ideal branch concentration and its resulting local logical-error obstruction. It assumes no noise resilience or decoder correctness, makes no circuit-level fault-tolerance claim, and does not lower the distance of the article's protected lattice. The material owner clarification in source/quantum-foundations-direction.md explicitly adopts finite-dimensional quantum mechanics, tensor composition and the Born/Kraus rule; its SHA256 is 9c5a9d405e19c5655845ea43f214cd641fe4ad63ce412819b8583e1ba7425a5a. The displayed matrix identities are mathematical statements within that adopted model. This clarification does not amend the original mathematical endpoint and is not an article defect. No owner amendment request ID was supplied or invented.

EndpointCheck.lean defines the Prop-valued declaration FullPrefixMeasurementConcentratesUnknownState using exactly the returned expression. Its final check exited 0 without warnings, and its axiom audit lists only propext, Classical.choice and Quot.sound. This validates the statement's elaboration, not a proof of the theorem; value is null. Every Lean check used the prescribed compile-with-slot.sh, shared lock /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, Lean v4.36.0-rc2, -j1, and timeout --kill-after=8s 180s starting after slot acquisition. An initial reserved identifier was renamed and a deprecated import path replaced before the successful check; neither changed the statement. No memory failure, compiler timeout or slot-wait expiry occurred. Specific imports were Mathlib.LinearAlgebra.Matrix.ConjTranspose, Mathlib.Basic.Complex.Basic, Mathlib.Analysis.Real.Sqrt, Mathlib.GroupTheory.Perm.Fin and Mathlib.Data.List.OfFn. The installed Mathlib revision was checked as 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. Actual statement APIs include Equiv.Perm, Equiv.swap, Fin.castSucc, Fin.last, List.prod, List.ofFn, Real.sqrt, Function.update, matrix multiplication and Matrix.conjTranspose. Existing compiled outputs were used without any upstream rebuild. All row configuration domains and implicit matrix sums remain symbolic. This self-contained statement check requires no compiled project proof supplier, and no Mackey-diagram or Physlib result is used or claimed as proof credit. Existing prerequisites and the proof plan are unchanged; no new prerequisite ID, assumed endpoint identity, sorry, new axiom or native_decide was introduced. context.feedback contains no rejection reasons. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem FullPrefixMeasurementConcentratesUnknownState : ∀ (n : Nat),
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap (0 : Fin 3) (1 : Fin 3)
let C := Fin (n + 1) → G
let X := Fin n → G
let rowPrefix : C → X := fun y i => y (Fin.castSucc i)
let holonomy : C → G := fun y => List.prod (List.ofFn y)
let product : X → G := fun x => List.prod (List.ofFn x)
let amplitude : Complex :=
  ((Real.sqrt ((6 : Real) ^ n) : Real) : Complex)⁻¹
let V : Matrix C G Complex := fun y g =>
  if holonomy y = g then amplitude else 0
let P : X → Matrix C C Complex := fun x out inp =>
  if out = inp ∧ rowPrefix inp = x then 1 else 0
let U : X → Matrix C C Complex := fun x out inp =>
  if out = Function.update inp (Fin.last n) (product x * inp (Fin.last n))
  then 1 else 0
let J : X → Matrix C G Complex := fun x y g =>
  if rowPrefix y = x ∧ y (Fin.last n) = g then 1 else 0
let B : X → Matrix C G Complex := fun x => U x * P x * V
let T : Matrix C C Complex := fun out inp =>
  if out = Function.update inp (Fin.last n) (a * inp (Fin.last n))
  then 1 else 0
let R : Matrix G G Complex := fun h g => if h = a * g then 1 else 0
(∀ x : X,
  B x = amplitude • J x ∧
  Matrix.conjTranspose (B x) * B x =
    ((6 : Complex) ^ n)⁻¹ • (1 : Matrix G G Complex) ∧
  T * B x = B x * R) ∧
¬ ∃ c : Complex, R = c • (1 : Matrix G G Complex)
```

Immediate internal dependencies: RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation, FiniteProjectiveMeasurement.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FullPrefixMeasurementConcentratesUnknownState.json), [proof](Proofs/FullPrefixMeasurementConcentratesUnknownState.lean), [compilation evidence](evidence/FullPrefixMeasurementConcentratesUnknownState-compile.json).

## QuantumCodeEncoding: Quantum code as an isometric encoding and its code projector

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Let $\mathcal H_L$ be a finite-dimensional complex inner-product space and let $\mathcal H_P=\bigotimes_{j<n}\mathcal H_j$ be a fixed ordered finite register tensor product with $n\ge1$, supplied by the QC register interface. A **quantum code** is an isometric encoding $V:\mathcal H_L\to\mathcal H_P$. Its **code subspace** is $\mathcal C:=\operatorname{im}V$, its logical dimension is $K:=\dim\mathcal H_L$, and its physical block length is the number $n$ of tensor factors. When each physical factor is a qubit, $\mathcal H_P\cong(\mathbb C^2)^{\otimes n}$; a logical $k$-qubit register has $K=2^k$. Require $K\ge1$.

Using the root library's adjoint convention, the **code projector** is $P:=VV^*\in\operatorname{End}(\mathcal H_P)$. The theorem [[thm-qc-isometric-encoding-projector]] proves $V^*V=I_{\mathcal H_L}$, $P^*=P=P^2$, and $\operatorname{im}P=\mathcal C$, including one-dimensional logical spaces and the full-space code.

[Alphabeta Math, def-qc-quantum-code-isometry-and-code-projector, Definition (complete section, including boundary cases); items/def-qc-quantum-code-isometry-and-code-projector.md at 535124e6a13373f0ec4e1993e2ae5b8f58dbee72.](https://alphabetamath.cc/item/def-qc-quantum-code-isometry-and-code-projector)

### Lean statement

Translation source: portal. Portal source: Alphabeta Math, def-qc-quantum-code-isometry-and-code-projector, Definition, complete section including boundary cases, https://alphabetamath.cc/item/def-qc-quantum-code-isometry-and-code-projector ; items/def-qc-quantum-code-isometry-and-code-projector.md at 535124e6a13373f0ec4e1993e2ae5b8f58dbee72. The selected item has article:null, so the exact statement supplied in item.portal is authoritative; the research article is context, not a replacement source. Only this selected definition, its stated objects, conventions, qubit specializations, and referenced projector properties are translated.

Checked input.defectReport through its complete local counterpart, source/status-and-corrections.md, at repository HEAD 5838db5ec57250a8a710c5373972b48db0d59924 (file SHA256 bea117772d2f65500c17b92d585cbba60a0600ebbf9ae67843f505323837baff). It records no confirmed literature error and no correction to this portal definition. Read the relevant research/formalization-route-notes.md and research/diagram-adjoint-conventions.md, and the code/scope passages of research/construction/ENGLISH_REVIEW.md. Their qualifications about actual code objects, coefficient conjugation, trusted verification and reliable classical control do not amend this definition. Reading limit: this translation uses the complete endpoint quotation supplied in context.json; the live portal page, linked QC register interface and linked projector theorem page were not independently fetched. No unquoted proof or external Lean verification of those pages is claimed. The register's required tensor and metric interface is explicit in the returned type, and all projector proof fields are supplied locally.

The definition is a constructor for the canonical data of a quantum code V. Its input V is an actual complex linear isometry between the supplied finite-dimensional spaces; its returned dependent tuple exposes the actual code subspace, logical dimension, physical block length, code projector, and conditional physical-qubit identification, with proof fields for all asserted equalities and inequalities. The value constructs these fields, rather than merely declaring a type of possible realizations or assuming the projector identities. C is exactly LinearMap.range V.toLinearMap; K is exactly Module.finrank Complex HL; the block length is exactly n, not the Hilbert-space dimension; and P is exactly V composed with its genuine Hilbert adjoint. Proof fields establish V*V=I, P*=P, P composed with P=P, and range P=C. K>=1 and n>=1 are retained, with no K>=2, proper-subspace, or dimension-gap restriction, so one-dimensional logical spaces and full-space codes are included.

The physical register interface consists of arbitrary finite-dimensional complex inner-product factors H indexed by Fin n, the physical inner-product space HP, a linear equivalence register from PiTensorProduct Complex H onto HP, and the tensor product inner-product identity on pure tensors. Fin n retains the ordered wire positions. These are the supplied tensor-register data of the portal statement; HP is not an unrelated space of the same total dimension. Finite dimensionality of HP is derived from the factors and this equivalence using Module.Finite.equiv, rather than added as a separate hypothesis. No dimensions, nonzero-factor hypotheses or chosen computational bases are imposed on the physical factors. The qubitRegister field constructs an actual linear isometry equivalence HP to EuclideanSpace Complex (Fin n -> Fin 2) whenever every factor has complex dimension two. This is the orthonormal product-coordinate model of (C^2) tensor-power n. The last proof field gives K=2^k whenever HL is a logical k-qubit register, represented by a linear isometry equivalence to EuclideanSpace Complex (Fin k -> Fin 2). k=0 is allowed.

The root convention is linear in the first inner-product argument. It is represented by rootInner(x,y)=inner Complex y x, because mathlib's inner is linear in its second argument. registerInner is written with these reversed arguments. The complex-linear Hilbert adjoint is unchanged under this simultaneous convention change, so LinearMap.adjoint gives exactly the root adjoint and includes complex coefficient conjugation. No diagram dual is substituted for a Hilbert adjoint.

Owner conventions from input.request are preserved: this endpoint defines finite-dimensional encoding data and proves its algebraic projector properties; it asserts no microscopic implementation, encoded-distance bound, circuit-level fault distance, noise resilience or decoder correctness. This is a scope clarification already explicit in the supplied owner request, not a defect attributed to the original article and not an owner amendment of the portal definition. No material owner amendment applies, and no amendment request ID was supplied or invented. No new prerequisite IDs or unproved helper obligations are introduced. The declaration name is the internal prerequisite ID QuantumCodeEncoding.

EndpointCheck.lean checks the exact returned type and value as QuantumCodeEncoding, using only the specific existing imports Mathlib.Analysis.InnerProductSpace.Adjoint, Mathlib.Analysis.InnerProductSpace.PiL2, Mathlib.LinearAlgebra.PiTensorProduct.Basis and Mathlib.LinearAlgebra.PiTensorProduct.Finite. The prescribed shared-slot command, with the 180-second compiler timeout after slot acquisition, completed with exit 0 on Lean v4.36.0-rc2. Its axiom audit reports only propext, Classical.choice and Quot.sound. This verifies the complete definition value and its proof fields. Only unused-binder linter warnings were emitted. Existing compiled outputs were used, without rebuilding mathlib or upstream. The installed mathlib commit was checked as 048fffa1dbcd080d3058fab41d8c188168595c22 (Apache-2.0). Actual suppliers include LinearIsometry.adjoint_comp_self', LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, LinearMap.range_self_comp_adjoint, Basis.piTensorProduct, Module.finrank_eq_card_basis, stdOrthonormalBasis and OrthonormalBasis.reindex/ repr. The map-level adjoint API directly realizes the listed MathlibMatrixAdjointProduct obligation without choosing matrix coordinates. No Mackey-diagram or physicslib result is needed for this endpoint. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
def QuantumCodeEncoding : ∀ (n : Nat) (hn : 1 ≤ n)
  (H : Fin n → Type)
  [factorNorm : ∀ j, NormedAddCommGroup (H j)]
  [factorInner : ∀ j, InnerProductSpace Complex (H j)]
  [factorFinite : ∀ j, FiniteDimensional Complex (H j)]
  (HP : Type) [physicalNorm : NormedAddCommGroup HP]
  [physicalInner : InnerProductSpace Complex HP]
  (register : LinearEquiv (RingHom.id Complex) (PiTensorProduct Complex H) HP),
  letI : FiniteDimensional Complex HP := Module.Finite.equiv register
  ∀ (registerInner : ∀ x y : (j : Fin n) → H j,
      inner Complex (register (PiTensorProduct.tprod Complex y))
        (register (PiTensorProduct.tprod Complex x)) =
      Finset.prod Finset.univ (fun j => inner Complex (y j) (x j)))
    (HL : Type) [logicalNorm : NormedAddCommGroup HL]
    [logicalInner : InnerProductSpace Complex HL]
    [logicalFinite : FiniteDimensional Complex HL]
    (hK : 1 ≤ Module.finrank Complex HL)
    (V : LinearIsometry (RingHom.id Complex) HL HP),
    Σ' (codeSubspace : Submodule Complex HP)
      (logicalDimension : Nat) (physicalBlockLength : Nat)
      (codeProjector : LinearMap (RingHom.id Complex) HP HP)
      (qubitRegister : (∀ j : Fin n, Module.finrank Complex (H j) = 2) →
        LinearIsometryEquiv (RingHom.id Complex) HP
          (EuclideanSpace Complex (Fin n → Fin 2))),
      codeSubspace = LinearMap.range V.toLinearMap ∧
      logicalDimension = Module.finrank Complex HL ∧
      1 ≤ logicalDimension ∧
      physicalBlockLength = n ∧
      1 ≤ physicalBlockLength ∧
      codeProjector = LinearMap.comp V.toLinearMap (LinearMap.adjoint V.toLinearMap) ∧
      LinearMap.comp (LinearMap.adjoint V.toLinearMap) V.toLinearMap =
        LinearMap.id (R := Complex) (M := HL) ∧
      LinearMap.adjoint codeProjector = codeProjector ∧
      LinearMap.comp codeProjector codeProjector = codeProjector ∧
      LinearMap.range codeProjector = codeSubspace ∧
      (∀ (k : Nat)
        (logicalQubits : LinearIsometryEquiv (RingHom.id Complex) HL
          (EuclideanSpace Complex (Fin k → Fin 2))),
        logicalDimension = 2 ^ k) := fun n hn H factorNorm factorInner factorFinite HP physicalNorm physicalInner register =>
  letI : FiniteDimensional Complex HP := Module.Finite.equiv register
  fun registerInner HL logicalNorm logicalInner logicalFinite hK V => by
    classical
    let qubitRegister : (∀ j : Fin n, Module.finrank Complex (H j) = 2) →
        LinearIsometryEquiv (RingHom.id Complex) HP
          (EuclideanSpace Complex (Fin n → Fin 2)) := fun hq => by
      let b := Basis.piTensorProduct
        (fun j => (stdOrthonormalBasis Complex (H j)).toBasis)
      have hr : Module.finrank Complex HP = 2 ^ n := by
        rw [← LinearEquiv.finrank_eq register, Module.finrank_eq_card_basis b]
        let e : ((j : Fin n) → Fin (Module.finrank Complex (H j))) ≃
            (Fin n → Fin 2) := Equiv.piCongrRight (fun j => finCongr (hq j))
        rw [Fintype.card_congr e]
        simp
      let e : Fin (Module.finrank Complex HP) ≃ (Fin n → Fin 2) :=
        (finCongr (hr.trans (by simp))).trans (Fintype.equivFin _).symm
      exact ((stdOrthonormalBasis Complex HP).reindex e).repr
    refine ⟨LinearMap.range V.toLinearMap, Module.finrank Complex HL, n,
      LinearMap.comp V.toLinearMap (LinearMap.adjoint V.toLinearMap),
      qubitRegister, rfl, rfl, hK, rfl, hn, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact LinearIsometry.adjoint_comp_self' V
    · simp only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
    · apply LinearMap.ext
      intro x
      change V (LinearMap.adjoint V.toLinearMap
        (V (LinearMap.adjoint V.toLinearMap x))) = _
      have h := LinearMap.congr_fun (LinearIsometry.adjoint_comp_self' V)
        (LinearMap.adjoint V.toLinearMap x)
      change LinearMap.adjoint V.toLinearMap
        (V (LinearMap.adjoint V.toLinearMap x)) = _ at h
      rw [h]
      rfl
    · exact LinearMap.range_self_comp_adjoint V.toLinearMap
    · intro k logicalQubits
      rw [LinearEquiv.finrank_eq logicalQubits.toLinearEquiv]
      simp
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixAdjointProduct (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/QuantumCodeEncoding.json), [proof](Proofs/QuantumCodeEncoding.lean), [compilation evidence](evidence/QuantumCodeEncoding-compile.json).

## LocalOperatorSupport: Support and weight of an operator on a finite register

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Fix an ordered physical register $\mathcal H_P=\bigotimes_{j<n}\mathcal H_j$ with finite-dimensional factors. For $S\subseteq[n]:=\{0,\ldots,n-1\}$, form $\mathcal H_S$ and $\mathcal H_{S^c}$ in the inherited order, and let $\Pi_S:\mathcal H_P\to\mathcal H_S\otimes\mathcal H_{S^c}$ be the declared bijective wire permutation. An operator $E\in\operatorname{End}(\mathcal H_P)$ is **supported in $S$** if there is $E_S\in\operatorname{End}(\mathcal H_S)$ with

$$\Pi_S E\Pi_S^{-1}=E_S\otimes I_{S^c}.$$

Its **weight** is $\operatorname{wt}(E):=\min\{|S|:E\text{ is supported in }S\}$. The minimum exists because the full set $[n]$ supports every operator and $[n]$ has finitely many subsets. Let $\mathcal H_\varnothing=\mathbb C$; scalar identity operators have weight zero. The weight is invariant under reordering the tensor factors by their declared wire permutation ([[lem-qc-local-operator-support-is-permutation-invariant]]).

Here $E_S\otimes I_{S^c}$ is the tensor map of [[def-qc-tensor-map]]. The product factors may have arbitrary finite dimensions; qubits are the special case $\dim\mathcal H_j=2$ for every $j$.

[Alphabeta Math, def-qc-local-operator-support-and-weight, Definition (complete section, including boundary cases); items/def-qc-local-operator-support-and-weight.md at 535124e6a13373f0ec4e1993e2ae5b8f58dbee72.](https://alphabetamath.cc/item/def-qc-local-operator-support-and-weight)

### Lean statement

Translation source: portal. Portal source: Alphabeta Math, def-qc-local-operator-support-and-weight, Definition, complete section including boundary cases, https://alphabetamath.cc/item/def-qc-local-operator-support-and-weight ; items/def-qc-local-operator-support-and-weight.md at 535124e6a13373f0ec4e1993e2ae5b8f58dbee72. The selected item has article:null, so its exact item.portal statement is authoritative. Related research-article passages supply context only. Only this selected definition and its expressly stated existence, boundary-case and permutation properties are translated.

Checked input.defectReport through the complete local source/status-and-corrections.md at repository HEAD 5838db5ec57250a8a710c5373972b48db0d59924; its SHA256 is bea117772d2f65500c17b92d585cbba60a0600ebbf9ae67843f505323837baff. It records no confirmed literature error and no correction to this portal endpoint. Also read research/formalization-route-notes.md and research/diagram-adjoint-conventions.md. The report distinguishes code distance from microscopic implementation, conditional fault detection and unrestricted fault tolerance; these qualifications do not alter operator support or weight. Reading limit: the complete endpoint quotation in context.json was read, but the live portal and its linked tensor-map and permutation-invariance pages were not independently fetched. No unquoted proof or external Lean verification of those pages is claimed.

The constructor accepts arbitrary finite-dimensional complex inner-product factors H indexed by the ordered positions Fin n. No qubit-only, positive-factor-dimension, nontrivial-factor or logical-code hypothesis is added. The source does not explicitly require n>=1 here, so the empty total register is included as well. PiTensorProduct is the algebraic tensor model of the finite-dimensional physical register; support and weight require its linear structure, not an additional choice of metric or computational basis. Subtypes of Fin n retain the inherited positions for selected and complementary factors. The actual canonical split wire equivalence is constructed with Equiv.sumCompl, PiTensorProduct.reindex and PiTensorProduct.tmulEquivDep, rather than assumed to have the required action. Its proof field specifies its action on every pure tensor, fixing precisely the declared bijective wire permutation. LinearEquiv.conj split E is split composed with E composed with split inverse. TensorProduct.map E_S LinearMap.id is exactly the specified tensor map E_S tensor I, without replacing it by an unrelated operator-factorization predicate.

The returned dependent tuple exposes split, emptyRegister, supported and weight as actual constructed objects with proof fields. These objects are indexed by a wire permutation sigma so that both the original register, at Equiv.refl (Fin n), and its reordered registers are available. In the reordered register, site j carries H(sigma inverse j). The constructed wire moves an old site j to sigma j; the support proof field accordingly uses Finset.map sigma.toEmbedding S. Weight invariance concerns conjugation of the actual operator by this actual wire equivalence, including unequal factor dimensions. The stronger support-transport equivalence states the content of the explicitly referenced permutation-invariance lemma and supplies the same weight-invariance assertion.

The emptyRegister field constructs the canonical equivalence from the empty tensor product to Complex, with its pure-tensor value one; this realizes H_empty=Complex by canonical identification. supported is the stated existential operator equality. weight is the natural-number infimum of exactly the set of cardinalities of supporting subsets. Separate proof fields require full-set support for every operator, attainment of that infimum by an actual support, the lower-bound characterization against every supporting subset, and empty support and weight zero for every complex scalar identity, including zero. Thus the infimum's default behavior on an empty set is not substituted for existence of a minimum. Finset (Fin n) represents precisely the finitely many physical subsets. Arbitrary factor dimensions include the stated qubit special case without imposing dimension two. No individual source proof steps are translated.

The declaration name is the internal prerequisite ID LocalOperatorSupport. The value references the internal helper LocalOperatorSupport_properties for the conjunction of proof fields about the actual constructed split, emptyRegister, supported and weight. The complete obligation is written explicitly at its call site as show ... from LocalOperatorSupport_properties n H. It retains every factor hypothesis and includes all equations, full-support existence, minimum attainment, scalar boundary behavior and genuine permutation transport. This helper is to be supplied in Step 4 as an internal proof decomposition, not a new planned prerequisite ID. No helper hypothesis is added to the returned type, no asserted property is replaced by a bare proposition or a space of hypothetical realizations, and no new prerequisite is requested.

Owner conventions in input.request are preserved: this definition concerns operator support and encoded operator weight; it makes no claim about a local-operation implementation, circuit-level fault distance, noise resilience or decoder correctness. This is a material scope clarification from the existing owner request, not a defect attributed to the original article. No owner amendment of the mathematical statement applies, and no amendment request ID was supplied or invented.

EndpointCheck.lean successfully elaborated the exact returned type and constructor under the name LocalOperatorSupport through the required shared compilation slot, using the 180-second compiler timeout after slot acquisition, Lean v4.36.0-rc2 and existing compiled imports Mathlib.Analysis.InnerProductSpace.PiL2, Mathlib.LinearAlgebra.PiTensorProduct.Finite and Mathlib.Order.ConditionallyCompleteLattice.Basic. The check represented LocalOperatorSupport_properties by a section variable with its entire exact obligation, without declaring an axiom. This verifies expression compatibility conditional on that explicitly pending helper; it does not establish the helper or claim completed proof-field verification. The compiler exited 0 with only unused-binder warnings; there was no memory failure, timeout or slot-wait expiry. No upstream or Mathlib rebuild was performed. The installed Mathlib revision is 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. TensorProduct.map is the coordinate-free realization of the tensor-map interface relevant to the registered MathlibMatrixKroneckerComposition supplier; no matrix-composition theorem, Mackey-diagram theorem, physicslib result or QuantumCodeEncoding theorem is claimed as used by this definition. The selected dependency plan is unchanged. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
def LocalOperatorSupport : ∀ (n : Nat) (H : Fin n → Type)
  [factorNorm : ∀ j, NormedAddCommGroup (H j)]
  [factorInner : ∀ j, InnerProductSpace Complex (H j)]
  [factorFinite : ∀ j, FiniteDimensional Complex (H j)],
let factors := fun (σ : Equiv.Perm (Fin n)) (j : Fin n) => H (σ.symm j)
let physical := fun σ : Equiv.Perm (Fin n) => PiTensorProduct Complex (factors σ)
let selected := fun (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) =>
  PiTensorProduct Complex (fun j : {j : Fin n // j ∈ S} => factors σ j.val)
let complement := fun (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) =>
  PiTensorProduct Complex (fun j : {j : Fin n // j ∉ S} => factors σ j.val)
let wire : (σ : Equiv.Perm (Fin n)) →
    LinearEquiv (RingHom.id Complex) (physical (Equiv.refl (Fin n))) (physical σ) :=
  fun σ => PiTensorProduct.reindex Complex H σ
Σ' (split : (σ : Equiv.Perm (Fin n)) → (S : Finset (Fin n)) →
      LinearEquiv (RingHom.id Complex) (physical σ)
        (TensorProduct Complex (selected σ S) (complement σ S)))
   (emptyRegister : (σ : Equiv.Perm (Fin n)) →
      LinearEquiv (RingHom.id Complex) (selected σ ∅) Complex)
   (supported : (σ : Equiv.Perm (Fin n)) → Finset (Fin n) →
      Module.End Complex (physical σ) → Prop)
   (weight : (σ : Equiv.Perm (Fin n)) → Module.End Complex (physical σ) → Nat),
(∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (x : (j : Fin n) → factors σ j),
  split σ S (PiTensorProduct.tprod Complex x) =
    TensorProduct.tmul Complex
      (PiTensorProduct.tprod Complex (fun j : {j : Fin n // j ∈ S} => x j.val))
      (PiTensorProduct.tprod Complex (fun j : {j : Fin n // j ∉ S} => x j.val))) ∧
(∀ (σ : Equiv.Perm (Fin n))
    (x : (j : {j : Fin n // j ∈ (∅ : Finset (Fin n))}) → factors σ j.val),
  emptyRegister σ (PiTensorProduct.tprod Complex x) = (1 : Complex)) ∧
(∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (E : Module.End Complex (physical σ)),
  supported σ S E ↔ ∃ E_S : Module.End Complex (selected σ S),
    LinearEquiv.conj (split σ S) E =
      TensorProduct.map E_S (LinearMap.id (R := Complex) (M := complement σ S))) ∧
(∀ (σ : Equiv.Perm (Fin n)) (E : Module.End Complex (physical σ)),
  weight σ E = sInf {k : Nat | ∃ S : Finset (Fin n),
    supported σ S E ∧ S.card = k}) ∧
(∀ (σ : Equiv.Perm (Fin n)) (E : Module.End Complex (physical σ)),
  supported σ Finset.univ E) ∧
(∀ (σ : Equiv.Perm (Fin n)) (E : Module.End Complex (physical σ)),
  ∃ S : Finset (Fin n), supported σ S E ∧ weight σ E = S.card) ∧
(∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (E : Module.End Complex (physical σ)),
  supported σ S E → weight σ E ≤ S.card) ∧
(∀ (σ : Equiv.Perm (Fin n)) (c : Complex),
  supported σ ∅ (c • LinearMap.id (R := Complex) (M := physical σ)) ∧
  weight σ (c • LinearMap.id (R := Complex) (M := physical σ)) = 0) ∧
(∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (E : Module.End Complex (physical (Equiv.refl (Fin n)))),
  supported (Equiv.refl (Fin n)) S E ↔
    supported σ (Finset.map (Equiv.toEmbedding σ) S) (LinearEquiv.conj (wire σ) E)) ∧
(∀ (σ : Equiv.Perm (Fin n))
    (E : Module.End Complex (physical (Equiv.refl (Fin n)))),
  weight σ (LinearEquiv.conj (wire σ) E) = weight (Equiv.refl (Fin n)) E) := fun n H factorNorm factorInner factorFinite => by
  classical
  let factors := fun (σ : Equiv.Perm (Fin n)) (j : Fin n) => H (σ.symm j)
  let physical := fun σ : Equiv.Perm (Fin n) => PiTensorProduct Complex (factors σ)
  let selected := fun (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) =>
    PiTensorProduct Complex (fun j : {j : Fin n // j ∈ S} => factors σ j.val)
  let complement := fun (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) =>
    PiTensorProduct Complex (fun j : {j : Fin n // j ∉ S} => factors σ j.val)
  let wire : (σ : Equiv.Perm (Fin n)) →
      LinearEquiv (RingHom.id Complex) (physical (Equiv.refl (Fin n))) (physical σ) :=
    fun σ => PiTensorProduct.reindex Complex H σ
  let split : (σ : Equiv.Perm (Fin n)) → (S : Finset (Fin n)) →
      LinearEquiv (RingHom.id Complex) (physical σ)
        (TensorProduct Complex (selected σ S) (complement σ S)) :=
    fun σ S =>
      let e := Equiv.sumCompl (fun j : Fin n => j ∈ S)
      LinearEquiv.trans
        (PiTensorProduct.reindex Complex (factors σ) (Equiv.symm e))
        (LinearEquiv.symm
          (PiTensorProduct.tmulEquivDep Complex (fun j => factors σ (e j))))
  let emptyRegister : (σ : Equiv.Perm (Fin n)) →
      LinearEquiv (RingHom.id Complex) (selected σ ∅) Complex :=
    fun σ => by
      letI : IsEmpty {j : Fin n // j ∈ (∅ : Finset (Fin n))} :=
        ⟨fun j => Finset.notMem_empty j.val j.property⟩
      exact PiTensorProduct.isEmptyEquiv {j : Fin n // j ∈ (∅ : Finset (Fin n))}
  let supported : (σ : Equiv.Perm (Fin n)) → Finset (Fin n) →
      Module.End Complex (physical σ) → Prop :=
    fun σ S E => ∃ E_S : Module.End Complex (selected σ S),
      LinearEquiv.conj (split σ S) E =
        TensorProduct.map E_S (LinearMap.id (R := Complex) (M := complement σ S))
  let weight : (σ : Equiv.Perm (Fin n)) → Module.End Complex (physical σ) → Nat :=
    fun σ E => sInf {k : Nat | ∃ S : Finset (Fin n), supported σ S E ∧ S.card = k}
  exact ⟨split, emptyRegister, supported, weight,
    (show
      (∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
          (x : (j : Fin n) → factors σ j),
        split σ S (PiTensorProduct.tprod Complex x) =
          TensorProduct.tmul Complex
            (PiTensorProduct.tprod Complex (fun j : {j : Fin n // j ∈ S} => x j.val))
            (PiTensorProduct.tprod Complex (fun j : {j : Fin n // j ∉ S} => x j.val))) ∧
      (∀ (σ : Equiv.Perm (Fin n))
          (x : (j : {j : Fin n // j ∈ (∅ : Finset (Fin n))}) → factors σ j.val),
        emptyRegister σ (PiTensorProduct.tprod Complex x) = (1 : Complex)) ∧
      (∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
          (E : Module.End Complex (physical σ)),
        supported σ S E ↔ ∃ E_S : Module.End Complex (selected σ S),
          LinearEquiv.conj (split σ S) E =
            TensorProduct.map E_S (LinearMap.id (R := Complex) (M := complement σ S))) ∧
      (∀ (σ : Equiv.Perm (Fin n)) (E : Module.End Complex (physical σ)),
        weight σ E = sInf {k : Nat | ∃ S : Finset (Fin n),
          supported σ S E ∧ S.card = k}) ∧
      (∀ (σ : Equiv.Perm (Fin n)) (E : Module.End Complex (physical σ)),
        supported σ Finset.univ E) ∧
      (∀ (σ : Equiv.Perm (Fin n)) (E : Module.End Complex (physical σ)),
        ∃ S : Finset (Fin n), supported σ S E ∧ weight σ E = S.card) ∧
      (∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
          (E : Module.End Complex (physical σ)),
        supported σ S E → weight σ E ≤ S.card) ∧
      (∀ (σ : Equiv.Perm (Fin n)) (c : Complex),
        supported σ ∅ (c • LinearMap.id (R := Complex) (M := physical σ)) ∧
        weight σ (c • LinearMap.id (R := Complex) (M := physical σ)) = 0) ∧
      (∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
          (E : Module.End Complex (physical (Equiv.refl (Fin n)))),
        supported (Equiv.refl (Fin n)) S E ↔
          supported σ (Finset.map (Equiv.toEmbedding σ) S) (LinearEquiv.conj (wire σ) E)) ∧
      (∀ (σ : Equiv.Perm (Fin n))
          (E : Module.End Complex (physical (Equiv.refl (Fin n)))),
        weight σ (LinearEquiv.conj (wire σ) E) = weight (Equiv.refl (Fin n)) E)
    from LocalOperatorSupport_properties n H)⟩
```

Immediate internal dependencies: QuantumCodeEncoding.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixKroneckerComposition (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/LocalOperatorSupport.json), [proof](Proofs/LocalOperatorSupport.lean), [compilation evidence](evidence/LocalOperatorSupport-compile.json).

## QuantumCodeDistance: Detectable operators and distance of a finite-register quantum code

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Let $V:\mathcal H_L\to\mathcal H_P$ be an isometric encoding into a fixed ordered $n$-factor register with $n\ge1$, $K:=\dim\mathcal H_L\ge1$, and code projector $P=VV^*$. An operator $E\in\operatorname{End}(\mathcal H_P)$ is **detectable by the code** if there is a scalar $\lambda_E\in\mathbb C$ such that

$$PEP=\lambda_E P.$$

When $K\ge2$, define the **quantum distance** by

$$d:=\min\{\operatorname{wt}(E):E\in\operatorname{End}(\mathcal H_P),\ PEP\notin\mathbb C P\},$$

where $\mathbb C P:=\{\lambda P:\lambda\in\mathbb C\}$.

When $K=1$, set $d:=n+1$ by convention; the non-detectable set is empty in that case, as proved in [[lem-qc-detectability-is-linear-and-encoding-invariant]]. The same theorem proves that the minimum for $K\ge2$ exists, the condition is linear in $E$, and changing $V$ to $VU$ for a logical unitary $U$ leaves $d$ unchanged.

This definition distinguishes detection from recovery: no recovery map or correction criterion is asserted here. In particular the distance theorem on this page only proves detection below $d$; correction maps are deferred to QC19.

[Alphabeta Math, def-qc-quantum-code-distance-and-error-detection, Definition (complete section, including boundary cases); items/def-qc-quantum-code-distance-and-error-detection.md at 535124e6a13373f0ec4e1993e2ae5b8f58dbee72.](https://alphabetamath.cc/item/def-qc-quantum-code-distance-and-error-detection)

### Lean statement

Translation source: portal. Portal source: Alphabeta Math, def-qc-quantum-code-distance-and-error-detection, Definition (complete section, including boundary cases), https://alphabetamath.cc/item/def-qc-quantum-code-distance-and-error-detection ; items/def-qc-quantum-code-distance-and-error-detection.md at 535124e6a13373f0ec4e1993e2ae5b8f58dbee72. The selected item has article:null, so the exact statement in item.portal is authoritative. Related research-article passages provide context only. This translates the selected definition, its conventions and the properties expressly asserted in that statement, without translating individual proof steps.

Checked input.defectReport through the complete local source/status-and-corrections.md at repository HEAD 5838db5ec57250a8a710c5373972b48db0d59924, file SHA256 bea117772d2f65500c17b92d585cbba60a0600ebbf9ae67843f505323837baff. It records no confirmed literature error and no correction to this portal endpoint. Read research/formalization-route-notes.md and research/diagram-adjoint-conventions.md as relevant context. Their qualifications distinguish encoded distance, microscopic implementation and conditional fault detection; the adjoint note requires actual Hilbert adjoints with complex conjugation. No diagram dual is substituted for LinearMap.adjoint here. Reading limit: the complete selected portal quotation supplied in context.json was read, but the live portal and linked detectability theorem were not independently fetched. No unquoted theorem statement, proof or external Lean verification of those pages is claimed.

All hypotheses are retained: n>=1; the fixed ordered physical tensor register with arbitrary finite-dimensional complex inner-product factors indexed by Fin n; the actual tensor-register identification and product inner-product compatibility; the finite-dimensional complex logical inner-product space with K=Module.finrank Complex HL>=1; and the actual isometric encoding V. Finite dimensionality of HP is derived from the register equivalence, as in QuantumCodeEncoding. No assumption K>=2, proper code subspace, nonzero complement, qubit-only register or preexisting recovery map is added. The finite-register and encoding interfaces agree with the registered QuantumCodeEncoding translation. The canonical projector is constructed directly as V composed with its genuine Hilbert adjoint, exactly the formula in that prerequisite; this endpoint does not depend on a new projector theorem. The root first-argument-linear convention is represented by reversing Mathlib inner's arguments in registerInner, as in that translation; this leaves the Hilbert adjoint unchanged.

LocalOperatorSupport is referenced by its internal prerequisite ID and exact registered interface. Its actual weight component is used on the original ordered register, at Equiv.refl (Fin n). An operator on HP is transported to that register by LinearEquiv.conj register.symm, which is register inverse composed with E composed with register. Thus weight is the registered minimum supporting-subset cardinality of the actual physical operator, rather than an arbitrary function or a basis-support count. This retains empty-support scalar operators and arbitrary factor dimensions. No new prerequisite IDs are introduced, and the selected dependency plan is unchanged.

The value constructs a dependent tuple exposing the actual code projector P, actual detectable predicate and actual natural-number distance. Detectability is exactly the existence of a complex scalar c with P composed with E composed with P = c times P, which is precisely membership of PEP in the scalar multiples of P. distanceFor uses n+1 when K=1 and otherwise the natural-number infimum of exactly the weights of nondetectable physical endomorphisms. Its proof fields require every operator to be detectable when K=1, with distance n+1; when K>=2 they require an actual nondetectable witness attaining distance and require distance to be at most every nondetectable weight. Consequently the default infimum of an empty set cannot replace the asserted minimum-existence property. Separate proof fields give zero detectability, closure under addition and complex scalar multiplication, and detection of every operator of weight below distance. No recovery criterion or correction map is asserted.

Logical-unitary invariance is stated using every LinearIsometryEquiv Complex HL HL and the actual composed encoding VU, represented by LinearIsometry.comp V U.toLinearIsometry. The same projectorFor, detectableFor, distanceFor and fixed physical weight are used for that composed encoding. The proof field requires both identical detectability for each physical operator and equal distance. It does not identify a unitary basis change with an unrelated code or change the physical tensor factors.

The declaration name is QuantumCodeDistance, the selected internal ID. The value calls the internal helper QuantumCodeDistance_properties to supply the conjunction of proof fields for the actual locally constructed P, detectable and distance. Its complete obligation is written at the call site as show ... from QuantumCodeDistance_properties n hn H HP register registerInner HL hK V. The helper retains all original hypotheses and definitions, including the registered support weight, rank-one convention, minimum attainment and actual logical-unitary composition. It is a local proof decomposition to be supplied in Step 4, not a new planned prerequisite. The returned type has no extra helper or correctness hypothesis, and no required property is replaced by a bare proposition or a type of hypothetical realizations. context.feedback is empty, so no rejection reasons were supplied.

Material owner clarification from input.request: this endpoint defines encoded operator distance and detection. It asserts no microscopic local-operation implementation, circuit-level fault distance, noise resilience or correctness of an implemented decoder. That clarification preserves the owner's explicit distinctions and is not a defect attributed to the original article. No owner amendment of this portal statement applies; no owner amendment request ID was supplied or invented.

EndpointCheck.lean successfully elaborated the exact returned type and value under the name QuantumCodeDistance. The check used the exact registered LocalOperatorSupport type as a section variable, since its compiled project declaration was not present on the supplied path, and locally reproduced the exact registered QuantumCodeEncoding type and value for the interface check. QuantumCodeDistance_properties was also represented by a section variable with its entire exact obligation. No axiom declaration or sorry was introduced. This checks expression compatibility conditional on the registered support definition and explicitly pending helper; it does not prove that helper or claim completed verification of the distance properties. The prescribed shared-slot compiler command used Lean v4.36.0-rc2, -j1 and a 180-second timeout beginning after slot acquisition; it exited 0 with only unused-binder warnings. No memory failure, timeout or slot-wait expiry occurred. Imports were limited to the existing compiled Mathlib.Analysis.InnerProductSpace.Adjoint, Mathlib.Analysis.InnerProductSpace.PiL2, Mathlib.LinearAlgebra.PiTensorProduct.Basis, Mathlib.LinearAlgebra.PiTensorProduct.Finite and Mathlib.Order.ConditionallyCompleteLattice.Basic modules. No upstream rebuild was performed. Installed Mathlib revision 048fffa1dbcd080d3058fab41d8c188168595c22 and its Apache-2.0 license were checked. Actual APIs include LinearMap.adjoint, LinearMap.comp, LinearEquiv.conj, Module.Finite.equiv, Module.finrank, sInf and LinearIsometry.comp. No Mackey-diagram, physicslib or unverified external Lean distance theorem is claimed as a supplier. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
def QuantumCodeDistance : ∀ (n : Nat) (hn : 1 ≤ n) (H : Fin n → Type)
  [factorNorm : ∀ j, NormedAddCommGroup (H j)]
  [factorInner : ∀ j, InnerProductSpace Complex (H j)]
  [factorFinite : ∀ j, FiniteDimensional Complex (H j)]
  (HP : Type) [physicalNorm : NormedAddCommGroup HP]
  [physicalInner : InnerProductSpace Complex HP]
  (register : LinearEquiv (RingHom.id Complex) (PiTensorProduct Complex H) HP),
letI : FiniteDimensional Complex HP := Module.Finite.equiv register
∀ (registerInner : ∀ x y : (j : Fin n) → H j,
    inner Complex (register (PiTensorProduct.tprod Complex y))
      (register (PiTensorProduct.tprod Complex x)) =
    Finset.prod Finset.univ (fun j => inner Complex (y j) (x j)))
  (HL : Type) [logicalNorm : NormedAddCommGroup HL]
  [logicalInner : InnerProductSpace Complex HL]
  [logicalFinite : FiniteDimensional Complex HL]
  (hK : 1 ≤ Module.finrank Complex HL)
  (V : LinearIsometry (RingHom.id Complex) HL HP),
let supportData := LocalOperatorSupport n H
let weight : Module.End Complex HP → Nat := fun E =>
  supportData.2.2.2.1 (Equiv.refl (Fin n))
    (LinearEquiv.conj (LinearEquiv.symm register) E)
let projectorFor := fun W : LinearIsometry (RingHom.id Complex) HL HP =>
  LinearMap.comp W.toLinearMap (LinearMap.adjoint W.toLinearMap)
let detectableFor := fun (W : LinearIsometry (RingHom.id Complex) HL HP)
    (E : Module.End Complex HP) =>
  ∃ c : Complex,
    LinearMap.comp (projectorFor W) (LinearMap.comp E (projectorFor W)) =
      c • projectorFor W
let distanceFor := fun W : LinearIsometry (RingHom.id Complex) HL HP =>
  if Module.finrank Complex HL = 1 then n + 1
  else sInf {k : Nat | ∃ E : Module.End Complex HP,
    weight E = k ∧ ¬ detectableFor W E}
Σ' (P : Module.End Complex HP)
   (detectable : Module.End Complex HP → Prop) (distance : Nat),
P = projectorFor V ∧
(∀ E : Module.End Complex HP,
  detectable E ↔ ∃ c : Complex,
    LinearMap.comp P (LinearMap.comp E P) = c • P) ∧
distance = distanceFor V ∧
(Module.finrank Complex HL = 1 →
  (∀ E : Module.End Complex HP, detectable E) ∧ distance = n + 1) ∧
(2 ≤ Module.finrank Complex HL →
  (∃ E : Module.End Complex HP, ¬ detectable E ∧ distance = weight E) ∧
  (∀ E : Module.End Complex HP, ¬ detectable E → distance ≤ weight E)) ∧
detectable 0 ∧
(∀ E F : Module.End Complex HP,
  detectable E → detectable F → detectable (E + F)) ∧
(∀ (c : Complex) (E : Module.End Complex HP),
  detectable E → detectable (c • E)) ∧
(∀ E : Module.End Complex HP, weight E < distance → detectable E) ∧
(∀ U : LinearIsometryEquiv (RingHom.id Complex) HL HL,
  (∀ E : Module.End Complex HP,
    detectable E ↔ detectableFor (LinearIsometry.comp V U.toLinearIsometry) E) ∧
  distanceFor (LinearIsometry.comp V U.toLinearIsometry) = distance) := fun n hn H factorNorm factorInner factorFinite HP physicalNorm physicalInner register =>
  letI : FiniteDimensional Complex HP := Module.Finite.equiv register
  fun registerInner HL logicalNorm logicalInner logicalFinite hK V => by
    classical
    let supportData := LocalOperatorSupport n H
    let weight : Module.End Complex HP → Nat := fun E =>
      supportData.2.2.2.1 (Equiv.refl (Fin n))
        (LinearEquiv.conj (LinearEquiv.symm register) E)
    let projectorFor := fun W : LinearIsometry (RingHom.id Complex) HL HP =>
      LinearMap.comp W.toLinearMap (LinearMap.adjoint W.toLinearMap)
    let detectableFor := fun (W : LinearIsometry (RingHom.id Complex) HL HP)
        (E : Module.End Complex HP) =>
      ∃ c : Complex,
        LinearMap.comp (projectorFor W) (LinearMap.comp E (projectorFor W)) =
          c • projectorFor W
    let distanceFor := fun W : LinearIsometry (RingHom.id Complex) HL HP =>
      if Module.finrank Complex HL = 1 then n + 1
      else sInf {k : Nat | ∃ E : Module.End Complex HP,
        weight E = k ∧ ¬ detectableFor W E}
    let P : Module.End Complex HP := projectorFor V
    let detectable : Module.End Complex HP → Prop := detectableFor V
    let distance : Nat := distanceFor V
    exact ⟨P, detectable, distance,
      (show
        P = projectorFor V ∧
        (∀ E : Module.End Complex HP,
          detectable E ↔ ∃ c : Complex,
            LinearMap.comp P (LinearMap.comp E P) = c • P) ∧
        distance = distanceFor V ∧
        (Module.finrank Complex HL = 1 →
          (∀ E : Module.End Complex HP, detectable E) ∧ distance = n + 1) ∧
        (2 ≤ Module.finrank Complex HL →
          (∃ E : Module.End Complex HP, ¬ detectable E ∧ distance = weight E) ∧
          (∀ E : Module.End Complex HP, ¬ detectable E → distance ≤ weight E)) ∧
        detectable 0 ∧
        (∀ E F : Module.End Complex HP,
          detectable E → detectable F → detectable (E + F)) ∧
        (∀ (c : Complex) (E : Module.End Complex HP),
          detectable E → detectable (c • E)) ∧
        (∀ E : Module.End Complex HP, weight E < distance → detectable E) ∧
        (∀ U : LinearIsometryEquiv (RingHom.id Complex) HL HL,
          (∀ E : Module.End Complex HP,
            detectable E ↔ detectableFor (LinearIsometry.comp V U.toLinearIsometry) E) ∧
          distanceFor (LinearIsometry.comp V U.toLinearIsometry) = distance)
      from QuantumCodeDistance_properties n hn H HP register registerInner HL hK V)⟩
```

Immediate internal dependencies: QuantumCodeEncoding, LocalOperatorSupport.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/QuantumCodeDistance.json), [proof](Proofs/QuantumCodeDistance.lean), [compilation evidence](evidence/QuantumCodeDistance-compile.json).

## FiniteKrausRepresentation: Finite Kraus representation

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Let $H$ and $K$ be finite-dimensional (have finite bases by [[def-dimension]])
complex inner-product spaces ([[def-real-and-complex-inner-product-space]]),
with the root convention that
each inner product is linear in its first argument. Write $\mathcal L(H)$ for
the complex-linear endomorphisms of $H$ and $\mathcal L(H,K)$ for the
complex-linear maps from $H$ to $K$ ([[def-linear-map]]). A **finite Kraus
representation** of a complex-linear map
$\Phi:\mathcal L(H)\to\mathcal L(K)$ is a finite family
$(K_a)_{a\in A}\subseteq\mathcal L(H,K)$ such that

$$\Phi(X)=\sum_{a\in A}K_a X K_a^\dagger\qquad\text{for every }X\in\mathcal L(H),$$

where $K_a^\dagger:K\to H$ is the adjoint
([[def-adjoint-of-a-linear-map-between-inner-product-spaces]]), which exists
uniquely in finite dimensions ([[thm-adjoint-exists-and-is-unique-in-finite-dimension]]).
The composition $K_a\circ X\circ K_a^\dagger$ maps $K$ to $K$, so the sum
defines an output endomorphism for each input endomorphism $X$. The index set
$A$ may be empty; its sum is then the zero map. Zero operators are allowed in
a nonempty family.

[Alphabeta Math, def-qc-kraus-representation, Definition (complete section, including boundary cases); items/def-qc-kraus-representation.md at 535124e6a13373f0ec4e1993e2ae5b8f58dbee72.](https://alphabetamath.cc/item/def-qc-kraus-representation)

### Lean statement

Translation source: portal. Portal source: Alphabeta Math, def-qc-kraus-representation, Definition (complete section, including boundary cases), https://alphabetamath.cc/item/def-qc-kraus-representation ; items/def-qc-kraus-representation.md at 535124e6a13373f0ec4e1993e2ae5b8f58dbee72. The selected item has article: null, so its exact item.portal.statement in context.json is the authoritative source. Related article passages provide context only. The live portal and historical portal Markdown were not independently fetched; the supplied portal statement was read in full.

Checked input.defectReport through its complete local repository counterpart source/status-and-corrections.md at repository HEAD 5838db5ec57250a8a710c5373972b48db0d59924 (file SHA256 bea117772d2f65500c17b92d585cbba60a0600ebbf9ae67843f505323837baff). It reports no confirmed literature error and no correction to this definition. Its adjoint warning concerns translation side, boundary identification and conjugation in diagram comparisons; it does not change this abstract Kraus definition. No original-article defect is inferred. No material owner amendment applies and no owner request ID was supplied. The scope conventions of input.request are preserved: this is an abstract finite-dimensional operator definition, with no claim of noise resilience, decoder correctness, microscopic implementation or circuit fault tolerance.

H and K are arbitrary finite-dimensional complex inner-product spaces, with no nonzero-space assumption. NormedAddCommGroup and InnerProductSpace encode the canonical induced norm; finite dimension supplies completeness for LinearMap.adjoint without an added completeness hypothesis. For the portal's first-argument-linear convention use inner_portal(x,y) = inner Complex y x. The compiled convention checks establish linearity in that first argument and inner_portal(T x,y) = inner_portal(x,LinearMap.adjoint T y), so reversing Mathlib's inner-product arguments preserves precisely the required adjoint. This is a representation of the stated convention, not a source amendment.

For every finite index type A and every complex-linear superoperator Phi, the value defines the subtype of actual families kraus : A -> (H ->_Complex K), carrying a proof field for Phi X = sum_a kraus(a) composed with X composed with its adjoint for every endomorphism X. It defines representations, not the proposition that a representation exists. LinearMap.comp has exactly the required K -> K output type, and equality is equality of endomorphisms. Fintype permits an empty index type; no nonemptiness, normalization, trace-preservation or extra operator hypothesis is introduced. Empty and all-zero families were checked to represent the zero superoperator, including all-zero families on arbitrary finite nonempty index types. There are no prerequisite IDs, new helper obligations or translated proof steps.

EndpointCheck.lean elaborated this exact type and value under the internal declaration name FiniteKrausRepresentation, importing only Mathlib.Analysis.InnerProductSpace.Adjoint. The final prescribed shared-slot Lean v4.36.0-rc2 check exited 0; its 180-second compiler timeout began after slot acquisition. It also checked the convention correspondence and both boundary cases. The declaration's recursive axioms are propext, Classical.choice and Quot.sound only. Existing compiled outputs were used without rebuilding upstream. Actual supplier use is Mathlib's LinearMap.adjoint, LinearMap.comp and Finset.sum; convention checks use inner_smul_right and LinearMap.adjoint_inner_left. Mathlib pin 048fffa1dbcd080d3058fab41d8c188168595c22 is Apache-2.0. The listed external Matrix.conjTranspose_mul is unnecessary for this coordinate-free definition and was not used; no Mackey-diagram result is needed. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
def FiniteKrausRepresentation : ∀ (H K : Type)
      [NormedAddCommGroup H] [InnerProductSpace Complex H]
      [FiniteDimensional Complex H]
      [NormedAddCommGroup K] [InnerProductSpace Complex K]
      [FiniteDimensional Complex K]
      (A : Type) [Fintype A]
      (_Φ : (H →ₗ[Complex] H) →ₗ[Complex] (K →ₗ[Complex] K)), Type := fun H K _ _ _ _ _ _ A _ Φ =>
    { kraus : A → (H →ₗ[Complex] K) //
      ∀ X : H →ₗ[Complex] H,
        Φ X = Finset.sum Finset.univ (fun a : A =>
          LinearMap.comp (LinearMap.comp (kraus a) X)
            (LinearMap.adjoint (kraus a))) }
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixAdjointProduct (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FiniteKrausRepresentation.json), [proof](Proofs/FiniteKrausRepresentation.lean), [compilation evidence](evidence/FiniteKrausRepresentation-compile.json).

## KnillLaflammeSyndromeRecovery: An explicit syndrome recovery corrects a Knill–Laflamme error family

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Let $V:H_L\to H_P$ be an isometry with $H_L\ne\{0\}$ and $P=VV^*$.
Let $\mathcal N(X)=\sum_{a=1}^m E_aXE_a^*$ be a finite Kraus
representation of a channel from $\mathcal B(H_P)$ to
$\mathcal B(H_O)$. If
$PE_a^*E_bP=C_{ab}P$ for all $a,b$, then there is a finite Kraus recovery
channel $\mathcal R:\mathcal B(H_O)\to\mathcal B(H_L)$ satisfying
$\mathcal R\circ\mathcal N\circ\operatorname{Ad}_V
=\operatorname{id}_{\mathcal B(H_L)}$. It is obtained by diagonalizing $C$,
decoding each nonzero orthogonal error range, and sending the orthogonal
complement to a fixed logical state. For this recovery and every
$X\in\mathcal B(H_L)$, the off-diagonal error action is
$\mathcal R(E_aVX V^*E_b^*)=C_{ba}X$.

Facts & Assumptions (exact scope quotation):
**Given:** The finite-dimensional code isometry, the finite Kraus channel,
and the displayed scalar-compression condition.

[Alphabeta Math, thm-qc-knill-laflamme-explicit-recovery, Statement (complete section, including boundary cases); items/thm-qc-knill-laflamme-explicit-recovery.md at 535124e6a13373f0ec4e1993e2ae5b8f58dbee72.](https://alphabetamath.cc/item/thm-qc-knill-laflamme-explicit-recovery)

### Lean statement

Translation source: portal. Portal source: Alphabeta Math, thm-qc-knill-laflamme-explicit-recovery, Statement (complete section, including boundary cases), https://alphabetamath.cc/item/thm-qc-knill-laflamme-explicit-recovery ; items/thm-qc-knill-laflamme-explicit-recovery.md at 535124e6a13373f0ec4e1993e2ae5b8f58dbee72. The selected item has article:null. Accordingly the exact item.portal.statement supplied in context.json, including its Facts & Assumptions quotation, is authoritative. Related article passages provide context only. Reading limit: the complete supplied portal statement was read, but the live portal page and historical portal Markdown were not independently fetched; no unquoted portal proof or external Lean proof is claimed.

Checked input.defectReport through its complete local counterpart source/status-and-corrections.md at repository HEAD 5838db5ec57250a8a710c5373972b48db0d59924, SHA256 bea117772d2f65500c17b92d585cbba60a0600ebbf9ae67843f505323837baff. It records no confirmed literature error and no correction to this portal endpoint. Also read research/formalization-route-notes.md, research/diagram-adjoint-conventions.md and the relevant research/construction/ENGLISH_REVIEW.md passages. The route notes explicitly distinguish the English portal recovery theorem from an already compiled Lean supplier. The diagram adjoint qualification and the construction review's gate-count clarification do not amend this abstract recovery statement. No defect in the original article is inferred.

HL, HP and HO are arbitrary finite-dimensional complex inner-product spaces, representing their full operator algebras by complex-linear endomorphisms. Nontrivial HL is exactly the stated nonzero logical-space assumption; neither HP nor HO is assumed to be a particular register or code dimension. V is an actual complex-linear isometry, v its underlying map, and P is exactly v composed with its genuine Hilbert adjoint. The QuantumCodeEncoding prerequisite already supplies these encoding conventions; its additional physical tensor-register and qubit data are not hypotheses of this portal theorem and are not imposed here. The registered FiniteKrausRepresentation declaration is used by its internal prerequisite ID for both channels. errorKraus carries the equality N(X)=sum_a E_a X E_a*, for every physical endomorphism X. channelNormalization retains the channel condition sum_a E_a* E_a=I. Together these are the standard finite Kraus specification of a completely positive trace-preserving channel. Fin m indexes the stated finite error family. No unnecessary positive lower bound on m, full-rank error matrix, independent-error hypothesis or dimension-gap hypothesis is imposed. Empty families remain syntactically allowed; normalization, the nonzero logical space and the isometry exclude inconsistent channel instances.

scalarCompression is precisely P E_a* E_b P=C_ab P for every ordered pair. The conclusion provides an actual complex-linear recovery superoperator R, a finite Kraus representation recoveryKraus, and its normalization sum_j R_j* R_j=I on HO, so R is a channel on the full output operator algebra, not merely a decoder on the error ranges. Its first operator identity is R(N(v X v*))=X for every logical endomorphism X, equivalent to the stated superoperator identity. Its second identity is R((E_a v) X (E_b v)*)=C_ba X for every ordered a,b and every logical endomorphism, retaining the reversed coefficient indices exactly.

The remaining existential data specify the recovery construction asserted in the endpoint, rather than translate a sequence of proof steps. u is a square unitary matrix and u* C u is the diagonal matrix of nonnegative real eigenvalues. The rotated encoded error maps are sum_a u_ai (E_a v). Each equals sqrt(eigenvalue_i) times W_i. Positive modes satisfy W_i* W_i=I, distinct modes have orthogonal ranges W_i* W_j=0, and zero modes have W_i=0. Thus zero eigenvalues are included without dividing by zero. Q=sum_i W_i W_i* is the orthogonal projector onto the nonzero error ranges. The displayed formula for R decodes these ranges by sum_i W_i* Y W_i and sends their orthogonal complement to the fixed logical state |psi><psi|, with norm psi=1. The reset coefficient is trace((I-Q)Y), for every output endomorphism Y. Choosing a pure fixed logical state is permitted by the endpoint's existential recovery construction and needs only its given nonzero HL. This specifies the complement completion on arbitrary output operators, including when the complement is zero. No assumption of an already correct recovery or decoder replaces the conclusion.

The first-argument-linear inner-product convention is represented by inner_portal(x,y)=inner Complex y x, reversing Mathlib's argument convention. This leaves the Hilbert adjoint unchanged. InnerProductSpace.rankOne Complex psi psi therefore acts as x maps to inner_portal(x,psi) times psi and is the required pure-state projector. Matrix.conjTranspose and LinearMap.adjoint include complex conjugation. No diagram dual or differently oriented translation is substituted for either adjoint.

Material owner scope clarification from input.request: the abstract exact recovery conclusion does not establish a microscopic implementation, an encoded-distance bound, a circuit-level fault distance, assumed noise resilience, or correctness of an implemented decoder. The theorem itself proves the stated algebraic recovery identities under its hypotheses. This clarification preserves the owner's distinction between ideal coherence and physical fault tolerance; it is not an original-article defect or an amendment of the portal statement. No material owner amendment applies and no owner amendment request ID was supplied or invented. No new prerequisite IDs or helper obligations are introduced. The endpoint uses the internal declaration name KnillLaflammeSyndromeRecovery. No rejection reasons were supplied in context.feedback.

EndpointCheck.lean elaborated the exact returned expression as KnillLaflammeSyndromeRecovery : Prop, with the exact registered type and value of FiniteKrausRepresentation locally reproduced for this connection check because no compiled project declaration for it was available on the supplied Lean path. Imports were limited to Mathlib.Analysis.InnerProductSpace.Adjoint, Mathlib.LinearAlgebra.Trace and Mathlib.LinearAlgebra.Matrix.ConjTranspose. The final prescribed shared-slot command ran Lean v4.36.0-rc2 with -j1 and a 180-second compiler timeout beginning after slot acquisition, and exited 0. Only unused-hypothesis binder warnings were emitted. The final statement expression's axiom audit lists propext, Classical.choice and Quot.sound only. This verifies elaboration of the statement and the registered prerequisite definition, not a proof of this theorem; accordingly value is null. Existing compiled Mathlib outputs were used, with no upstream rebuild. The installed Mathlib commit was checked as 048fffa1dbcd080d3058fab41d8c188168595c22, licensed Apache-2.0. Actual statement-level APIs used include LinearIsometry.toLinearMap, LinearMap.comp, LinearMap.adjoint, LinearMap.trace, Matrix.conjTranspose, Matrix.diagonal, InnerProductSpace.rankOne and Finset.sum. No external Mackey-diagram or physicslib declaration, or unverified external Lean recovery result, is claimed as a supplier. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem KnillLaflammeSyndromeRecovery : ∀ (HL HP HO : Type)
  [NormedAddCommGroup HL] [InnerProductSpace Complex HL]
  [FiniteDimensional Complex HL] [Nontrivial HL]
  [NormedAddCommGroup HP] [InnerProductSpace Complex HP]
  [FiniteDimensional Complex HP]
  [NormedAddCommGroup HO] [InnerProductSpace Complex HO]
  [FiniteDimensional Complex HO]
  (V : LinearIsometry (RingHom.id Complex) HL HP)
  (m : Nat)
  (N : LinearMap (RingHom.id Complex)
    (LinearMap (RingHom.id Complex) HP HP)
    (LinearMap (RingHom.id Complex) HO HO))
  (errorKraus : FiniteKrausRepresentation HP HO (Fin m) N),
  let E := Subtype.val errorKraus
  let v := LinearIsometry.toLinearMap V
  let P := LinearMap.comp v (LinearMap.adjoint v)
  let L := fun a : Fin m => LinearMap.comp (E a) v
  ∀ (channelNormalization :
      Finset.sum Finset.univ (fun a : Fin m =>
        LinearMap.comp (LinearMap.adjoint (E a)) (E a)) =
      LinearMap.id (R := Complex) (M := HP))
    (C : Matrix (Fin m) (Fin m) Complex)
    (scalarCompression : ∀ a b : Fin m,
      LinearMap.comp
        (LinearMap.comp (LinearMap.comp P (LinearMap.adjoint (E a))) (E b)) P =
      C a b • P),
  ∃ (R : LinearMap (RingHom.id Complex)
        (LinearMap (RingHom.id Complex) HO HO)
        (LinearMap (RingHom.id Complex) HL HL))
    (k : Nat)
    (recoveryKraus : FiniteKrausRepresentation HO HL (Fin k) R)
    (u : Matrix (Fin m) (Fin m) Complex)
    (eigenvalue : Fin m → Real)
    (W : Fin m → LinearMap (RingHom.id Complex) HL HO)
    (ψ : HL),
    Finset.sum Finset.univ (fun j : Fin k =>
      LinearMap.comp (LinearMap.adjoint ((Subtype.val recoveryKraus) j))
        ((Subtype.val recoveryKraus) j)) =
      LinearMap.id (R := Complex) (M := HO) ∧
    (∀ X : LinearMap (RingHom.id Complex) HL HL,
      R (N (LinearMap.comp (LinearMap.comp v X) (LinearMap.adjoint v))) = X) ∧
    (∀ (a b : Fin m) (X : LinearMap (RingHom.id Complex) HL HL),
      R (LinearMap.comp (LinearMap.comp (L a) X) (LinearMap.adjoint (L b))) =
        C b a • X) ∧
    Matrix.conjTranspose u * u = 1 ∧
    u * Matrix.conjTranspose u = 1 ∧
    Matrix.conjTranspose u * C * u =
      Matrix.diagonal (fun i : Fin m => (eigenvalue i : Complex)) ∧
    (∀ i : Fin m, 0 ≤ eigenvalue i) ∧
    (∀ i : Fin m, eigenvalue i = 0 → W i = 0) ∧
    (∀ i : Fin m, 0 < eigenvalue i →
      LinearMap.comp (LinearMap.adjoint (W i)) (W i) =
        LinearMap.id (R := Complex) (M := HL)) ∧
    (∀ i j : Fin m, i ≠ j →
      LinearMap.comp (LinearMap.adjoint (W i)) (W j) = 0) ∧
    (∀ i : Fin m,
      Finset.sum Finset.univ (fun a : Fin m => u a i • L a) =
        (Real.sqrt (eigenvalue i) : Complex) • W i) ∧
    ‖ψ‖ = 1 ∧
    (let Q := Finset.sum Finset.univ (fun i : Fin m =>
        LinearMap.comp (W i) (LinearMap.adjoint (W i)))
     ∀ Y : LinearMap (RingHom.id Complex) HO HO,
       R Y =
         Finset.sum Finset.univ (fun i : Fin m =>
           LinearMap.comp (LinearMap.comp (LinearMap.adjoint (W i)) Y) (W i)) +
         LinearMap.trace Complex HO
           (LinearMap.comp (LinearMap.id (R := Complex) (M := HO) - Q) Y) •
           ContinuousLinearMap.toLinearMap (InnerProductSpace.rankOne Complex ψ ψ))
```

Immediate internal dependencies: QuantumCodeEncoding, FiniteKrausRepresentation.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixPositiveCongruence, MathlibMatrixTraceCyclicity, MathlibReferenceTensorComposition, MathlibGramPositiveSemidefinite, MathlibHermitianUnitaryDiagonalization, MathlibPSDEigenvaluesNonnegative, MathlibHermitianTraceEigenvalues (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/KnillLaflammeSyndromeRecovery.json), [proof](Proofs/KnillLaflammeSyndromeRecovery.lean), [compilation evidence](evidence/KnillLaflammeSyndromeRecovery-compile.json).

## FiniteProjectiveMeasurement: Finite projective measurements

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Let $H$ be a nonzero finite-dimensional complex inner-product space and let $\Omega$ be a finite nonempty outcome set ([[def-dimension]], [[def-real-and-complex-inner-product-space]]). Its **endomorphisms** are its complex-linear maps $H\to H$ ([[def-vector-space-of-linear-maps]]); for an endomorphism $P$, $P^*$ denotes its adjoint, which exists uniquely in finite dimension ([[def-adjoint-of-a-linear-map-between-inner-product-spaces]], [[thm-adjoint-exists-and-is-unique-in-finite-dimension]]). A **finite projective measurement** on $H$ with outcomes $\Omega$ is a family $(P_a)_{a\in\Omega}$ of endomorphisms such that

$$P_a^*=P_a,\qquad P_a^2=P_a,\qquad P_aP_b=0\ (a\ne b),\qquad \sum_{a\in\Omega}P_a=I_H.$$

The products above are compositions, the sum is pointwise addition of endomorphisms, and $I_H$ is the identity map; these operations preserve linear maps ([[prop-linear-maps-form-a-vector-space]], [[lem-composition-and-identity-linear-maps]]). The projections $P_a=0$ are permitted. For a density operator $\rho$ on $H$ (nonnegative and trace one, [[def-qc-density-operator]]), the associated outcome weights are $p_\rho(a)=\operatorname{tr}(\rho P_a)$; their nonnegativity and normalization are proved in [[thm-qc-projective-measurement-outcome-law]].

[Alphabeta Math, def-qc-projective-measurement, Definition (complete section, including boundary cases); items/def-qc-projective-measurement.md at 535124e6a13373f0ec4e1993e2ae5b8f58dbee72.](https://alphabetamath.cc/item/def-qc-projective-measurement)

### Lean statement

Translation source: portal. Portal source: Alphabeta Math, def-qc-projective-measurement, Definition (complete section, including boundary cases), https://alphabetamath.cc/item/def-qc-projective-measurement ; items/def-qc-projective-measurement.md at 535124e6a13373f0ec4e1993e2ae5b8f58dbee72. This selected item has article: null, so the exact item.portal.statement supplied in context.json is authoritative. It was read in full. The live portal and historical portal Markdown were not independently fetched. Related article passages are contextual only and are not substituted for this source.

Checked input.defectReport through its complete local counterpart /home/lazyinspirit/Projects/s3-young-boundary-recovery-lean/source/status-and-corrections.md at repository HEAD 5838db5ec57250a8a710c5373972b48db0d59924, SHA256 bea117772d2f65500c17b92d585cbba60a0600ebbf9ae67843f505323837baff. It reports no confirmed literature error and no correction affecting this definition. Its warning about conjugation and translation sides concerns diagram/physical-adjoint comparisons, not the abstract projective-measurement definition. Also read research/formalization-route-notes.md. No original-article defect is inferred. No material owner amendment applies, and no amendment request ID was supplied. The scope conventions in input.request are preserved: this definition makes no claim about microscopic implementation, encoded distance, noise resilience, decoder correctness or circuit-level fault tolerance.

The definition returns a dependent pair: its first component is the type of finite projective measurements, and its second component is the actual associated outcome-weight function. The measurement type is the subtype of actual families P of complex-linear endomorphisms carrying proof fields for all four portal laws: self-adjointness, idempotence, pairwise orthogonality for distinct ordered outcomes, and sum equal to the identity. These are the defining conditions, not assumptions replacing a claimed construction or an existence proposition. No individual projection is required to be nonzero. The second component is constructed directly as (M,rho,a) mapped to LinearMap.trace Complex H (rho composed with M's a-th projection); it is not a hypothetical weight function or an additional hypothesis. Density operators are exactly positive linear endomorphisms with complex trace equal to one, encoded by LinearMap.IsPositive and LinearMap.trace. The complex-valued trace is retained without discarding an imaginary part. Nonnegativity and normalization of the outcome weights are explicitly assigned by the portal to a different theorem, so no such theorem or proof steps are added here.

H is arbitrary, nonzero, finite-dimensional and complex with an inner product; Nontrivial H retains nonzeroness. NormedAddCommGroup and InnerProductSpace encode its induced norm, and finite dimension supplies completeness for LinearMap.adjoint without another hypothesis. Fintype Omega and Nonempty Omega retain exactly the finite nonempty outcome-set assumptions. The products are explicitly LinearMap.comp, finite addition is Finset.sum Finset.univ on endomorphisms, and the identity is LinearMap.id. For the portal's first-argument-linear inner-product convention, represent inner_portal(x,y) by inner Complex y x. The convention checks verify linearity in the first portal argument and inner_portal(T x,y) = inner_portal(x,LinearMap.adjoint T y). Thus Mathlib's adjoint represents the required adjoint without changing the convention. This representation choice is not an owner amendment or a source defect. The returned measurement type exposes the actual family and all its proof fields; no prerequisite IDs, assumed helper results or additional obligations are introduced.

EndpointCheck.lean elaborated the exact type and value under the internal name FiniteProjectiveMeasurement with the specific compiled import Mathlib.Analysis.InnerProductSpace.Positive. The final check also verified the weight formula by definitional equality, a singleton-outcome measurement, a two-outcome measurement containing a zero projection, and the inner-product/adjoint convention correspondence. Every Lean invocation used the prescribed shared compilation-slot wrapper, Lean v4.36.0-rc2 with -j1, and a 180-second compiler timeout started after slot acquisition. The final run exited 0 without warnings. The recursive axiom audit lists only propext, Classical.choice and Quot.sound. Existing compiled outputs were used without rebuilding upstream. Mathlib's actual checkout is 048fffa1dbcd080d3058fab41d8c188168595c22 under Apache-2.0; actual uses include LinearMap.adjoint, LinearMap.IsPositive, LinearMap.trace, LinearMap.comp, LinearMap.id and Finset.sum. No physicslib or external Mackey-diagram result is needed for this abstract endpoint. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
def FiniteProjectiveMeasurement : ∀ (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [FiniteDimensional Complex H] [Nontrivial H]
    (Ω : Type) [Fintype Ω] [Nonempty Ω],
  (Measurement : Type) ×
    (Measurement →
      { ρ : H →ₗ[Complex] H //
        LinearMap.IsPositive ρ ∧ LinearMap.trace Complex H ρ = 1 } →
      Ω → Complex) := fun H _ _ _ _ Ω _ _ =>
  let Measurement : Type :=
    { P : Ω → (H →ₗ[Complex] H) //
      (∀ a : Ω, LinearMap.adjoint (P a) = P a) ∧
      (∀ a : Ω, LinearMap.comp (P a) (P a) = P a) ∧
      (∀ a b : Ω, a ≠ b → LinearMap.comp (P a) (P b) = 0) ∧
      Finset.sum Finset.univ P = LinearMap.id };
  ⟨Measurement,
    fun (M : Measurement)
        (ρ : { ρ : H →ₗ[Complex] H //
          LinearMap.IsPositive ρ ∧ LinearMap.trace Complex H ρ = 1 })
        (a : Ω) =>
      LinearMap.trace Complex H (LinearMap.comp (Subtype.val ρ) (Subtype.val M a))⟩
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FiniteProjectiveMeasurement.json), [proof](Proofs/FiniteProjectiveMeasurement.lean), [compilation evidence](evidence/FiniteProjectiveMeasurement-compile.json).

## FiniteQuantumInstrument: Finite instruments and conditional states

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

Let $H$ be a nonzero finite-dimensional complex-inner-product space, let $K$ be a finite-dimensional complex-inner-product space, and let $\Omega$ be a finite nonempty outcome set. A **finite instrument** from $H$ to $K$ is a family of complex-linear maps $\mathcal I_a:\mathcal L(H)\to\mathcal L(K)$, one for each $a\in\Omega$, such that each $\mathcal I_a$ is completely positive ([[def-qc-completely-positive-map]]) and

$$\sum_{a\in\Omega}\operatorname{tr}_K(\mathcal I_a(X))=\operatorname{tr}_H(X)\qquad\text{for every }X\in\mathcal L(H).$$

For a density operator $\rho$ on $H$ (nonnegative with trace one, [[def-qc-density-operator]]), define the outcome weight $p_a(\rho):=\operatorname{tr}_K(\mathcal I_a(\rho))$. The **conditional state** for outcome $a$ is

$$\rho_a:=\begin{cases}\mathcal I_a(\rho)/p_a(\rho),&p_a(\rho)>0,\\[2pt]\bot,&p_a(\rho)=0.\end{cases}$$

Here $\bot$ is a symbol meaning that no conditional density operator is assigned; it is not a state. Positivity and normalization of the outcome weights, and density of every positive-probability conditional state, are proved in [[thm-qc-instrument-outcome-law-normalizes]] and [[thm-qc-instrument-conditional-state-is-density]].

[Alphabeta Math, def-qc-instrument-and-conditional-state, Definition (complete section, including boundary cases); items/def-qc-instrument-and-conditional-state.md at 535124e6a13373f0ec4e1993e2ae5b8f58dbee72.](https://alphabetamath.cc/item/def-qc-instrument-and-conditional-state)

### Lean statement

Translation source: portal. Portal source: Alphabeta Math, def-qc-instrument-and-conditional-state, Definition (complete section, including boundary cases), https://alphabetamath.cc/item/def-qc-instrument-and-conditional-state ; items/def-qc-instrument-and-conditional-state.md at 535124e6a13373f0ec4e1993e2ae5b8f58dbee72. The selected item has article:null, so the exact supplied item.portal.statement is authoritative. Related research-article passages are context only. Reading limit: the supplied portal statement was read in full; neither the live portal nor its linked completely-positive-map, density-operator, outcome-law and conditional-density theorem pages was independently fetched. No external Lean verification of those linked pages is asserted.

Checked input.defectReport through its complete local counterpart source/status-and-corrections.md at repository HEAD 5838db5ec57250a8a710c5373972b48db0d59924, SHA256 bea117772d2f65500c17b92d585cbba60a0600ebbf9ae67843f505323837baff. It reports no confirmed literature error and no correction to this abstract instrument definition. Its qualifications about conjugation, translation sides, ideal verification and reliable classical control do not amend the selected portal statement. Also inspected the relevant formalization-route notes and the complete diagram-adjoint-conventions note. No material owner amendment applies and no amendment request ID was supplied. The material scope clarification from input.request is preserved: this defines an ideal abstract finite-dimensional instrument, without claiming a microscopic implementation, encoded distance, circuit fault distance, noise resilience or decoder correctness. This clarification is not an article defect.

H and K are arbitrary finite-dimensional complex inner-product spaces. Nontrivial H expresses the stated nonzero input space. No nonzero hypothesis is imposed on K. The outcome type Omega is finite and nonempty. Instrument is explicitly defined in the type and value as the subtype of actual complex-linear superoperator families satisfying complete positivity for every outcome and total trace preservation for every endomorphism X, not just for density operators. Its two proof fields are precisely the defining requirements, not assumptions of a Kraus decomposition or of implementability. If K is zero-dimensional the subtype may be empty, as required; no instrument existence assertion is added.

Complete positivity is expressed directly by finite ancillary block matrices: for every natural number n and every End(H)-valued n-by-n matrix X, positivity of the flattened complex block matrix implies positivity after applying the actual outcome superoperator to each block. blockH and blockK use the genuine matrix entries of these operators in stdOrthonormalBasis Complex H and K. Their product indices are ancilla index followed by system index, so this is exactly id_n tensor I_a, with every ancillary size included, even zero. Matrix.PosSemidef uses the explicitly installed Complex.partialOrder, whose nonnegative elements are real nonnegative complex numbers; no total order on Complex is assumed. This is a coordinate presentation of complete positivity, without a chosen Kraus rank or extra Kraus-existence hypothesis. FiniteKrausRepresentation is therefore not needed in this definition, and no prerequisite IDs are introduced. The portal first-variable-linear convention is represented by inner_portal(x,y)=inner Complex y x. The standard orthonormal-basis matrix entries are unchanged by this simultaneous convention reversal: the portal coefficient inner_portal(T b_j,b_i) equals mathlib inner Complex b_i (T b_j). No diagram dual or unconjugated adjoint is substituted.

DensityH and DensityK are subtypes of actual positive endomorphisms with trace exactly one. Given any actual I in the explicitly defined Instrument type, the value constructs and exposes outcomeWeight and conditionalState, together with their defining equations. outcomeWeight is exactly the complex trace in the source. For density input its trace is real and nonnegative, as follows locally from branch positivity and LinearMap.IsPositive.trace_nonneg, so testing its real part for strict positivity preserves the source's p>0 convention. Division by p is multiplication of the actual branch operator by the complex scalar p inverse. conditionalState returns Option DensityK: Some contains the normalized branch operator with actual proofs of positivity and trace one, and None is the distinguished bottom symbol. In particular bottom is not the zero operator and is not a density state. The proof fields refer to the actual constructed functions, including the equality after Option.map Subtype.val for every positive-weight outcome and None for every zero-weight outcome. No conditional output or division is assigned at zero weight. The density proof is supplied locally, rather than assumed or deferred: specialize complete positivity to ancillary size one, use principal submatrices to recover branch positivity, scale by the nonnegative inverse trace, and use linearity of trace. These are proof terms for the required constructed objects, not a translation of individual source proof steps. No named helper remains for Step 4. The separately referenced general outcome-normalization theorem is not translated as an additional endpoint.

EndpointCheck.lean elaborated the exact returned type and value under the internal declaration name FiniteQuantumInstrument, importing only Mathlib.Analysis.InnerProductSpace.Positive. The final check used the prescribed compile-with-slot.sh shared-slot wrapper, Lean v4.36.0-rc2 and -j1, with a 180-second compiler timeout starting after slot acquisition; it exited 0. Its recursive axiom audit reports only propext, Classical.choice and Quot.sound. This verifies the definition value and all its proof fields. Existing compiled outputs were used, with no upstream rebuild. The installed Mathlib pin was checked as 048fffa1dbcd080d3058fab41d8c188168595c22, licensed Apache-2.0. Actual use includes LinearMap.toMatrix, Matrix.PosSemidef, Matrix.PosSemidef.submatrix, LinearMap.posSemidef_toMatrix_iff, LinearMap.IsPositive.trace_nonneg, LinearMap.IsPositive.smul_of_nonneg and LinearMap.trace. The listed matrix-congruence, Kronecker-composition and cyclic-trace suppliers are not necessary to state this definition or to prove the local density fields; no Mackey-diagram or physicslib declaration is used. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
def FiniteQuantumInstrument : ∀ (H K : Type)
  [NormedAddCommGroup H] [InnerProductSpace Complex H]
  [FiniteDimensional Complex H] [Nontrivial H]
  [NormedAddCommGroup K] [InnerProductSpace Complex K]
  [FiniteDimensional Complex K]
  (Ω : Type) [Fintype Ω] [Nonempty Ω],
letI : PartialOrder Complex := Complex.partialOrder
let EndH := LinearMap (RingHom.id Complex) H H
let EndK := LinearMap (RingHom.id Complex) K K
let bH := stdOrthonormalBasis Complex H
let bK := stdOrthonormalBasis Complex K
let blockH := fun (n : Nat) (X : Matrix (Fin n) (Fin n) EndH)
    (p q : Fin n × Fin (Module.finrank Complex H)) =>
  LinearMap.toMatrix bH.toBasis bH.toBasis (X p.1 q.1) p.2 q.2
let blockK := fun (n : Nat) (Y : Matrix (Fin n) (Fin n) EndK)
    (p q : Fin n × Fin (Module.finrank Complex K)) =>
  LinearMap.toMatrix bK.toBasis bK.toBasis (Y p.1 q.1) p.2 q.2
let Instrument :=
  { maps : Ω → LinearMap (RingHom.id Complex) EndH EndK //
    (∀ (a : Ω) (n : Nat) (X : Matrix (Fin n) (Fin n) EndH),
      Matrix.PosSemidef (blockH n X) →
      Matrix.PosSemidef (blockK n (fun i j => maps a (X i j)))) ∧
    (∀ X : EndH,
      Finset.sum Finset.univ (fun a : Ω => LinearMap.trace Complex K (maps a X)) =
        LinearMap.trace Complex H X) }
let DensityH := { ρ : EndH //
  LinearMap.IsPositive ρ ∧ LinearMap.trace Complex H ρ = 1 }
let DensityK := { σ : EndK //
  LinearMap.IsPositive σ ∧ LinearMap.trace Complex K σ = 1 }
∀ I : Instrument,
  Σ' (outcomeWeight : DensityH → Ω → Complex)
     (conditionalState : DensityH → Ω → Option DensityK),
    (∀ (ρ : DensityH) (a : Ω),
      outcomeWeight ρ a = LinearMap.trace Complex K (I.val a ρ.val)) ∧
    (∀ (ρ : DensityH) (a : Ω), 0 < (outcomeWeight ρ a).re →
      Option.map Subtype.val (conditionalState ρ a) =
        Option.some ((outcomeWeight ρ a)⁻¹ • I.val a ρ.val)) ∧
    (∀ (ρ : DensityH) (a : Ω), outcomeWeight ρ a = 0 →
      conditionalState ρ a = Option.none) := fun H K _ _ _ _ _ _ _ Ω _ _ =>
letI : PartialOrder Complex := Complex.partialOrder
let EndH := LinearMap (RingHom.id Complex) H H
let EndK := LinearMap (RingHom.id Complex) K K
let bH := stdOrthonormalBasis Complex H
let bK := stdOrthonormalBasis Complex K
let blockH := fun (n : Nat) (X : Matrix (Fin n) (Fin n) EndH)
    (p q : Fin n × Fin (Module.finrank Complex H)) =>
  LinearMap.toMatrix bH.toBasis bH.toBasis (X p.1 q.1) p.2 q.2
let blockK := fun (n : Nat) (Y : Matrix (Fin n) (Fin n) EndK)
    (p q : Fin n × Fin (Module.finrank Complex K)) =>
  LinearMap.toMatrix bK.toBasis bK.toBasis (Y p.1 q.1) p.2 q.2
let Instrument :=
  { maps : Ω → LinearMap (RingHom.id Complex) EndH EndK //
    (∀ (a : Ω) (n : Nat) (X : Matrix (Fin n) (Fin n) EndH),
      Matrix.PosSemidef (blockH n X) →
      Matrix.PosSemidef (blockK n (fun i j => maps a (X i j)))) ∧
    (∀ X : EndH,
      Finset.sum Finset.univ (fun a : Ω => LinearMap.trace Complex K (maps a X)) =
        LinearMap.trace Complex H X) }
let DensityH := { ρ : EndH //
  LinearMap.IsPositive ρ ∧ LinearMap.trace Complex H ρ = 1 }
let DensityK := { σ : EndK //
  LinearMap.IsPositive σ ∧ LinearMap.trace Complex K σ = 1 }
fun I => by
  classical
  have branchPositive : ∀ (ρ : DensityH) (a : Ω),
      LinearMap.IsPositive (I.val a ρ.val) := by
    intro ρ a
    let X : Matrix (Fin 1) (Fin 1) EndH := fun _ _ => ρ.val
    have hρ := (LinearMap.posSemidef_toMatrix_iff bH).mpr ρ.property.1
    have hin : Matrix.PosSemidef (blockH 1 X) :=
      Matrix.PosSemidef.submatrix hρ Prod.snd
    have hout := I.property.1 a 1 X hin
    have hone := Matrix.PosSemidef.submatrix hout
      (fun i : Fin (Module.finrank Complex K) => ((0 : Fin 1), i))
    exact (LinearMap.posSemidef_toMatrix_iff bK).mp hone
  let outcomeWeight : DensityH → Ω → Complex := fun ρ a =>
    LinearMap.trace Complex K (I.val a ρ.val)
  have normalizedDensity : ∀ (ρ : DensityH) (a : Ω),
      0 < (outcomeWeight ρ a).re →
      LinearMap.IsPositive ((outcomeWeight ρ a)⁻¹ • I.val a ρ.val) ∧
        LinearMap.trace Complex K ((outcomeWeight ρ a)⁻¹ • I.val a ρ.val) = 1 := by
    intro ρ a hp
    have hpos := branchPositive ρ a
    have hnonneg : 0 ≤ outcomeWeight ρ a :=
      LinearMap.IsPositive.trace_nonneg hpos
    have hne : outcomeWeight ρ a ≠ 0 := by
      intro hz
      simp only [hz, Complex.zero_re, lt_self_iff_false] at hp
    have hinv : 0 ≤ (outcomeWeight ρ a)⁻¹ := by
      have ht := Complex.nonneg_iff.mp hnonneg
      apply Complex.nonneg_iff.mpr
      constructor
      · rw [Complex.inv_re]
        exact div_nonneg ht.1 (Complex.normSq_nonneg _)
      · simp only [Complex.inv_im, ← ht.2, neg_zero, zero_div]
    refine ⟨LinearMap.IsPositive.smul_of_nonneg hpos hinv, ?_⟩
    rw [map_smul]
    change (outcomeWeight ρ a)⁻¹ * outcomeWeight ρ a = 1
    exact inv_mul_cancel₀ hne
  let conditionalState : DensityH → Ω → Option DensityK := fun ρ a =>
    if hp : 0 < (outcomeWeight ρ a).re then
      Option.some ⟨(outcomeWeight ρ a)⁻¹ • I.val a ρ.val,
        normalizedDensity ρ a hp⟩
    else Option.none
  refine ⟨outcomeWeight, conditionalState, ?_, ?_, ?_⟩
  · intro ρ a
    rfl
  · intro ρ a hp
    simp only [conditionalState, dite_eq_left hp, Option.map_some]
  · intro ρ a hz
    have hp : ¬ 0 < (outcomeWeight ρ a).re := by
      simp only [hz, Complex.zero_re, lt_self_iff_false, not_false_eq_true]
    exact dite_eq_right hp

```

Immediate internal dependencies: FiniteKrausRepresentation.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixPositiveCongruence, MathlibMatrixKroneckerComposition, MathlibMatrixTraceCyclicity (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FiniteQuantumInstrument.json), [proof](Proofs/FiniteQuantumInstrument.lean), [compilation evidence](evidence/FiniteQuantumInstrument-compile.json).

## HeraldedVerificationContract: Heralded success and conditional verification contract

Prerequisite; compiled and axiom-checked.

### Article

No original article statement.

### Alphabeta Math

A **heralded procedure** has an explicit finite outcome set containing success and failure, a success probability $p_s$, and a declared output type. For an input density operator $\rho$ as in [[def-qc-density-operator]], its success branch is the subnormalized state $\mathcal I_s(\rho)$ of the instrument [[def-qc-instrument-and-conditional-state]], with $p_s=\operatorname{tr}(\mathcal I_s(\rho))$. If $p_s>0$, its conditional output state is $\rho_s=\mathcal I_s(\rho)/p_s$; if $p_s=0$, no normalized conditional state is assigned and the branch is denoted $\bot$. The outcome law is specified by the instrument and the POVM conventions of [[def-qc-povm-and-outcome-law]].

The contract states separately (i) the success probability, (ii) the guarantee conditional on success, (iii) any unconditional guarantee including failure, and (iv) the cost of verification and of outputting or recording the success flag. An acceptance probability from [[def-qc-quantum-acceptance-probability]] is not itself a conditional-state guarantee. A claim about a quantum state output uses the type and cost distinctions in [[def-qa-34-output-and-cost-types]].

[Alphabeta Math, def-qa-34-heralded-verification-contract, Definition (complete section, including boundary cases); items/def-qa-34-heralded-verification-contract.md at 535124e6a13373f0ec4e1993e2ae5b8f58dbee72.](https://alphabetamath.cc/item/def-qa-34-heralded-verification-contract)

### Lean statement

Translation source: portal. Source: portal. Alphabeta Math, def-qa-34-heralded-verification-contract, Definition (complete section, including boundary cases), https://alphabetamath.cc/item/def-qa-34-heralded-verification-contract ; items/def-qa-34-heralded-verification-contract.md at 535124e6a13373f0ec4e1993e2ae5b8f58dbee72. Because item.article is null, the exact item.portal.statement controls. I read the complete local item and verified that its Definition section exactly equals the supplied statement. File SHA256: 6d25e07ccda8a9179c5b9c1d90b89f70602f5fa9da93abd32c0369436ffb8cc9. I also read the linked output/cost, density, instrument/conditional-state, POVM/outcome-law and acceptance-probability items at that same observed repository HEAD. The output/cost file has SHA256 68f431e726aa89d9ed50830c78b97a240aaf39a7537af89262fc0dfc4e2caa55. Git reports no changes to these six source files. Related article passages supply context only.

Defect report: I read the complete local counterpart of input.defectReport, /home/lazyinspirit/Projects/s3-young-boundary-recovery-lean/source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567, at observed project HEAD 5f688461c29d660a5455d981c3423744499f1f6c. It records no confirmed consulted-literature defect affecting this abstract definition. Its trusted-verifier, classical-control and failed-record limitations do not amend this endpoint. I also read source/quantum-foundations-direction.md, evidence/owner-quantum-foundations-extension.json and research/formalization-route-notes.md. The material owner clarification explicitly adopts finite-dimensional quantum mechanics and the Born/Kraus interpretation as physical assumptions, not consequences of subgroup algebra. This is a foundation/scope clarification, not an original-article defect or an amendment to this endpoint; no amendment request ID for this endpoint was supplied. Applying input.request, this contract makes no claim of microscopic implementation, encoded distance, circuit-level fault distance, noise resilience, decoder correctness or fault tolerance.

All original quantum hypotheses are retained: nonzero finite-dimensional complex input space H, finite-dimensional complex output space K, finite nonempty outcomes with distinct designated success and failure, complete positivity at every finite ancillary size, and collective trace preservation for every endomorphism. The constructed branches are the actual instrument maps applied to the input density. Proof fields establish branch positivity, trace probabilities, their real nonnegativity, normalization and upper bounds, the success probability, the actual normalized optional density outputs when the probability is positive, and None when it is zero. Complex.partialOrder represents real nonnegative complex probabilities, so the real-part positivity test preserves the source cases. The portal pairing linear in its first variable corresponds to inner_portal(x,y) = inner Complex y x; positivity, trace and matrix conventions are thereby preserved. None denotes bottom, not a normalized zero operator.

Repair of the remaining rejection: both classical and finite-sample encoding data are now Function.Embedding into List Bool, rather than unrestricted potentially lossy functions. The returned OutputDeclaration itself contains these embeddings and their injectivity proof fields. An additional returned proof field explicitly proves injectivity of each actual returned encoding and identifies the actual outputWritten string with the declared formatting prefix followed by that returned encoding applied to the actual produced value. For samples, the produced value and pushforward law remain the actual outcome-to-sample function and actual instrument outcome law. Thus two distinct sample values cannot have identical payloads, including the rejected three-outcome example; a constant empty encoding on Fin 3 cannot inhabit the encoding interface. This is a local repair of the translation, not an amendment or a defect attributed to the portal or article. Faithful encoding is part of the declared representation data, not an assumed instrument-correctness or physical-decoder property. It needs no new prerequisite or deferred lemma.

The previous recording and quantum-output repairs are retained. Output and flag recordings are actual finite sequences of bit-string chunks with separately declared nonnegative formatting charges. Proof fields identify the recorded strings and suffixes, charge every written bit and formatting charge, and ensure the success flag costs at least one bit. Mandatory output-bit and formatting charges enter resource coordinates 16 and 14 even if the corresponding base interface is not applicable. Applicable base resource coordinates have explicit operation types, prices and finite traces; absent coordinates mean not applicable. Verification and additional flag overhead have separate returned operation/price interfaces. These are declared abstract cost conventions, without an invented physical gate schedule or numerical implementation bound. The seventeen resource coordinates retain their order: input encoding length; preprocessing; data-structure/oracle operations; preparation; inverse preparation; controlled preparation; ordinary gates; controlled gates; inverse gates; register width; clean workspace; dirty workspace; other workspace; measurement; classical postprocessing; finite-gate approximation precision; classical output bits.

Classical output, finite samples, and quantum output remain disjoint alternatives. Quantum output names the explicit finite register K and returns the actual instrument map family and constructed optional density-state operation, with production proofs about those objects. It does not promise an amplitude list or a free preparation oracle. The separate conditional guarantee is the actual normalized success-state identity, proved for the actual returned state conditional on positive success probability. No application-specific correctness guarantee is invented. The additional unconditional guarantee is None because none is specified, while the full probability law and branch positivity are proved for all outcomes, including failure. No bare proposition, hypothetical-realization type or added correctness hypothesis replaces a required object or proof field.

Validation: EndpointCheck.lean checks the exact returned type and value under the internal declaration name HeraldedVerificationContract. Its sole prerequisite FiniteQuantumInstrument is declared using exactly context.translations.FiniteQuantumInstrument.type and value and checked in the same file. The only import is Mathlib.Analysis.InnerProductSpace.Positive, using existing compiled outputs in the supplied Lake environment. No Xiao or Physlib declaration is used by this abstract endpoint. The Lean check used the prescribed compile-with-slot.sh and shared lock, then timeout --kill-after=8s 180s after slot acquisition, with Lean v4.36.0-rc2 -j1. It exited 0 without warnings or errors. EndpointCheck.log reports the recursive axiom set [propext, Classical.choice, Quot.sound]. No sorry, new axiom, native_decide, deferred helper obligation, new prerequisite ID, upstream rebuild, memory failure, timeout or separate slot-wait expiry occurred. All repair files were written only in the temporary workspace.

Reading limits: this repair used the supplied statement and the pinned local sources above; it did not fetch the live portal, remote defect-report URL, article PDF or external literature. Only the selected endpoint and its necessary connection were checked; individual source proof steps were not translated. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
def HeraldedVerificationContract : ∀ (H K : Type)
  [NormedAddCommGroup H] [InnerProductSpace Complex H]
  [FiniteDimensional Complex H] [Nontrivial H]
  [NormedAddCommGroup K] [InnerProductSpace Complex K]
  [FiniteDimensional Complex K]
  (Ω : Type) [Fintype Ω] [Nonempty Ω],
letI : PartialOrder Complex := Complex.partialOrder
letI : DecidableEq Ω := Classical.typeDecidableEq Ω
let EndH := LinearMap (RingHom.id Complex) H H
let EndK := LinearMap (RingHom.id Complex) K K
let bH := stdOrthonormalBasis Complex H
let bK := stdOrthonormalBasis Complex K
let blockH := fun (n : Nat) (X : Matrix (Fin n) (Fin n) EndH)
    (p q : Fin n × Fin (Module.finrank Complex H)) =>
  LinearMap.toMatrix bH.toBasis bH.toBasis (X p.1 q.1) p.2 q.2
let blockK := fun (n : Nat) (Y : Matrix (Fin n) (Fin n) EndK)
    (p q : Fin n × Fin (Module.finrank Complex K)) =>
  LinearMap.toMatrix bK.toBasis bK.toBasis (Y p.1 q.1) p.2 q.2
let Instrument :=
  { maps : Ω → LinearMap (RingHom.id Complex) EndH EndK //
    (∀ (a : Ω) (n : Nat) (X : Matrix (Fin n) (Fin n) EndH),
      Matrix.PosSemidef (blockH n X) →
      Matrix.PosSemidef (blockK n (fun i j => maps a (X i j)))) ∧
    (∀ X : EndH,
      Finset.sum Finset.univ (fun a : Ω => LinearMap.trace Complex K (maps a X)) =
        LinearMap.trace Complex H X) }
let DensityH := { ρ : EndH //
  LinearMap.IsPositive ρ ∧ LinearMap.trace Complex H ρ = 1 }
let DensityK := { σ : EndK //
  LinearMap.IsPositive σ ∧ LinearMap.trace Complex K σ = 1 }
let OutputChoice :=
  Sum (Σ' (C : Type), (Function.Embedding C (List Bool)) × (Ω → C))
    (Sum (Σ' (A : Type), Fintype A × (Function.Embedding A (List Bool)) × (Ω → A)) String)
let Preparation :=
  (Ω → LinearMap (RingHom.id Complex) EndH EndK) ×
    (DensityH → Ω → Option DensityK)
let pushforward := fun (A : Type) (f : Ω → A) (p : Ω → Complex) (z : A) =>
  Finset.sum Finset.univ (fun a : Ω =>
    @ite Complex (f a = z) (Classical.propDecidable _) (p a) 0)
let OutputDeclaration :=
  Sum (Σ' (C : Type), (Function.Embedding C (List Bool)) × (Ω → C))
    (Sum (Σ' (A : Type), Fintype A × (Function.Embedding A (List Bool)) × (Ω → A) ×
      (DensityH → A → Complex)) (String × Preparation))
let ResourceInterface := Σ' (Operation : Type), (Operation → NNReal) × List Operation
let interfaceCost := fun (d : ResourceInterface) => (d.snd.2.map d.snd.1).sum
let Recording := List (List Bool × NNReal)
let written := fun (r : Recording) => (r.map Prod.fst).flatten
let formattingCharge := fun (r : Recording) => (r.map Prod.snd).sum
let recordingCharge := fun (r : Recording) =>
  (written r).length + formattingCharge r
∀ (I : Instrument) (success failure : Ω), success ≠ failure →
∀ (declaredOutput : OutputChoice)
  (declaredResourceInterfaces : DensityH → Ω → Fin 17 → Option ResourceInterface)
  (declaredVerificationInterface declaredFlagInterface : DensityH → Ω → ResourceInterface)
  (outputFormatting flagFormatting : DensityH → Ω → Recording),
let payload := fun (a : Ω) => match declaredOutput with
  | Sum.inl c => c.snd.1 (c.snd.2 a)
  | Sum.inr (Sum.inl s) => s.snd.2.1 (s.snd.2.2 a)
  | Sum.inr (Sum.inr _) => []

Σ' (branch : DensityH → Ω → EndK)
   (outcomeProbability : DensityH → Ω → Complex)
   (conditionalState : DensityH → Ω → Option DensityK)
   (successProbability : DensityH → Complex)
   (outputDeclaration : OutputDeclaration)
   (outputRecording flagRecording : DensityH → Ω → Recording)
   (outputWritten flagWritten : DensityH → Ω → List Bool)
   (outputCost : DensityH → Ω → NNReal)
   (resourceInterfaces : DensityH → Ω → Fin 17 → Option ResourceInterface)
   (verificationInterface flagInterface : DensityH → Ω → ResourceInterface)
   (resourceCosts : DensityH → Ω → Fin 17 → Option NNReal)
   (verificationCost : DensityH → Ω → NNReal)
   (successFlagCost : DensityH → Ω → NNReal)
   (conditionalGuarantee : DensityH → DensityK → Prop)
   (unconditionalGuarantee : Option (Σ' (guarantee :
      DensityH → (Ω → EndK) → (Ω → Complex) → (Ω → Option DensityK) → Prop),
      ∀ ρ : DensityH,
        guarantee ρ (branch ρ) (outcomeProbability ρ) (conditionalState ρ))),
  (∀ (ρ : DensityH) (a : Ω), branch ρ a = I.val a ρ.val) ∧
  (∀ (ρ : DensityH) (a : Ω), LinearMap.IsPositive (branch ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω),
    outcomeProbability ρ a = LinearMap.trace Complex K (branch ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω), 0 ≤ outcomeProbability ρ a) ∧
  (∀ ρ : DensityH, Finset.sum Finset.univ (outcomeProbability ρ) = 1) ∧
  (∀ (ρ : DensityH) (a : Ω), (outcomeProbability ρ a).re ≤ 1) ∧
  (∀ (ρ : DensityH) (a : Ω), 0 < (outcomeProbability ρ a).re →
    Option.map Subtype.val (conditionalState ρ a) =
      Option.some ((outcomeProbability ρ a)⁻¹ • branch ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω), outcomeProbability ρ a = 0 →
    conditionalState ρ a = Option.none) ∧
  (∀ ρ : DensityH, successProbability ρ = outcomeProbability ρ success) ∧
  outputDeclaration = (match declaredOutput with
    | Sum.inl c => Sum.inl c
    | Sum.inr (Sum.inl s) => Sum.inr (Sum.inl
        ⟨s.fst, s.snd.1, s.snd.2.1, s.snd.2.2,
          fun ρ z => pushforward s.fst s.snd.2.2 (outcomeProbability ρ) z⟩)
    | Sum.inr (Sum.inr registerName) =>
      Sum.inr (Sum.inr (registerName, I.val, conditionalState))) ∧
  (match outputDeclaration with
    | Sum.inr (Sum.inl s) => ∀ (ρ : DensityH) (z : s.fst),
      s.snd.2.2.2 ρ z = pushforward s.fst s.snd.2.2.1 (outcomeProbability ρ) z
    | _ => True) ∧
  (match outputDeclaration with
    | Sum.inr (Sum.inr q) =>
      (∀ (ρ : DensityH) (a : Ω), q.2.1 a ρ.val = branch ρ a) ∧
      (∀ (ρ : DensityH) (a : Ω), 0 < (outcomeProbability ρ a).re →
        Option.map Subtype.val (q.2.2 ρ a) =
          Option.some ((outcomeProbability ρ a)⁻¹ • branch ρ a)) ∧
      (∀ (ρ : DensityH) (a : Ω), outcomeProbability ρ a = 0 →
        q.2.2 ρ a = Option.none)
    | _ => True) ∧
  (∀ (ρ : DensityH) (a : Ω),
    outputRecording ρ a = outputFormatting ρ a ++ [(payload a, 0)]) ∧
  (∀ (ρ : DensityH) (a : Ω),
    flagRecording ρ a = flagFormatting ρ a ++ [([decide (a = success)], 0)]) ∧
  (∀ (ρ : DensityH) (a : Ω), outputWritten ρ a = written (outputRecording ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω), flagWritten ρ a = written (flagRecording ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω),
    outputWritten ρ a = written (outputFormatting ρ a) ++ payload a) ∧
  (∀ (ρ : DensityH) (a : Ω),
    flagWritten ρ a = written (flagFormatting ρ a) ++ [decide (a = success)]) ∧
  (match outputDeclaration with
    | Sum.inl c =>
      Function.Injective (fun z : c.fst => c.snd.1 z) ∧
      (∀ (ρ : DensityH) (a : Ω),
        outputWritten ρ a = written (outputFormatting ρ a) ++ c.snd.1 (c.snd.2 a))
    | Sum.inr (Sum.inl s) =>
      Function.Injective (fun z : s.fst => s.snd.2.1 z) ∧
      (∀ (ρ : DensityH) (a : Ω),
        outputWritten ρ a = written (outputFormatting ρ a) ++ s.snd.2.1 (s.snd.2.2.1 a))
    | Sum.inr (Sum.inr _) => True) ∧
  (∀ (ρ : DensityH) (a : Ω), outputCost ρ a = recordingCharge (outputRecording ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω),
    ((outputWritten ρ a).length : NNReal) + formattingCharge (outputRecording ρ a)
      ≤ outputCost ρ a) ∧
  (∀ (ρ : DensityH) (a : Ω),
    ((payload a).length : NNReal) ≤ outputCost ρ a) ∧
  (∀ (ρ : DensityH) (a : Ω),
    successFlagCost ρ a = interfaceCost (flagInterface ρ a) + recordingCharge (flagRecording ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω),
    ((flagWritten ρ a).length : NNReal) + formattingCharge (flagRecording ρ a)
      ≤ successFlagCost ρ a) ∧
  (∀ (ρ : DensityH) (a : Ω), 1 ≤ successFlagCost ρ a) ∧
  (∀ (ρ : DensityH) (a : Ω) (j : Fin 17), resourceCosts ρ a j =
    if j = 16 then Option.some ((Option.map interfaceCost (resourceInterfaces ρ a j)).getD 0 +
        (outputWritten ρ a).length + (flagWritten ρ a).length)
    else if j = 14 then Option.some ((Option.map interfaceCost (resourceInterfaces ρ a j)).getD 0 +
        formattingCharge (outputRecording ρ a) + formattingCharge (flagRecording ρ a))
    else Option.map interfaceCost (resourceInterfaces ρ a j)) ∧
  resourceInterfaces = declaredResourceInterfaces ∧
  verificationInterface = declaredVerificationInterface ∧
  flagInterface = declaredFlagInterface ∧
  (∀ (ρ : DensityH) (a : Ω), verificationCost ρ a = interfaceCost (verificationInterface ρ a)) ∧
  (∀ (ρ : DensityH) (σ : DensityK),
    conditionalGuarantee ρ σ ↔
      σ.val = (successProbability ρ)⁻¹ • branch ρ success) ∧
  (∀ (ρ : DensityH) (σ : DensityK),
    0 < (successProbability ρ).re →
    conditionalState ρ success = Option.some σ →
    conditionalGuarantee ρ σ) ∧
  unconditionalGuarantee = Option.none
 := fun H K _ _ _ _ _ _ _ Ω _ _ =>
letI : PartialOrder Complex := Complex.partialOrder
letI : DecidableEq Ω := Classical.typeDecidableEq Ω
let EndH := LinearMap (RingHom.id Complex) H H
let EndK := LinearMap (RingHom.id Complex) K K
let bH := stdOrthonormalBasis Complex H
let bK := stdOrthonormalBasis Complex K
let blockH := fun (n : Nat) (X : Matrix (Fin n) (Fin n) EndH)
    (p q : Fin n × Fin (Module.finrank Complex H)) =>
  LinearMap.toMatrix bH.toBasis bH.toBasis (X p.1 q.1) p.2 q.2
let blockK := fun (n : Nat) (Y : Matrix (Fin n) (Fin n) EndK)
    (p q : Fin n × Fin (Module.finrank Complex K)) =>
  LinearMap.toMatrix bK.toBasis bK.toBasis (Y p.1 q.1) p.2 q.2
let Instrument :=
  { maps : Ω → LinearMap (RingHom.id Complex) EndH EndK //
    (∀ (a : Ω) (n : Nat) (X : Matrix (Fin n) (Fin n) EndH),
      Matrix.PosSemidef (blockH n X) →
      Matrix.PosSemidef (blockK n (fun i j => maps a (X i j)))) ∧
    (∀ X : EndH,
      Finset.sum Finset.univ (fun a : Ω => LinearMap.trace Complex K (maps a X)) =
        LinearMap.trace Complex H X) }
let DensityH := { ρ : EndH //
  LinearMap.IsPositive ρ ∧ LinearMap.trace Complex H ρ = 1 }
let DensityK := { σ : EndK //
  LinearMap.IsPositive σ ∧ LinearMap.trace Complex K σ = 1 }
let OutputChoice :=
  Sum (Σ' (C : Type), (Function.Embedding C (List Bool)) × (Ω → C))
    (Sum (Σ' (A : Type), Fintype A × (Function.Embedding A (List Bool)) × (Ω → A)) String)
let Preparation :=
  (Ω → LinearMap (RingHom.id Complex) EndH EndK) ×
    (DensityH → Ω → Option DensityK)
let pushforward := fun (A : Type) (f : Ω → A) (p : Ω → Complex) (z : A) =>
  Finset.sum Finset.univ (fun a : Ω =>
    @ite Complex (f a = z) (Classical.propDecidable _) (p a) 0)
let OutputDeclaration :=
  Sum (Σ' (C : Type), (Function.Embedding C (List Bool)) × (Ω → C))
    (Sum (Σ' (A : Type), Fintype A × (Function.Embedding A (List Bool)) × (Ω → A) ×
      (DensityH → A → Complex)) (String × Preparation))
let ResourceInterface := Σ' (Operation : Type), (Operation → NNReal) × List Operation
let interfaceCost := fun (d : ResourceInterface) => (d.snd.2.map d.snd.1).sum
let Recording := List (List Bool × NNReal)
let written := fun (r : Recording) => (r.map Prod.fst).flatten
let formattingCharge := fun (r : Recording) => (r.map Prod.snd).sum
let recordingCharge := fun (r : Recording) =>
  (written r).length + formattingCharge r
fun I success failure _ declaredOutput declaredResourceInterfaces
    declaredVerificationInterface declaredFlagInterface outputFormatting flagFormatting =>
let declaredResourceCosts := fun (ρ : DensityH) (a : Ω) (j : Fin 17) =>
  Option.map interfaceCost (declaredResourceInterfaces ρ a j)
let declaredVerificationCost := fun (ρ : DensityH) (a : Ω) =>
  interfaceCost (declaredVerificationInterface ρ a)
let declaredSuccessFlagCost := fun (ρ : DensityH) (a : Ω) =>
  interfaceCost (declaredFlagInterface ρ a)
by
  classical
  let semantics := FiniteQuantumInstrument H K Ω I
  let branch : DensityH → Ω → EndK := fun ρ a => I.val a ρ.val
  let outcomeProbability := semantics.fst
  let conditionalState := semantics.snd.fst
  have hsem := semantics.snd.snd
  have hbranch : ∀ (ρ : DensityH) (a : Ω),
      LinearMap.IsPositive (branch ρ a) := by
    intro ρ a
    let X : Matrix (Fin 1) (Fin 1) EndH := fun _ _ => ρ.val
    have hρ := (LinearMap.posSemidef_toMatrix_iff bH).mpr ρ.property.1
    have hin : Matrix.PosSemidef (blockH 1 X) :=
      Matrix.PosSemidef.submatrix hρ Prod.snd
    have hout := I.property.1 a 1 X hin
    have hone := Matrix.PosSemidef.submatrix hout
      (fun i : Fin (Module.finrank Complex K) => ((0 : Fin 1), i))
    exact (LinearMap.posSemidef_toMatrix_iff bK).mp hone
  have hweight : ∀ (ρ : DensityH) (a : Ω),
      outcomeProbability ρ a = LinearMap.trace Complex K (branch ρ a) := hsem.1
  have hnonneg : ∀ (ρ : DensityH) (a : Ω), 0 ≤ outcomeProbability ρ a := by
    intro ρ a
    rw [hweight ρ a]
    exact LinearMap.IsPositive.trace_nonneg (hbranch ρ a)
  have hsum : ∀ ρ : DensityH,
      Finset.sum Finset.univ (outcomeProbability ρ) = 1 := by
    intro ρ
    change Finset.sum Finset.univ (fun a : Ω => outcomeProbability ρ a) = 1
    simp_rw [hweight ρ]
    exact (I.property.2 ρ.val).trans ρ.property.2
  have hupper : ∀ (ρ : DensityH) (a : Ω), (outcomeProbability ρ a).re ≤ 1 := by
    intro ρ a
    have hle := Finset.single_le_sum
      (fun b (_ : b ∈ (Finset.univ : Finset Ω)) =>
        (Complex.nonneg_iff.mp (hnonneg ρ b)).1) (Finset.mem_univ a)
    have hs : Finset.sum Finset.univ (fun b : Ω => (outcomeProbability ρ b).re) = 1 := by
      calc
        _ = Complex.reAddGroupHom (Finset.sum Finset.univ (outcomeProbability ρ)) :=
          (map_sum Complex.reAddGroupHom (outcomeProbability ρ) Finset.univ).symm
        _ = 1 := by rw [hsum ρ]; rfl
    exact hs ▸ hle
  let successProbability : DensityH → Complex := fun ρ => outcomeProbability ρ success
  let conditionalGuarantee : DensityH → DensityK → Prop := fun ρ σ =>
    σ.val = (successProbability ρ)⁻¹ • branch ρ success
  have hconditionalGuarantee : ∀ (ρ : DensityH) (σ : DensityK),
      0 < (successProbability ρ).re →
      conditionalState ρ success = Option.some σ → conditionalGuarantee ρ σ := by
    intro ρ σ hp hs
    have hn := hsem.2.1 ρ success hp
    change Option.map Subtype.val (conditionalState ρ success) =
      Option.some ((successProbability ρ)⁻¹ • branch ρ success) at hn
    rw [hs] at hn
    simp only [Option.map_some] at hn
    exact Option.some.inj hn
  let payload : Ω → List Bool := fun a => match declaredOutput with
    | Sum.inl c => c.snd.1 (c.snd.2 a)
    | Sum.inr (Sum.inl s) => s.snd.2.1 (s.snd.2.2 a)
    | Sum.inr (Sum.inr _) => []
  let outputDeclaration : OutputDeclaration := match declaredOutput with
    | Sum.inl c => Sum.inl c
    | Sum.inr (Sum.inl s) => Sum.inr (Sum.inl
        ⟨s.fst, s.snd.1, s.snd.2.1, s.snd.2.2,
          fun ρ z => pushforward s.fst s.snd.2.2 (outcomeProbability ρ) z⟩)
    | Sum.inr (Sum.inr registerName) =>
      Sum.inr (Sum.inr (registerName, I.val, conditionalState))
  let outputRecording : DensityH → Ω → Recording := fun ρ a =>
    outputFormatting ρ a ++ [(payload a, 0)]
  let flagRecording : DensityH → Ω → Recording := fun ρ a =>
    flagFormatting ρ a ++ [([decide (a = success)], 0)]
  let outputWritten : DensityH → Ω → List Bool := fun ρ a => written (outputRecording ρ a)
  let flagWritten : DensityH → Ω → List Bool := fun ρ a => written (flagRecording ρ a)
  let outputCost : DensityH → Ω → NNReal := fun ρ a => recordingCharge (outputRecording ρ a)
  let successFlagCost : DensityH → Ω → NNReal := fun ρ a =>
    declaredSuccessFlagCost ρ a + recordingCharge (flagRecording ρ a)
  let resourceCosts : DensityH → Ω → Fin 17 → Option NNReal := fun ρ a j =>
    if j = 16 then Option.some ((declaredResourceCosts ρ a j).getD 0 +
        (outputWritten ρ a).length + (flagWritten ρ a).length)
    else if j = 14 then Option.some ((declaredResourceCosts ρ a j).getD 0 +
        formattingCharge (outputRecording ρ a) + formattingCharge (flagRecording ρ a))
    else declaredResourceCosts ρ a j
  have written_append : ∀ (r : Recording) (bits : List Bool),
      written (r ++ [(bits, 0)]) = written r ++ bits := by
    intro r bits
    change (List.map Prod.fst (r ++ [(bits, 0)])).flatten =
      (List.map Prod.fst r).flatten ++ bits
    rw [List.map_append, List.flatten_append]
    simp only [List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil]
  have charge_bits : ∀ (r : Recording) (bits : List Bool),
      (bits.length : NNReal) ≤ recordingCharge (r ++ [(bits, 0)]) := by
    intro r bits
    change (bits.length : NNReal) ≤
      ((written (r ++ [(bits, 0)])).length : NNReal) + formattingCharge _
    rw [written_append, List.length_append, Nat.cast_add]
    exact le_trans (le_add_left (le_refl _)) (le_add_right (le_refl _))
  have houtputWritten : ∀ (ρ : DensityH) (a : Ω),
      outputWritten ρ a = written (outputFormatting ρ a) ++ payload a := by
    intro ρ a
    exact written_append _ _
  have hflagWritten : ∀ (ρ : DensityH) (a : Ω),
      flagWritten ρ a = written (flagFormatting ρ a) ++ [decide (a = success)] := by
    intro ρ a
    exact written_append _ _
  refine ⟨branch, outcomeProbability, conditionalState, successProbability,
    outputDeclaration, outputRecording, flagRecording, outputWritten, flagWritten, outputCost,
    declaredResourceInterfaces, declaredVerificationInterface, declaredFlagInterface,
    resourceCosts, declaredVerificationCost, successFlagCost,
    conditionalGuarantee, Option.none, ?_⟩
  refine ⟨?_, hbranch, hweight, hnonneg, hsum, hupper, ?_, ?_, ?_, rfl, ?_, ?_,
    ?_, ?_, ?_, ?_, houtputWritten, hflagWritten, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_,
    ?_, hconditionalGuarantee, rfl⟩
  · intro ρ a
    rfl
  · exact hsem.2.1
  · exact hsem.2.2
  · intro ρ
    rfl
  · cases declaredOutput with
    | inl c => trivial
    | inr s =>
      cases s with
      | inl a => exact fun _ _ => rfl
      | inr name => trivial
  · cases declaredOutput with
    | inl c => trivial
    | inr s =>
      cases s with
      | inl a => trivial
      | inr name =>
        exact ⟨fun _ _ => rfl, hsem.2.1, hsem.2.2⟩
  · intro ρ a
    rfl
  · intro ρ a
    rfl
  · intro ρ a
    rfl
  · intro ρ a
    rfl
  · cases declaredOutput with
    | inl c => exact ⟨c.snd.1.injective, houtputWritten⟩
    | inr s =>
      cases s with
      | inl a => exact ⟨a.snd.2.1.injective, houtputWritten⟩
      | inr name => trivial
  · intro ρ a
    rfl
  · intro ρ a
    exact le_refl _
  · intro ρ a
    exact charge_bits _ _
  · intro ρ a
    rfl
  · intro ρ a
    exact le_add_left (le_refl _)
  · intro ρ a
    exact le_trans (charge_bits (flagFormatting ρ a) [decide (a = success)])
      (le_add_left (le_refl _))
  · intro ρ a j
    rfl
  · intro ρ a
    rfl
  · intro ρ σ
    exact Iff.rfl

```

Immediate internal dependencies: FiniteQuantumInstrument.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/HeraldedVerificationContract.json), [proof](Proofs/HeraldedVerificationContract.lean), [compilation evidence](evidence/HeraldedVerificationContract-compile.json).

## FiniteKrausQuantumOperations: Finite Kraus quantum operations and the normalized Born outcome law

Main result; compiled and axiom-checked.

### Article

\begin{theorem}[Finite Kraus quantum operations]
Let $A,B,I$ be finite index sets. In the Hilbert spaces
$\mathbb C^A,\mathbb C^B$ with their orthonormal coordinate bases,
let $(M_i)_{i\in I}$ be a family of matrices representing linear maps
$\mathbb C^A\to\mathbb C^B$. If $\sum_iM_i^*M_i=I$, then
\[
 \Phi(X)=\sum_iM_iXM_i^*
\]
is completely positive and trace preserving: $\Phi\otimes\operatorname{id}_n$
preserves positive operators for every finite reference dimension $n$,
and $\operatorname{tr}\Phi(X)=\operatorname{tr}X$. It sends density operators
to density operators. For every input density operator $\rho$, the Born
weights $p_i=\operatorname{Re}\operatorname{tr}(M_i\rho M_i^*)$
are nonnegative and sum to one.
\end{theorem}

[Appendix A, Theorem A.1, p. 19, owner-requested quantum-foundations revision; english/quantum-foundations.tex. The original core at7d66f623ff4fb45163f11ce7e13ab5f98733b3d1 remains unchanged.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/main/english/s3-young-boundary-recovery.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: FiniteKrausQuantumOperations, Theorem A.1 (Finite Kraus quantum operations), Appendix A, page 19 of english/s3-young-boundary-recovery.pdf, https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/main/english/s3-young-boundary-recovery.pdf#page=19. Read page 19 directly with PyMuPDF and the complete matching english/quantum-foundations.tex. The local PDF SHA256 is 4d54bd712558e2e97f8333baf36cae5c9d1f00522d5ccd60341d1c445f05b4ee; the matching TeX SHA256 is da55c25d97720946b827d1004f806c51dafae7feca0b14bf25bb7202c6d9bfbe. Both match evidence/english-current.json. This is the owner-requested revised article, rather than the earlier 17-page frozen core. item.portal is null; no Alphabeta portal endpoint is substituted. Necessary sources were accessible locally; live remote URLs were not independently fetched.

Defect check: read the complete local counterpart of input.defectReport, source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567. It identifies no defective statement or required correction for this exact theorem. It explicitly records the quantum-foundations clarification and distinguishes supplier verification from verification of the physical instrument. No proof concern changes the theorem statement; no necessary correction is missing. Observed repository HEAD: 39ac3f457d0dcc68bb4f1310ccc4aa471a49fb89.

Owner convention: read source/quantum-foundations-direction.md and evidence/owner-quantum-foundations-extension.json, which identifies this owner-requested addition by item ID FiniteKrausQuantumOperations. No separately assigned owner-amendment request ID was supplied, and none is invented. The material clarification explicitly adopts finite-dimensional quantum mechanics, positive trace-one density operators, orthonormal coordinate bases, tensor composition, unitary evolution with ancillas, and Born/Kraus measurement interpretation as physical model conventions. It is not an article defect. The returned mathematical endpoint proves the consistency consequences of the stipulated Kraus formula; it does not derive the empirical Born postulate or assert noise resilience, decoder correctness, encoded distance or circuit-level fault tolerance. Only Theorem A.1 is translated; Example A.2 and the printed proof are excluded.

Translation: A, B and I are arbitrary finite index types, including empty ones; no nonemptiness or normalization beyond the printed Kraus-completeness hypothesis is added. M i has output rows B and input columns A. Matrix.conjTranspose is the Hilbert adjoint in the stipulated orthonormal bases. The local decidable-equality instance is obtained by classical choice, not assumed as an extra mathematical hypothesis. Complex.partialOrder fixes the standard real-nonnegative complex order needed by Matrix.PosSemidef. S3PhysicslibCompat.ofKraus M M is the complex-linear map X ↦ sum_i M_i X M_i*. Its IsCompletelyPositive definition quantifies over every n : Nat and every positive semidefinite matrix on A × Fin n; amplify acts on the data indices while leaving the reference indices untouched. The already compiled amplify_kronecker and amplify_ofKraus declarations identify this block formula with tensoring the channel by the reference identity. IsTracePreserving quantifies over every input matrix, without a positivity assumption. The remaining conjunct explicitly preserves positive trace-one density operators and states nonnegativity and normalization of every real Born weight. No individual article proof step is added as an endpoint.

Actual Lean connection: imported only the configured, already compiled Proofs.PhyslibCompat.Kraus module; source SHA256 58e2a27dcc5cd997c65afd4a16c9b7825483c4a3bb1cd09185a78bbb08883a66. The compatible port attributes Alex Meiburg and leanprover-community/physlib revision 1b49d81f276190985bdbfa272af364e2db43965d, QuantumInfo/Channels/MatrixMap.lean and QuantumInfo/Channels/Unbundled.lean, Apache-2.0, as recorded in vendor/physlib-compat/README.md and LICENSE. This is actual use of its ported definitions and theorems, not a claimed import of the incompatible complete upstream package. The endpoint connection check uses exactly S3PhysicslibCompat.ofKraus_isCompletelyPositive, ofKraus_isTracePreserving, ofKraus_density and kraus_outcome_law. Mathlib is the supplied compiled pin 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. No Xiao result is needed or claimed as a supplier for this endpoint.

Validation: EndpointCheck.lean defines the exact returned Prop under internal ID FiniteKrausQuantumOperations and checks its connection to those existing results. The final shared-slot compilation exited 0, with no warnings or errors. Both the endpoint expression and the connection theorem have only propext, Classical.choice and Quot.sound in their axiom audits. The first elaboration exposed missing scoped complex-order and local decidability instances; the final expression makes the complex order explicit and the connection proof obtains decidability classically. All Lean checks used the required compile-with-slot.sh, shared lock /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, timeout --kill-after=8s 180s after acquiring the slot, Lean v4.36.0-rc2 and -j1. No memory failure, compiler timeout or separate slot-wait expiry occurred. No upstream rebuild, new prerequisite, new axiom, sorry or native_decide was introduced. context.feedback is empty. value is null because the selected endpoint is a theorem. All writes are in the temporary workspace; no agents or remote modifications were used. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem FiniteKrausQuantumOperations : letI : PartialOrder Complex := Complex.partialOrder
∀ (A B I : Type) [Fintype A] [Fintype B] [Fintype I],
  letI : DecidableEq A := Classical.typeDecidableEq A
  ∀ (M : I → Matrix B A Complex),
    Finset.sum Finset.univ (fun i => Matrix.conjTranspose (M i) * M i) =
      (1 : Matrix A A Complex) →
    let Φ := S3PhysicslibCompat.ofKraus M M
    S3PhysicslibCompat.IsCompletelyPositive Φ ∧
    S3PhysicslibCompat.IsTracePreserving Φ ∧
    (∀ ρ : Matrix A A Complex,
      Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
      (Matrix.PosSemidef (Φ ρ) ∧ Matrix.trace (Φ ρ) = 1) ∧
      (∀ i : I, 0 ≤ Complex.re
        (Matrix.trace (M i * ρ * Matrix.conjTranspose (M i)))) ∧
      Finset.sum Finset.univ (fun i => Complex.re
        (Matrix.trace (M i * ρ * Matrix.conjTranspose (M i)))) = 1)
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixTraceCyclicity, MathlibMatrixPositiveCongruence, MathlibMatrixKroneckerComposition, MathlibMatrixKroneckerAdjoint (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/FiniteKrausQuantumOperations.json), [proof](Proofs/FiniteKrausQuantumOperations.lean), [compilation evidence](evidence/FiniteKrausQuantumOperations-compile.json).

## PhysicalInstrumentQuantumMechanicsConnection: The actual thirteen-edge instrument satisfies the quantum-mechanical channel and Born contracts

Main result; pending.

### Article

\begin{example}[The constructed physical instrument is a quantum operation]
Take the complete family of preverification abort and terminal operators
from Section 4. Their Kraus-completeness theorem supplies precisely the
hypothesis above, so this family gives a valid quantum instrument on the
entire thirteen-edge register. In particular, on encoded input
$V_G\rho V_G^*$ the accepted record $r$ has Born weight
$\operatorname{Re}\operatorname{tr}(K_r\rho K_r^*)/9$ and unnormalized output
$V_MK_r\rho K_r^*V_M^*/9$. Summing those accepted weights gives $1/9$.
The other physical records account for the remaining probability.
\end{example}

[Appendix A, Example A.2, p. 19, owner-requested quantum-foundations revision; english/quantum-foundations.tex. Its full proof is the final paragraph on p. 19.](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/main/english/s3-young-boundary-recovery.pdf)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

Translation source: article. Article endpoint: PhysicalInstrumentQuantumMechanicsConnection, Appendix A, Example A.2 (The constructed physical instrument is a quantum operation), page 19 of english/s3-young-boundary-recovery.pdf, https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/main/english/s3-young-boundary-recovery.pdf#page=19 . Read page 19 directly with PyMuPDF and the complete matching english/quantum-foundations.tex. PDF SHA256 4d54bd712558e2e97f8333baf36cae5c9d1f00522d5ccd60341d1c445f05b4ee; foundations TeX SHA256 da55c25d97720946b827d1004f806c51dafae7feca0b14bf25bb7202c6d9bfbe. These match evidence/english-current.json. Also read english/complete-instrument.tex and the necessary physical graph, encoding, check, branch and logical-coset definitions in english/physical-construction.tex and english/diagram-maps.tex. Only Example A.2 is translated: neither Theorem A.1 nor individual steps of the printed proof are appended as endpoints. item.portal is null; no Alphabeta portal endpoint is substituted. The necessary sources were accessible locally; the live remote URLs were not independently fetched. Observed project HEAD was 39ac3f457d0dcc68bb4f1310ccc4aa471a49fb89.

Defect check: read the complete local counterpart of input.defectReport, source/status-and-corrections.md, SHA256 bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567, and the relevant construction review research/construction/ENGLISH_REVIEW.md. There is no reported defective statement or missing necessary correction for this exact example. The distinction between the abstract joint-projector completion and the counted verifier completion is preserved. No proof concern changes the endpoint.

Owner convention: read source/quantum-foundations-direction.md (SHA256 a912c7a828f987efefaff4c9a45cd4cb65c1974e07c00d3da4389e65d26b4df0), evidence/owner-quantum-foundations-extension.json and the admission checkpoint. The material clarification explicitly adopts finite-dimensional quantum mechanics: orthonormal coordinate bases, tensor composition, positive trace-one density operators, unitary evolution with initialized ancillas, and the Born/Kraus interpretation. These are physical model conventions, not consequences of subgroup algebra or new Lean axioms. The owner extension identifies this result by ID PhysicalInstrumentQuantumMechanicsConnection; no separately assigned amendment request ID is supplied, and none is invented. This example is present in the revised canonical article itself; its statement is not amended here, and the owner clarification is not classified as an article defect.

Translation conventions: G is the actual permutation group Equiv.Perm (Fin 3), composed right to left; article labels 1,2,3 become 0,1,2. H is exactly {1,(0 1)}, with representatives {1,(1 2),(0 2)}. K r is the Hilbert adjoint of the inclusion h ↦ h*r, hence records the right coset H*r. E contains nine horizontal and four vertical edges; Sum.inr (x,y) denotes article v_(x+1,y). C=E→G is the entire thirteen-edge orthonormal configuration basis, without an off-code restriction. VG and VM are exactly the potential-sum encodings with amplitudes 1/216 and 1/72, and VM restricts the two top potentials to H. The actual incident-edge gauge actions, six oriented flux words, six subgroup averages, and three top membership projectors define the fifteen output checks. Matrix rows are outputs, columns are inputs, and Matrix.conjTranspose is the complex Hilbert adjoint. The local classical decidability instance adds no mathematical hypothesis. Complex.partialOrder fixes the real-nonnegative complex order used by Matrix.PosSemidef.

The physical family is precisely Section 4's abstract completion: AbortPair is the three failure-bit pairs other than (0,0); its product with R gives the nine preverification abort records. The other summand of Record contains every pair (r,κ), including zero-probability terminal leaves. Its operator is terminal κ * D r. The terminal product uses every output check exactly once and bit zero means pass. Only κ=0 is accepted. All finite configuration domains, record families, sums and filters stay symbolic. No arbitrary replacement family or assumed completeness hypothesis is used. In particular this is not a substitution of the possibly different rejected maps of the counted microscopic verifier.

Φ is the sum of these physical Kraus congruences. Its CP, TP, density-preservation and normalized nonnegative Born-weight conclusions express that this exact family is a valid full-register instrument; each individual branch is also explicitly CP. On every logical density matrix ρ, encoded=VG*ρ*VG-adjoint. Each actual accepted physical branch has exactly (1/9) times the encoded logical output VM*(K r*ρ*K r-adjoint)*VM-adjoint. Its real trace is the printed logical Born weight divided by 9. Their sum is 1/9; the complementary set of physical records has weight 8/9, spelling out the article's remaining probability. No normalization or conditional output is assigned to a zero-weight record. No encoded-distance, decoder-correctness, noisy-verifier, noise-resilience or circuit-level fault-tolerance claim is added. These operations and terminal checks are ideal, within the declared physical model.

Lean validation: EndpointCheck.lean defines exactly the returned Prop expression under the internal declaration name PhysicalInstrumentQuantumMechanicsConnection. The mandated shared-slot compilation exited 0 without warnings or errors, and its axiom audit reports only propext, Classical.choice and Quot.sound. A small symbolic example also checks the channel connection to the already compiled S3PhysicslibCompat.kraus_channel; no concrete physical-instrument proof is claimed by this statement check, and value=null because this endpoint is a theorem. Every Lean invocation used compile-with-slot.sh with /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, timeout --kill-after=8s 180s after slot acquisition, Lean v4.36.0-rc2 and -j1. No failed elaboration, memory failure, compiler timeout or separate slot-wait expiry occurred. context.feedback is empty. No new prerequisite ID, plan change, sorry, new axiom, native_decide or upstream rebuild was introduced.

Imports are Mathlib.GroupTheory.Perm.Fin and the already compiled Proofs.PhyslibCompat.Kraus. The latter supplies the actual ofKraus, IsCompletelyPositive and IsTracePreserving definitions and the checked symbolic channel theorem; source SHA256 58e2a27dcc5cd997c65afd4a16c9b7825483c4a3bb1cd09185a78bbb08883a66. Its provenance is the Alex Meiburg Physlib compatibility port from leanprover-community/physlib revision 1b49d81f276190985bdbfa272af364e2db43965d, QuantumInfo/Channels/MatrixMap.lean and QuantumInfo/Channels/Unbundled.lean, Apache-2.0, as recorded in vendor/physlib-compat/README.md and LICENSE. The incompatible full upstream package is not claimed as imported. Mathlib's manifest pin is 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. The physical setup follows the supplied CompletePhysicalQuantumInstrument translation, with the logical and encoding definitions shared by the other registered dependencies. No Xiao theorem is needed or claimed as a supplier for this statement elaboration. All written artifacts, including EndpointCheck.lean and EndpointCheck.log, are confined to this temporary workspace; no agents were spawned and no remote repository was modified. [Defect report](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/source/status-and-corrections.md).

```lean
theorem PhysicalInstrumentQuantumMechanicsConnection : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
letI : PartialOrder Complex := Complex.partialOrder
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
let B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
let avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
let membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
let outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix C G Complex := fun c g =>
  (1 / 216 : Complex) *
    Finset.sum Finset.univ (fun q : Q => if c = z g q then 1 else 0)
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let Operator := Matrix C C Complex
let J : R → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * Subtype.val r then 1 else 0
let K : R → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let cosetProjector : R → Operator := fun r out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset (Subtype.val r)
  then 1 else 0
let binary : Fin 2 → Fin 3 → Operator := fun i x =>
  if i = 0 then membership x else 1 - membership x
let preverification : (Fin 2 × Fin 2) → R → Operator := fun ij r =>
  binary ij.1 0 * binary ij.2 1 * cosetProjector r
let boundaryAction : G → C → C := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let D : R → Operator := fun r =>
  T (Subtype.val r) * cosetProjector r * membership 1 * membership 0
let checkOrder : List O :=
  List.flatten (List.ofFn (fun x : Fin 3 =>
    List.ofFn (fun y : Fin 2 => (Sum.inl (Sum.inl (x, y)) : O)))) ++
  List.flatten (List.ofFn (fun x : Fin 2 =>
    List.ofFn (fun y : Fin 3 => (Sum.inl (Sum.inr (x, y)) : O)))) ++
  List.ofFn (fun x : Fin 3 => (Sum.inr x : O))
let TerminalRecord := O → Fin 2
let terminal : TerminalRecord → Operator := fun κ =>
  List.prod (List.map (fun i =>
    if κ i = 0 then outputChecks i else 1 - outputChecks i) checkOrder)
let abortPairs : Finset (Fin 2 × Fin 2) :=
  Finset.filter (fun ij => ij ≠ (0, 0)) Finset.univ
let AbortPair := {ij : Fin 2 × Fin 2 // ij ∈ abortPairs}
let Record := Sum (AbortPair × R) (R × TerminalRecord)
let physical : Record → Operator := fun rec =>
  match rec with
  | Sum.inl p => preverification (Subtype.val p.1) p.2
  | Sum.inr p => terminal p.2 * D p.1
let acceptedRecord : R → Record := fun r => Sum.inr (r, fun _ => 0)
let isAccepted : Record → Prop := fun rec =>
  match rec with
  | Sum.inl _ => False
  | Sum.inr p => p.2 = (fun _ => 0)
let branch : Record → Operator → Operator := fun rec σ =>
  physical rec * σ * Matrix.conjTranspose (physical rec)
let weight : Record → Operator → Real := fun rec σ =>
  Complex.re (Matrix.trace (branch rec σ))
let Φ := S3PhysicslibCompat.ofKraus physical physical
S3PhysicslibCompat.IsCompletelyPositive Φ ∧
S3PhysicslibCompat.IsTracePreserving Φ ∧
(∀ rec : Record,
  S3PhysicslibCompat.IsCompletelyPositive
    (S3PhysicslibCompat.ofKraus (fun _ : Unit => physical rec)
      (fun _ : Unit => physical rec))) ∧
(∀ σ : Operator, Matrix.PosSemidef σ → Matrix.trace σ = 1 →
  (Matrix.PosSemidef (Φ σ) ∧ Matrix.trace (Φ σ) = 1) ∧
  (∀ rec : Record, Matrix.PosSemidef (branch rec σ) ∧ 0 ≤ weight rec σ) ∧
  Finset.sum Finset.univ (fun rec : Record => weight rec σ) = 1) ∧
(∀ ρ : Matrix G G Complex, Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
  let encoded := VG * ρ * Matrix.conjTranspose VG
  (∀ r : R,
    branch (acceptedRecord r) encoded =
      (1 / 9 : Complex) •
        (VM * (K r * ρ * Matrix.conjTranspose (K r)) * Matrix.conjTranspose VM) ∧
    weight (acceptedRecord r) encoded =
      Complex.re (Matrix.trace (K r * ρ * Matrix.conjTranspose (K r))) / 9) ∧
  Finset.sum Finset.univ (fun r : R => weight (acceptedRecord r) encoded) =
    (1 / 9 : Real) ∧
  Finset.sum (Finset.filter (fun rec : Record => ¬ isAccepted rec) Finset.univ)
    (fun rec => weight rec encoded) = (8 / 9 : Real))

```

Immediate internal dependencies: FiniteKrausQuantumOperations, CompletePhysicalQuantumInstrument, ParallelProtectedEndpointPrototypeWithHonestCost, LocalChecksSpecifyExactlyTheEndpointCodes, RefinementToTheDesiredInstrument.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMatrixTraceCyclicity, MathlibMatrixAdjointProduct (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [reviewed translation](translations/PhysicalInstrumentQuantumMechanicsConnection.json), [proof](Proofs/PhysicalInstrumentQuantumMechanicsConnection.lean), [compilation evidence](evidence/PhysicalInstrumentQuantumMechanicsConnection-compile.json).
