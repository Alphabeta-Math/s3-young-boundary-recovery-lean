import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots

set_option maxHeartbeats 2000000

/- Checked in FinalCheck.lean through the prescribed shared compilation slot,
Lean v4.36.0-rc2, -j1, compiler timeout 180s after slot acquisition, exit 0.
The exact reviewed endpoint and all five configured MackeyDiagrams imports
were included. #print axioms endpoint reported only propext, Classical.choice,
and Quot.sound. Build output is retained in final-build.log. All imported
artifacts are the existing project dependencies or pinned Mathlib; no additional
compiled import closure or external adapter is needed. -/
/- Provenance for TwoEdgeErasureGraphProperties:
Article: english/physical-construction.tex, Theorem 3.9 proof, lines 242–255,
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/physical-construction.tex#L242
The source/status-and-corrections.md and relevant ENGLISH_REVIEW.md and
formalization-route-notes.md passages were checked: no defect affects this
endpoint. The coordinator's explicitly permitted route-certificate adaptation
is explained below. The source's shortest-path argument is expressed by three
column cuts; its cardinality hypotheses remain explicit throughout.

The supplied route has no registered suppliers and externalLeanVerifications is
empty. Thus no conditional or different-version external result is assumed.
Searched the pinned Mathlib graph connectivity and finite-set sources. The
baseline is Mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 (Apache-2.0),
https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22
with Lean v4.36.0-rc2. Standard baseline reachability is used to concatenate and
reverse the certified routes and to induct over walks. The finite cardinality
argument is local. No non-baseline external proof is used; all declarations
in this namespace are internal helper code, with no new prerequisite IDs.
The endpoint uses complement_connected and small_no_path; these use only the
explicit route certificates, cut_crossing, and the local cardinality/walk
lemmas below. No native_decide, group-configuration enumeration, or upstream
rebuild is involved. -/
namespace Erasure13
abbrev Vertex := Sum (Fin 2) (Fin 2 × Fin 3)
abbrev Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
def L : Vertex := Sum.inl 0
def R : Vertex := Sum.inl 1
def src : Edge → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
      if x = 0 then L
      else if x = 1 then Sum.inr (0, y)
      else Sum.inr (1, y)
  | Sum.inr (x, y) => Sum.inr (x, Fin.castSucc y)
def tgt : Edge → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
      if x = 0 then Sum.inr (0, y)
      else if x = 1 then Sum.inr (1, y)
      else R
  | Sum.inr (x, y) => Sum.inr (x, Fin.succ y)
def graph (T : Finset Edge) : SimpleGraph Vertex :=
  SimpleGraph.fromRel (fun u v => ∃ e ∈ T, src e = u ∧ tgt e = v)

/- The coordinator permits a finite adaptation of the printed row argument.
The following table gives three edge-disjoint routes from L to each vertex.
They use the same horizontal rows and vertical attachments as the article,
including a detour through R when needed. This strengthens the row-case
argument to reusable witnesses; no deleted support or group configuration is
enumerated. The kernel checks incidence and disjointness of these short lists.
The second half uses the article's three-column lower bound as explicit cuts.
No numbered Alphabeta Math steps or external proof suppliers were supplied. -/
def valid (u v : Vertex) : List (Edge × Vertex) → Bool
  | [] => decide (u = v)
  | (e,w) :: p => decide (u ≠ w ∧
      ((src e = u ∧ tgt e = w) ∨ (src e = w ∧ tgt e = u))) && valid w v p

def edgeSet (p : List (Edge × Vertex)) : Finset Edge := (p.map Prod.fst).toFinset

def routes (v : Vertex) (i : Fin 3) : List (Edge × Vertex) :=
  match v, i.val with
  | (.inl 0), 0 => []
  | (.inl 0), 1 => []
  | (.inl 0), 2 => []
  | (.inl 1), 0 => [((.inl (0, 0)), (.inr (0, 0))), ((.inl (1, 0)), (.inr (1, 0))), ((.inl (2, 0)), (.inl 1))]
  | (.inl 1), 1 => [((.inl (0, 1)), (.inr (0, 1))), ((.inl (1, 1)), (.inr (1, 1))), ((.inl (2, 1)), (.inl 1))]
  | (.inl 1), 2 => [((.inl (0, 2)), (.inr (0, 2))), ((.inl (1, 2)), (.inr (1, 2))), ((.inl (2, 2)), (.inl 1))]
  | (.inr (0, 0)), 0 => [((.inl (0, 0)), (.inr (0, 0)))]
  | (.inr (0, 0)), 1 => [((.inl (0, 1)), (.inr (0, 1))), ((.inr (0, 0)), (.inr (0, 0)))]
  | (.inr (0, 0)), 2 => [((.inl (0, 2)), (.inr (0, 2))), ((.inl (1, 2)), (.inr (1, 2))), ((.inl (2, 2)), (.inl 1)), ((.inl (2, 0)), (.inr (1, 0))), ((.inl (1, 0)), (.inr (0, 0)))]
  | (.inr (0, 1)), 0 => [((.inl (0, 1)), (.inr (0, 1)))]
  | (.inr (0, 1)), 1 => [((.inl (0, 0)), (.inr (0, 0))), ((.inr (0, 0)), (.inr (0, 1)))]
  | (.inr (0, 1)), 2 => [((.inl (0, 2)), (.inr (0, 2))), ((.inr (0, 1)), (.inr (0, 1)))]
  | (.inr (0, 2)), 0 => [((.inl (0, 2)), (.inr (0, 2)))]
  | (.inr (0, 2)), 1 => [((.inl (0, 1)), (.inr (0, 1))), ((.inr (0, 1)), (.inr (0, 2)))]
  | (.inr (0, 2)), 2 => [((.inl (0, 0)), (.inr (0, 0))), ((.inl (1, 0)), (.inr (1, 0))), ((.inl (2, 0)), (.inl 1)), ((.inl (2, 2)), (.inr (1, 2))), ((.inl (1, 2)), (.inr (0, 2)))]
  | (.inr (1, 0)), 0 => [((.inl (0, 0)), (.inr (0, 0))), ((.inl (1, 0)), (.inr (1, 0)))]
  | (.inr (1, 0)), 1 => [((.inl (0, 1)), (.inr (0, 1))), ((.inl (1, 1)), (.inr (1, 1))), ((.inr (1, 0)), (.inr (1, 0)))]
  | (.inr (1, 0)), 2 => [((.inl (0, 2)), (.inr (0, 2))), ((.inl (1, 2)), (.inr (1, 2))), ((.inl (2, 2)), (.inl 1)), ((.inl (2, 0)), (.inr (1, 0)))]
  | (.inr (1, 1)), 0 => [((.inl (0, 1)), (.inr (0, 1))), ((.inl (1, 1)), (.inr (1, 1)))]
  | (.inr (1, 1)), 1 => [((.inl (0, 0)), (.inr (0, 0))), ((.inl (1, 0)), (.inr (1, 0))), ((.inr (1, 0)), (.inr (1, 1)))]
  | (.inr (1, 1)), 2 => [((.inl (0, 2)), (.inr (0, 2))), ((.inl (1, 2)), (.inr (1, 2))), ((.inr (1, 1)), (.inr (1, 1)))]
  | (.inr (1, 2)), 0 => [((.inl (0, 2)), (.inr (0, 2))), ((.inl (1, 2)), (.inr (1, 2)))]
  | (.inr (1, 2)), 1 => [((.inl (0, 1)), (.inr (0, 1))), ((.inl (1, 1)), (.inr (1, 1))), ((.inr (1, 1)), (.inr (1, 2)))]
  | (.inr (1, 2)), 2 => [((.inl (0, 0)), (.inr (0, 0))), ((.inl (1, 0)), (.inr (1, 0))), ((.inl (2, 0)), (.inl 1)), ((.inl (2, 2)), (.inr (1, 2)))]
  | _, _ => []

lemma routes_valid : ∀ v i, valid L v (routes v i) = true := by decide

lemma routes_disjoint : ∀ v (i j : Fin 3), i ≠ j →
    Disjoint (edgeSet (routes v i)) (edgeSet (routes v j)) := by decide

lemma edgeSet_cons (e : Edge) (w : Vertex) (p : List (Edge × Vertex)) :
    edgeSet ((e,w)::p) = insert e (edgeSet p) := by simp [edgeSet]

lemma valid_reachable (T : Finset Edge) (u v : Vertex) (p : List (Edge × Vertex))
    (hp : valid u v p = true) (ht : edgeSet p ⊆ T) : (graph T).Reachable u v := by
  induction p generalizing u with
  | nil =>
      simp only [valid, decide_eq_true_eq] at hp
      subst v
      exact .rfl
  | cons a p ih =>
      rcases a with ⟨e,w⟩
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hp
      have he : e ∈ T := ht (by simp [edgeSet])
      have htail : edgeSet p ⊆ T := by
        intro d hd
        exact ht (by simpa [edgeSet_cons] using Finset.mem_insert_of_mem hd)
      have ha : (graph T).Adj u w := by
        refine ⟨hp.1.1, ?_⟩
        rcases hp.1.2 with h | h
        · exact Or.inl ⟨e, he, h⟩
        · exact Or.inr ⟨e, he, h⟩
      exact ha.reachable.trans (ih w hp.2 htail)

lemma card_three {α : Type*} [DecidableEq α] (S : Finset α) (a b c : α)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ S.card := by
  have hh : ({a,b,c} : Finset α) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a,b,c} : Finset α).card = 3 := by simp [hab,hac,hbc]
  rw [← hcard]
  exact Finset.card_le_card hh

lemma intact_route (v : Vertex) (S : Finset Edge) (hs : S.card ≤ 2) :
    ∃ i : Fin 3, Disjoint (edgeSet (routes v i)) S := by
  classical
  by_contra h
  have hx : ∀ i : Fin 3, ∃ e, e ∈ edgeSet (routes v i) ∧ e ∈ S := by
    intro i
    have hi : ¬ Disjoint (edgeSet (routes v i)) S := fun hi => h ⟨i,hi⟩
    simp only [Finset.disjoint_left, not_forall, not_not] at hi
    obtain ⟨e,he,hS⟩ := hi
    exact ⟨e,he,hS⟩
  obtain ⟨a,ha,haS⟩ := hx 0
  obtain ⟨b,hb,hbS⟩ := hx 1
  obtain ⟨c,hc,hcS⟩ := hx 2
  have hab : a ≠ b := by
    intro he; subst b
    exact (Finset.disjoint_left.mp (routes_disjoint v 0 1 (by decide))) ha hb
  have hac : a ≠ c := by
    intro he; subst c
    exact (Finset.disjoint_left.mp (routes_disjoint v 0 2 (by decide))) ha hc
  have hbc : b ≠ c := by
    intro he; subst c
    exact (Finset.disjoint_left.mp (routes_disjoint v 1 2 (by decide))) hb hc
  have := card_three S a b c haS hbS hcS hab hac hbc
  omega

lemma complement_connected (S : Finset Edge) (hs : S.card ≤ 2) :
    (graph (Finset.univ \ S)).Connected := by
  have hr : ∀ v, (graph (Finset.univ \ S)).Reachable L v := by
    intro v
    obtain ⟨i,hi⟩ := intact_route v S hs
    apply valid_reachable _ L v (routes v i) (routes_valid v i)
    intro e he
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hS =>
      Finset.disjoint_left.mp hi he hS⟩
  exact { preconnected := fun u v => (hr u).symm.trans (hr v), nonempty := ⟨L⟩ }

-- The cut at x separates columns ≤ x from columns > x.
def column : Vertex → ℕ
  | .inl b => if b = 0 then 0 else 3
  | .inr (x,_) => x.val + 1

def side (x : Fin 3) (v : Vertex) : Bool := decide (column v ≤ x.val)

lemma cut_crossing : ∀ (x : Fin 3) (e : Edge),
    side x (src e) ≠ side x (tgt e) → ∃ y, e = Sum.inl (x,y) := by decide

lemma side_L : ∀ x : Fin 3, side x L = true := by decide
lemma side_R : ∀ x : Fin 3, side x R = false := by decide

lemma reachable_preserves (T : Finset Edge) (f : Vertex → Bool)
    (hf : ∀ e ∈ T, f (src e) = f (tgt e)) {u v : Vertex}
    (h : (graph T).Reachable u v) : f u = f v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons u w v ha p ih =>
      have heq : f u = f w := by
        rcases ha.2 with ⟨e,he,hu,hw⟩ | ⟨e,he,hw,hu⟩
        · simpa [hu,hw] using hf e he
        · simpa [hu,hw] using (hf e he).symm
      exact heq.trans ih

lemma reachable_crosses (S : Finset Edge) (h : (graph S).Reachable L R)
    (x : Fin 3) : ∃ y : Fin 3, Sum.inl (x,y) ∈ S := by
  by_contra hn
  have hf : ∀ e ∈ S, side x (src e) = side x (tgt e) := by
    intro e he
    by_contra hh
    obtain ⟨y,rfl⟩ := cut_crossing x e hh
    exact hn ⟨y,he⟩
  have := reachable_preserves S (side x) hf h
  rw [side_L,side_R] at this
  cases this

lemma small_no_path (S : Finset Edge) (hs : S.card ≤ 2) :
    ¬ (graph S).Reachable L R := by
  intro h
  obtain ⟨y₀,h₀⟩ := reachable_crosses S h 0
  obtain ⟨y₁,h₁⟩ := reachable_crosses S h 1
  obtain ⟨y₂,h₂⟩ := reachable_crosses S h 2
  have hh := card_three S _ _ _ h₀ h₁ h₂ (by simp) (by simp) (by simp)
  omega
end Erasure13


theorem TwoEdgeErasureGraphProperties : (
let Vertex := Sum (Fin 2) (Fin 2 × Fin 3)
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
) :=
(by
  change ∀ S : Finset Erasure13.Edge, S.card ≤ 2 →
    (Erasure13.graph (Finset.univ \ S)).Connected ∧
    ¬ (Erasure13.graph S).Reachable Erasure13.L Erasure13.R
  intro S hs
  exact ⟨Erasure13.complement_connected S hs, Erasure13.small_no_path S hs⟩)
