module

public import DCH.Merger.ShadowTest
public import DCH.Splitter
import Mathlib.Tactic

/-! # Prefix and suffix colors before a site's polarity is known

Concavity orders the extrapolated outgoing support lines to the left of all
candidate columns and the incoming supports to the right. Consequently the
two constant-neighbor tests define legal splitter colors even for a candidate
whose vertical alignment is inverted.
-/

@[expose] public section
noncomputable section
namespace DCH
open Set

theorem rightShadowTest_prefix {S : Finset Point} {a b : Point} (ra : VertexRays S a)
    (rb : VertexRays S b) (order : a.1 < b.1) (exit : Point) :
    rightShadowTest rb exit → rightShadowTest ra exit := by
  intro h
  by_cases behind : a.1 ≤ exit.1
  · exact .inl behind
  rcases h with reaches | ⟨n,hn,bound⟩
  · exact (behind (order.le.trans reaches)).elim
  have bmem := upperVertices_subset _ rb.vertex
  have amem := upperVertices_subset _ ra.vertex
  have ha := ra.rightEdge
  have hb := rb.rightEdge
  cases hm : ra.toRight with
  | none =>
    rw [hm] at ha
    exact (order.not_ge (ha b bmem)).elim
  | some m =>
    rw [hm] at ha
    rw [hn] at hb
    have s₁ := (dual_le_right order m).mp (ha.2 b bmem)
    have s₂ := (dual_le_left order n).mp (hb.2 a amem)
    have anchor := hb.2 a amem
    unfold dual at anchor
    refine .inr ⟨m,hm,?_⟩
    have prod := mul_nonneg (sub_nonneg.mpr (s₂.trans s₁)) (sub_nonneg.mpr (le_of_not_ge behind))
    nlinarith

theorem leftShadowTest_suffix {S : Finset Point} {a b : Point} (ra : VertexRays S a)
    (rb : VertexRays S b) (order : a.1 < b.1) (exit : Point) :
    leftShadowTest ra exit → leftShadowTest rb exit := by
  intro h
  by_cases behind : exit.1 ≤ b.1
  · exact .inl behind
  rcases h with reaches | ⟨m,hm,bound⟩
  · exact (behind (reaches.trans order.le)).elim
  have bmem := upperVertices_subset _ rb.vertex
  have amem := upperVertices_subset _ ra.vertex
  have ha := ra.leftEdge
  have hb := rb.leftEdge
  cases hn : rb.toLeft with
  | none =>
    rw [hn] at hb
    exact (order.not_ge (hb a amem)).elim
  | some n =>
    rw [hm] at ha
    rw [hn] at hb
    have s₁ := (dual_le_right order m).mp (ha.2 b bmem)
    have s₂ := (dual_le_left order n).mp (hb.2 a amem)
    have anchor := ha.2 b bmem
    unfold dual at anchor
    refine .inr ⟨n,hn,?_⟩
    have prod := mul_nonneg (sub_nonneg.mpr (s₂.trans s₁)) (sub_nonneg.mpr (le_of_not_ge behind))
    nlinarith

namespace Merger

/-- A real candidate retained by a site's splitter. -/
structure SiteInput (S : Finset Point) where
  p : Point
  ray : VertexRays S p

/-- Equality and inverted boundaries give an absent facing color. -/
def siteRed {S} (exit : Option Point) (c : SiteInput S) : Prop :=
  ∃ z ∈ exit, rightShadowTest c.ray z

def siteBlue {S} (exit : Option Point) (c : SiteInput S) : Prop :=
  ∃ z ∈ exit, leftShadowTest c.ray z

private theorem red_prefix {S} {a b : SiteInput S} (ord : a.p.1 < b.p.1) (exit : Option Point)
    (hb : siteRed exit b) : siteRed exit a := by
  obtain ⟨p,hp,h⟩ := hb
  exact ⟨p,hp,rightShadowTest_prefix a.ray b.ray ord p h⟩

private theorem blue_suffix {S} {a b : SiteInput S} (ord : a.p.1 < b.p.1) (exit : Option Point)
    (ha : siteBlue exit a) : siteBlue exit b := by
  obtain ⟨p,hp,h⟩ := ha
  exact ⟨p,hp,leftShadowTest_suffix a.ray b.ray ord p h⟩

open scoped Classical

private theorem prefix_count {α : Type*} (L : List α) (test : α → Prop)
    (ord : L.Pairwise (fun a b => test b → test a)) (i : ℕ) (hi : i < L.length) :
    test L[i] ↔ i < (L.filter (fun a => decide (test a))).length := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    obtain ⟨h,rest⟩ := List.pairwise_cons.mp ord
    by_cases yes : test a
    · cases i with
      | zero => simp [yes]
      | succ i => simpa [yes] using ih rest i (by simpa using hi)
    · have empty : L.filter (fun a => decide (test a)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        simpa using fun x => yes (h b hb x)
      have no (i : ℕ) (hi : i < (a::L).length) : ¬ test (a::L)[i] := by
        intro ok
        rcases List.mem_cons.mp (List.getElem_mem hi) with eq|mem
        · exact yes (eq ▸ ok)
        · exact yes (h _ mem ok)
      simp [yes,empty,no i hi]

/-- Realizing the two geometric predicates as a protected coloring permits
the same splitter search for either polarity and at an inverted candidate. -/
theorem site_coloring {S : Finset Point} (L : List (SiteInput S))
    (ord : L.Pairwise (fun a b => a.p.1 < b.p.1)) (left right : Option Point) :
    ∃ c : ProtectedColoring L.length, ∀ i (hi : i < L.length),
      c.inspect (i+1) = (decide (siteRed left L[i]),decide (siteBlue right L[i])) := by
  let red := L.filter (fun a => decide (siteRed left a))
  let before := L.filter (fun a => decide (¬siteBlue right a))
  have lenR : red.length ≤ L.length := List.length_filter_le ..
  have lenB : before.length ≤ L.length := List.length_filter_le ..
  let c : ProtectedColoring L.length := ⟨⟨red.length,by omega⟩,⟨before.length,by omega⟩⟩
  refine ⟨c,?_⟩
  intro i hi
  have r := prefix_count L (siteRed left) (ord.imp (fun ho => red_prefix ho left)) i hi
  have b := prefix_count L (fun a => ¬ siteBlue right a)
    (ord.imp (fun ho no yes => no (blue_suffix ho right yes))) i hi
  change siteRed left L[i] ↔ i < red.length at r
  have b' : (¬siteBlue right L[i]) ↔ i < before.length := by simpa [before] using b
  change (decide (i+1 ≤ red.length),decide (before.length < i+1)) = _
  congr 1
  · apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq,Nat.succ_le_iff] using r.symm
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Nat.lt_succ_iff]
    exact (not_iff_not.mp (by simpa [not_le] using b'.symm))

end Merger
end DCH
