module

public import DCH.Geometry.Scan
import Mathlib.Tactic

/-! # Static union of two sorted chains -/

@[expose] public section

namespace DCH.Merger

/-- Merge sorted streams, with one charged comparison for each pair of heads inspected. -/
noncomputable def mergeStreams : List Point → List Point → List Point × ℕ
  | [], B => (B, 0)
  | a::A, [] => (a::A, 0)
  | a::A, b::B =>
    if a.1 ≤ b.1 then
      let (tail, k) := mergeStreams A (b::B)
      (a::tail, k+1)
    else
      let (tail, k) := mergeStreams (a::A) B
      (b::tail, k+1)

private noncomputable abbrev cmp (a b : Point) : Bool := decide (a.1 ≤ b.1)

private theorem mergeStreams_spec (A B : List Point) :
    (mergeStreams A B).1 = List.merge A B cmp ∧ (mergeStreams A B).2 ≤ A.length+B.length := by
  cases A with
  | nil => simp [mergeStreams]
  | cons a A =>
    cases B with
    | nil => simp [mergeStreams]
    | cons b B =>
      by_cases h : a.1 ≤ b.1
      · obtain ⟨ih, hlen⟩ := mergeStreams_spec A (b::B)
        simp [mergeStreams, h, cmp, ih]
        simp at hlen
        omega
      · obtain ⟨ih, hlen⟩ := mergeStreams_spec (a::A) B
        simp [mergeStreams, h, cmp, ih]
        simp at hlen
        omega
termination_by A.length + B.length
decreasing_by all_goals simp

theorem mergeStreams_spec_public (A B : List Point)
    (ha : A.Pairwise (fun a b => a.1 ≤ b.1)) (hb : B.Pairwise (fun a b => a.1 ≤ b.1)) :
    (mergeStreams A B).1.Perm (A++B) ∧
    (mergeStreams A B).1.Pairwise (fun a b => a.1 ≤ b.1) ∧
    (mergeStreams A B).2 ≤ A.length + B.length := by
  obtain ⟨he,hk⟩ := mergeStreams_spec A B
  rw [he]
  refine ⟨List.merge_perm_append cmp,?_,hk⟩
  simpa [cmp] using List.pairwise_merge (le := cmp)
    (by simp [cmp]; exact fun _ _ _ => le_trans)
    (by simpa [cmp] using fun (p q : Point) => le_total p.1 q.1) A B
    (by simpa [cmp] using ha) (by simpa [cmp] using hb)

/-- The ordered geometric output of merger creation. -/
noncomputable def staticUnion (A B : List Point) : List Point × ℕ :=
  let (T, comparisons) := mergeStreams A B
  let (U, visits) := Scan.build T
  (U, comparisons + visits)

theorem staticUnion_correct (A B : List Point)
    (ha : A.Pairwise (fun a b => a.1 ≤ b.1)) (hb : B.Pairwise (fun a b => a.1 ≤ b.1)) :
    (staticUnion A B).1 = UpperChain (A.toFinset ∪ B.toFinset) := by
  obtain ⟨he,_⟩ := mergeStreams_spec A B
  have hs : (List.merge A B cmp).Pairwise (fun a b => a.1 ≤ b.1) := by
    simpa [cmp] using List.pairwise_merge (le := cmp)
      (by simp [cmp]; exact fun _ _ _ => le_trans)
      (by simpa [cmp] using fun (p q : Point) => le_total p.1 q.1) A B
      (by simpa [cmp] using ha) (by simpa [cmp] using hb)
  rw [staticUnion]
  change (Scan.build (mergeStreams A B).1).1 = _
  rw [he, Scan.build_correct hs]
  congr 1
  ext p
  simp only [List.mem_toFinset, Finset.mem_union]
  exact (List.merge_perm_append (le := cmp) (xs := A) (ys := B)).mem_iff.trans List.mem_append

theorem staticUnion_linear (A B : List Point) :
    (staticUnion A B).2 + (staticUnion A B).1.length ≤ 3*(A.length+B.length) := by
  obtain ⟨he,hcost⟩ := mergeStreams_spec A B
  have hlen := List.merge_perm_append (le := cmp) (xs := A) (ys := B) |>.length_eq
  rw [List.length_append, ← he] at hlen
  have hscan := Scan.visits_le (mergeStreams A B).1
  change (mergeStreams A B).2 + (Scan.build (mergeStreams A B).1).2 + _ ≤ _
  rw [hlen] at hscan
  change _ + _ + (Scan.build (mergeStreams A B).1).1.length ≤ _
  omega

end DCH.Merger
