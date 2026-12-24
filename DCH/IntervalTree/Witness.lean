module

public import DCH.IntervalTree.Placement
public import DCH.Merger.Splice
import Mathlib.Tactic

/-! The geometric certificates for forced moves in §3.6.3. A line's two
old neighbors determine its entire closed activity interval. They suffice
even after block merges add other lines and other deletions remove them. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Envelope Merger Finset

def witnesses (N : Neighbors) : Finset Point := N.prev.toList.toFinset ∪ N.next.toList.toFinset

theorem witness_activity {S : Finset Point} (N : Neighbors) (ok : N.Valid S) :
    witnesses N ⊆ S ∧ (witnesses N).card ≤ 2 ∧ activity (witnesses N) N.point = activity S N.point := by
  have l := ok.prev_ok
  have r := ok.next_ok
  have sub : witnesses N ⊆ S := by
    cases hl : N.prev <;> cases hr : N.next <;> simp [witnesses,hl,hr] at * <;>
      grind [upperVertices_subset,Adjacent]
  refine ⟨sub,?_,(Set.Subset.antisymm ?_ (activity_antitone sub _))⟩
  · have bound := card_union_le N.prev.toList.toFinset N.next.toList.toFinset
    cases hl : N.prev <;> cases hr : N.next <;> simp [witnesses,hl,hr] at *
    omega
  · intro t ht
    apply ok.support_of_tests
    · cases hl : N.prev with
      | none => simp [Neighbors.aboveLeft,hl]
      | some q =>
        rw [hl] at l
        have hv := (dual_le_left l.2.2.1 t).mp (ht q (by simp [witnesses,hl]))
        simp [Neighbors.aboveLeft,hl,hv.not_gt]
    · cases hr : N.next with
      | none => simp [Neighbors.belowRight,hr]
      | some q =>
        rw [hr] at r
        have hv := (dual_le_right r.2.2.1 t).mp (ht q (by simp [witnesses,hr]))
        simp [Neighbors.belowRight,hr,hv.not_gt]

/-- An inadequate physical span implies that some old witness has died.
The current block may be incomparable with the old block under inclusion. -/
theorem lost_witness {S T : Finset Point} (N : Neighbors) (ok : N.Valid S) {span : Set ℝ}
    (fits : activity S N.point ⊆ span) (forced : ¬ activity T N.point ⊆ span) :
    ∃ w ∈ witnesses N, w ∉ T := by
  by_contra! keep
  exact forced ((activity_antitone keep _).trans (((witness_activity N ok).2.2) ▸ fits))

/-- Neighbors of all vertices of an ordered upper chain. This algebraic
count also covers the promotion of consecutive vertices in one batch. -/
def pairs : List Point → List (Point × Point)
  | [] | [_] => []
  | a::b::tail => (a,b)::(b,a)::pairs (b::tail)

private theorem pairs_split (L : List Point) (w : Point) :
    ((pairs L).filter (fun a => decide (a.2 = w))).length =
      (L.dropLast.count w) + (L.tail.count w) := by
  match L with
  | [] | [_] => simp [pairs]
  | a::b::xs =>
    have ih := pairs_split (b::xs) w
    change ((List.filter _ ((a,b)::(b,a)::pairs (b::xs))).length) = _
    rw [List.dropLast_cons_of_ne_nil (by simp)]
    by_cases ha : a = w <;> by_cases hb : b = w <;>
      simp [ha,hb] at * <;> omega
termination_by L.length

private theorem pairs_endpoints (L : List Point) {a b : Point} (h : (a,b) ∈ pairs L) :
    a ∈ L ∧ b ∈ L := by
  match L with
  | [] | [_] => simp [pairs] at h
  | x::y::xs =>
    rcases List.mem_cons.mp h with eq | h
    · cases eq; simp
    · rcases List.mem_cons.mp h with eq | h
      · cases eq; simp
      · have both := pairs_endpoints (y::xs) h
        exact ⟨List.mem_cons_of_mem _ both.1,List.mem_cons_of_mem _ both.2⟩
termination_by L.length

theorem pairs_witness {A B : List Point} {p w : Point} (nd : (A++p::B).Nodup) :
    (p,w) ∈ pairs (A++p::B) ↔ w ∈ witnesses (links A p B) := by
  induction A with
  | nil =>
    cases B with
    | nil => simp [pairs,witnesses,links]
    | cons b bs =>
      have absent := (List.nodup_cons.mp nd).1
      have ne : p ≠ b := fun h => absent (by simp [h])
      have tail : (p,w) ∉ pairs (b::bs) := fun h => absent (pairs_endpoints _ h).1
      simp [pairs,witnesses,links,ne,tail]
  | cons a A ih =>
    cases A with
    | nil =>
      have abs := List.nodup_cons.mp nd
      have ne : a ≠ p := fun h => abs.1 (by simp [h])
      have tail := (ih abs.2)
      change (p,w) ∈ ((a,p)::(p,a)::pairs (p::B)) ↔ _
      simp only [List.mem_cons,Prod.mk.injEq,ne.symm,false_and,true_and,false_or]
      simpa [witnesses,links,Finset.mem_union] using or_congr_right tail
    | cons b bs =>
      have abs := List.nodup_cons.mp nd
      have ha : p ≠ a := fun e => abs.1 (by simp [←e])
      have hb : p ≠ b := fun e => (List.nodup_cons.mp abs.2).1 (by simp [←e])
      have tail := ih abs.2
      change (p,w) ∈ ((a,b)::(b,a)::pairs (b::bs++p::B)) ↔ _
      simp only [List.mem_cons,Prod.mk.injEq,ha,hb,false_and,false_or]
      simpa [witnesses,links] using tail

theorem pair_target {w : Point} {L : List Point} (hw : w ∉ L) :
    ∀ q, (q,w) ∉ pairs L := fun _ h => hw (pairs_endpoints L h).2

/-- During a promotion a particular witness is charged by at most two
old adjacent envelope lines, including promotions of the end lines. -/
theorem promotion_load (L : List Point) (nd : L.Nodup) (w : Point) :
    ((pairs L).filter (fun a => decide (a.2 = w))).length ≤ 2 := by
  rw [pairs_split]
  have a := List.nodup_iff_count_le_one.mp (nd.sublist (List.dropLast_sublist L)) w
  have b := List.nodup_iff_count_le_one.mp nd.tail w
  omega

end DCH.IntervalTree
