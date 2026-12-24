module

public import DCH.Merger.ExchangeSpacing
public import DCH.Merger.ReestablishReverseFrame
import Mathlib.Tactic

/-! Stationary and edited edge incidences agree off the open splice.
The old input record at the exterior endpoint supplies the other
endpoint of the same edge, even when it is an anchor. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Exchange
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

variable {V : Finset Point} {v : SpliceView} {l r : Point} {a b : Point}

private theorem right_edge {n : Neighbors} (old : n.Valid V) (cur : n.Valid T)
    (edge : Adjacent (upperVertices T) n.point b) : Adjacent (upperVertices V) n.point b := by
  have ho := old.next_ok
  have hn := cur.next_ok
  cases z : n.next with
  | none =>
    rw [z] at hn
    exact (edge.2.2.1.not_ge (hn b edge.2.1)).elim
  | some p =>
    rw [z] at hn ho
    change Adjacent (upperVertices T) n.point p at hn
    have same := upperVertex_x_injective edge.2.1 hn.2.1
      ((edge.2.2.2 p hn.2.1 hn.2.2.1).antisymm (hn.2.2.2 b edge.2.1 edge.2.2.1))
    exact same.symm ▸ ho

private theorem left_edge {n : Neighbors} (old : n.Valid V) (cur : n.Valid T)
    (edge : Adjacent (upperVertices T) a n.point) : Adjacent (upperVertices V) a n.point := by
  have ho := old.prev_ok
  have hn := cur.prev_ok
  cases z : n.prev with
  | none =>
    rw [z] at hn
    exact (edge.2.2.1.not_ge (hn a edge.1)).elim
  | some p =>
    rw [z] at hn ho
    change Adjacent (upperVertices T) p n.point at hn
    have same := upperVertex_x_injective edge.1 hn.1 (le_antisymm
      (le_of_not_gt fun lt => edge.2.2.1.not_ge (hn.2.2.2 a edge.1 lt))
      (le_of_not_gt fun lt => hn.2.2.1.not_ge (edge.2.2.2 p hn.1 lt)))
    exact same.symm ▸ ho

theorem old_edge (edit : v.Valid V T) (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (e : EdgeEquality T S K) (off : e.point.1<l.1 ∨ r.1<e.point.1) :
    Adjacent (upperVertices V) e.l e.r := by
  rcases off with before|after
  · obtain ⟨n,same,old,cur⟩ := edit.before_left_target left
      (upperVertices_subset _ e.edge.1) (e.column.1.trans before)
    rw [←same]
    exact right_edge old cur (by rw [same]; exact e.edge)
  · obtain ⟨n,same,old,cur⟩ := edit.after_right_target right
      (upperVertices_subset _ e.edge.2.1) (after.trans e.column.2)
    rw [←same]
    exact left_edge old cur (by rw [same]; exact e.edge)

/-- Both reverse shortcut families are local. A reverse crossing outside
the splice therefore has the same uncut facing hull and the old edge. -/
def older {N : Finset Shortcut} (edit : v.Valid V T)
    (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (old : ∀ k∈K,k.Local (upperClosure V) (upperClosure S))
    (cur : ∀ k∈N,k.Local (upperClosure T) (upperClosure S))
    (e : EdgeEquality T S N) (off : e.point.1<l.1 ∨ r.1<e.point.1) :
    EdgeEquality V S K := by
  have edge := old_edge edit left right e off
  have out : v.Outside e.point.1 := off.imp (fun h => ⟨_,left,h⟩) (fun h => ⟨_,right,h⟩)
  have mem := (edit.outside_closure out).mpr e.inner
  exact ⟨e.point,e.l,e.r,edge,e.along,e.column,
    (front_unchanged old mem).mpr ((front_unchanged cur e.inner).mp e.facing)⟩

end Exchange

end DCH.Merger
