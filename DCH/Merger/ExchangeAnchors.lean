module

public import DCH.Merger.ExchangeReady
import Mathlib.Tactic

/-! The non-strict public bracket suffices because a proper crossing
cannot have the same column as a vertex of either participating edge. -/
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

variable {V : Finset Point} {H N : Finset Shortcut} {v : SpliceView} {l h : Point}

theorem off_vertex (i : EdgeEquality V S K) (p : Point) (mem : p∈upperVertices V) :
    i.point.1 ≠ p.1 := by
  intro same
  exact i.column.2.not_ge ((i.edge.2.2.2 p mem (i.column.1.trans_eq same)).trans_eq same.symm)

theorem Braced.anchored {a b : SiteEnd S V G} {a' b' : SiteEnd S T H} (ready : Braced a b K)
    (now : Geometry S T H N) (edit : v.Valid V T) (left : v.leftEnd=some l) (right : v.rightEnd=some h)
    (lo : a'.point=a.point) (hi : b'.point=b.point)
    (first : a.toRight.1≤l.1) (last : h.1≤b.toLeft.1) : Braced a' b' N := by
  apply ready.renew now edit left right lo hi
  · obtain ⟨_,_,x,_,rfl,rfl,w,_⟩ := ready
    exact lt_of_le_of_ne first (fun same =>
      off_vertex x l (edit.old_left_link left).1 ((congrArg Prod.fst w.lo).trans same))
  · obtain ⟨_,_,_,y,rfl,rfl,w,_⟩ := ready
    exact lt_of_le_of_ne last (fun same =>
      off_vertex y h (edit.old_right_link right).2.1 ((congrArg Prod.fst w.hi).trans same.symm))

end Exchange

end DCH.Merger
