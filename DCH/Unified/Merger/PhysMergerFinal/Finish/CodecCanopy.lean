module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecOrientation
public import DCH.Unified.Merger.PhysMergerFinal.Border.Untouched
import Mathlib.Tactic

/-! When a shortcut hides both neighbors, every point of the replacement chord strictly dominates the stationary roof. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open Set Overlay Historical Exchange
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {left right : Point} {view : SpliceView} {own : SpliceView.AnchorOwners view}
  {ss us : List SiteData} {k : Shortcut}
  {q a b : Point} {z : SiteData}


structure Cover (S V T : Finset Point) (H L : Finset Shortcut) (view : SpliceView)
    (left right : Point) : Prop where
  valid : view.Valid V T
  west : view.leftEnd = some left
  east : view.rightEnd = some right
  same : clippedRegion (upperClosure T) H = clippedRegion (upperClosure V) H
  former : Geometry S V H L
  now : Geometry S T H L
  shield : ∃ k ∈ H, k.height left.1 < left.2 ∧ k.height right.1 < right.2
  cross : ∀ e : EdgeEquality S V H, ∃ i : EdgeEquality V S L, i.point = e.point
  restore : ∀ e : EdgeEquality T S L, Adjacent (upperVertices V) e.l e.r

namespace Cover
variable (m : Cover S V T H L view left right)
include m

theorem lt : left.1 < right.1 :=
  (m.valid.old_left_link m.west).2.2.1.trans (m.valid.old_right_link m.east).2.2.1

theorem above (mem : q ∈ upperClosure S) (col : q.1 ∈ Icc left.1 right.1) :
    q.2 < edgeHeight left right q.1 := by
  obtain ⟨k,mk,lo,hi⟩ := m.shield
  have along := chord_graph m.lt col
  have high := segment_high lo hi along
  have point := (convex_upperClosure V).segment_subset
    (m.valid.old_left_link m.west).1.1 (m.valid.old_right_link m.east).2.1.1 along
  have bound := m.former.front _ mk _ mem _ point rfl high.le
  exact lt_of_le_of_lt (bound.elim (fun lt => lt.le) And.left) high

theorem shield_old (mem : q ∈ upperClosure S) (col : q.1 ∈ Icc left.1 right.1) :
    q.2 < roof (UpperChain V) q.1 := by
  have point := (convex_upperClosure V).segment_subset
    (m.valid.old_left_link m.west).1.1 (m.valid.old_right_link m.east).2.1.1
    (chord_graph m.lt col)
  exact (m.above mem col).trans_le (closure_iff_roof.mp point).2

theorem shield_new (mem : q ∈ upperClosure S) (col : q.1 ∈ Icc left.1 right.1) :
    q.2 < roof (UpperChain T) q.1 := by
  have point := (convex_upperClosure T).segment_subset
    (m.valid.anchor_present (.inl m.west)).2.1 (m.valid.anchor_present (.inr m.east)).2.1
    (chord_graph m.lt col)
  exact (m.above mem col).trans_le (closure_iff_roof.mp point).2

theorem far (mem : q ∈ upperClosure S) (height : q.2 = roof (UpperChain V) q.1) :
    q.1 < left.1 ∨ right.1 < q.1 := by
  by_contra! bad
  exact (m.shield_old mem bad).ne height

theorem reverse_far (e : EdgeEquality V S L) :
    e.point.1 < left.1 ∨ right.1 < e.point.1 :=
  m.far ((isClosed_upperClosure S).closure_eq ▸ ((front_unchanged m.former.back e.inner).mp e.facing).1)
    e.height

end Cover

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
