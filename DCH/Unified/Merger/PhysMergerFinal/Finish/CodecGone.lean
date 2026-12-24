module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecRival
import Mathlib.Tactic

/-! A surviving duplicate would outrank a covered interval of the wrong lane. Hence a deep call always retires the pivot and never demotes it. -/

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

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

open Set Overlay

theorem no_other {A : Inputs} {l r q : Point} {line : Shortcut}
    (safe : line.Local (upperClosure (A.side (!b)).toFinset) (upperClosure (A.side b).toFinset))
    (left : l ∈ upperClosure (A.side b).toFinset) (right : r ∈ upperClosure (A.side b).toFinset)
    (lh : line.height l.1 < l.2) (rh : line.height r.1 < r.2)
    (low : l.1 < q.1) (high : q.1 < r.1)
    (other : q ∈ A.side (!b)) (shown : q ∈ A.visible) : False := by
  have sub : upperClosure (A.side b).toFinset ⊆ upperClosure A.points := by
    apply upperClosure_mono
    intro v m
    exact Tie.side_in (List.mem_toFinset.mp m)
  have hit := SpliceView.above_intermediate line low high (sub left) (sub right)
    (mem_upperChain.mp shown) lh.le rh.le
  have present := subset_upperClosure (↑(A.side (!b)).toFinset : Set Point)
    (show q ∈ _ from List.mem_toFinset.mpr other)
  have chord := (convex_upperClosure (A.side b).toFinset).segment_subset left right
    (chord_graph (low.trans high) ⟨low.le,high.le⟩)
  have le : line.height q.1 ≤ edgeHeight l r q.1 := by
    rw [line.height_as_affine] at lh rh ⊢
    exact edgeHeight_ge_in_slab (low.trans high) lh.le rh.le ⟨low.le,high.le⟩
  exact hit.not_ge ((safe _ present _ chord rfl le).elim (fun lt => lt.le) And.left)

namespace Inside
variable (w : Inside root I J K G u b flip p pkt h g x a lo hi)
include w

theorem gone : p ∉ J.points := by
  intro present
  obtain ⟨_,_,_,_,_,_,post⟩ := w.slab
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨τ,⟨view,tst,_⟩,⟨shown,other,bounds⟩,call⟩ :=
    ((post.tests w.call).and ((bracket w.call present).and w.call.geometry)).exists
  have pivot := tst.lane (by simp : a.pivot ∈ [lo,a.pivot,hi])
  obtain ⟨i,key⟩ := Option.isSome_iff_exists.mp
    (Option.isSome_iff_ne_none.mpr w.buried.marked)
  have old := live.graph.shortcut _ (inAll pivot) i key
  rw [lane_side live.graph pivot] at old
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp old
  obtain ⟨line,ev,mk⟩ := cut_eval tst.direction mc
  obtain ⟨z,test,lh⟩ := (tst.direction.owners lo (tst.lane (by simp)) c mc).mp
    (w.buried.left.trans key)
  obtain rfl := Option.some.inj (ev.symm.trans test)
  obtain ⟨z,test,rh⟩ := (tst.direction.owners hi (tst.lane (by simp)) c mc).mp
    (w.buried.right.trans key)
  obtain rfl := Option.some.inj (ev.symm.trans test)
  have prior : view.old = TieBookWrapper.winner τ I K p := by
    rw [tst.old,Loc.eval,post.point w.call,TieBookWrapper.winner,Function.comp_apply,Tie.key,w.call.pivot.2.1]
    cases b <;> by_cases m : p ∈ K <;> simp [real,TaggedPoint.eval,Tie.mark,m]
  have lower := (tst.valid.old_left_link tst.left).2.2.1
  have upper := (tst.valid.old_right_link tst.right).2.2.1
  rw [prior] at lower upper
  have atSide (v) (m : v ∈ [lo,a.pivot,hi]) :
      v.eval τ ∈ (PosState.painted τ I K).side b := by
    change _ ∈ (painted τ I K).side b
    rw [←tst.direction.source]
    exact List.mem_map_of_mem (tst.lane m)
  have l := (bounds _ (atSide lo (by simp))).1 lower
  have r := (bounds _ (atSide hi (by simp))).2 upper
  exact no_other (A:=painted τ J G) (((tst.direction.active _ mk).2).shrink (ticket_shrink call.1 _) (ticket_shrink call.1 _))
    (tst.valid.anchor_present (.inl tst.left)).2.1
    (tst.valid.anchor_present (.inr tst.right)).2.1 lh rh l r other shown

theorem no_flip : flip = false := by
  have off := w.gone
  cases w.call with
  | replace => rfl
  | flip _ _ vis => exact (off (Tie.visible_point vis)).elim

end Inside

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
