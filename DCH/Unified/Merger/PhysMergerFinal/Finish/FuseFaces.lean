module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseProjection
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseInherited
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenWings
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseExecute
import Mathlib.Tactic



@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace Fuse
open EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}


open DCH.Merger.Physical.PaperReplace.EqualityIndex Reestablish
variable {view : SpliceView} {left right : Point} {read : GuardAccess}
  {other : CandidateTable T} {before : CandidateTable V}
  {core whole : List (HeldSegment S R other)}
  {low high : Option Point}
  {own : SpliceView.AnchorOwners view}
  {w : History.Guarded τ S V T H R us vs view left right own}
  {ps qs ms : List SiteData} {a₀ b₀ : Point} {ll rr : Bool} {c : SpineCore.Columns}

theorem left_cell (piece : Choices τ S R before other a₀ b₀ ll rr low high ps qs core whole)
    (act : ll = true) : Nonempty (LowSlot τ S R before other a₀ ps) := by
  cases piece <;> first | contradiction | exact ⟨by assumption⟩

theorem right_cell (piece : Choices τ S R before other a₀ b₀ ll rr low high ps qs core whole)
    (act : rr = true) : Nonempty (HighSlot τ S R before other b₀ qs) := by
  cases piece <;> first | contradiction | exact ⟨by assumption⟩

structure OrderedSide (c : SpineCore.Columns) (ss us : List SiteData) : Prop where
  sorted : ss.Pairwise fun z y => c.hi z ≤ c.lo y
  wide : ∀ z ∈ ss, c.lo z < c.hi z
  sub : ss ⊆ us

theorem prior_side {x : Data} {e : Bool} (ord : Ordered x c) (sub : ps.Sublist (spine x))
    (path : History.plain x e = Sequence.lane e (spine x)) :
    OrderedSide c (Outlook.side ps e) (History.plain x e) := by
  have inc : (Outlook.side ps e).Sublist (spine x) :=
    List.Sublist.trans (List.filter_sublist) sub
  exact ⟨ord.sorted.sublist inc,fun _ m => ord.width _ (inc.subset m),by
    rw [path];exact (sub.filter _).subset⟩

theorem left_kept {ls : List SiteData} (fr : FringeInput w.faces.part w.pair.back view left right T)
    (active : Boundary.west w = true → Nonempty (LowSlot τ S R before other w.faces.p.point ps))
    (read : Reflects τ V S R vs c)
    (coherent : OrderedSide c (ls ++ ps) vs)
    (bound : ∀ z ∈ ls ++ ps, c.hi z ≤ w.faces.p.point.1) :
    ∀ z ∈ EnclosedSpan.previous (Boundary.west w) (ls ++ ps), z ∈ vs ∧ c.lo z < left.1 ∧ c.hi z < left.1 := by
  intro z mz
  have sub : z ∈ ls ++ ps := List.mem_of_mem_take mz
  have width := coherent.wide z sub
  suffices c.hi z < left.1 from ⟨coherent.sub sub,width.trans this,this⟩
  by_cases on_ : Boundary.west w = true
  · obtain ⟨a⟩ := active on_
    let head := ls ++ a.data.kept
    have shape : ls ++ ps = head ++ [a.data.first,a.data.second] := by
      exact (congrArg (ls ++ ·) a.data.source).trans (List.append_assoc ..).symm
    have lit := coherent.sorted
    rw [shape] at lit
    have ma : a.data.first ∈ ls ++ ps := by rw [shape];simp
    have end_ : c.hi a.data.first = a.shield.origin.1 :=
      (read _ (coherent.sub ma) _ _ a.data.one.low a.data.one.high).2
    have mem : z ∈ head := by
      rw [EnclosedSpan.previous,on_,shape,List.length_append] at mz
      simpa using mz
    exact ((List.pairwise_append.mp lit).2.2 _ mem _ List.mem_cons_self).trans_lt
      (((coherent.wide _ ma).trans_eq end_).trans_le (shield_left on_ a.key a.data.arc))
  have dist := guard_distinct w.faces.p left (fr.edit.old_left_link fr.left).1
    (span_before fr.shrink (fr.domain _ ⟨le_rfl,fr.width.le⟩).2) fr.oldGP fr.oldDis fr.cuts
  exact (bound z sub).trans_lt (lt_of_le_of_ne (le_of_not_gt (mt Boundary.west_eq.mpr on_)) dist)

theorem right_kept {rs : List SiteData} (fr : FringeInput w.faces.part w.pair.back view left right T)
    (active : Boundary.east w = true → Nonempty (HighSlot τ S R before other w.faces.q.point qs))
    (read : Reflects τ V S R vs c)
    (coherent : OrderedSide c (qs ++ rs) vs)
    (bound : ∀ z ∈ qs ++ rs, w.faces.q.point.1 ≤ c.lo z) :
    ∀ z ∈ EnclosedSpan.following (Boundary.east w) (qs ++ rs),
      z ∈ vs ∧ right.1 < c.lo z ∧ right.1 < c.hi z := by
  intro z mz
  have sub : z ∈ qs ++ rs := List.mem_of_mem_drop mz
  have width := coherent.wide z sub
  suffices right.1 < c.lo z from ⟨coherent.sub sub,this,this.trans width⟩
  by_cases on_ : Boundary.east w = true
  · obtain ⟨a⟩ := active on_
    let rest := a.data.kept ++ rs
    have shape : qs ++ rs = a.data.first :: a.data.second :: rest := by
      exact congrArg (· ++ rs) a.data.source
    have lit := coherent.sorted
    rw [shape] at lit
    have ma : a.data.second ∈ qs ++ rs := by rw [shape];simp
    have end_ : c.lo a.data.second = a.shield.origin.1 :=
      (read _ (coherent.sub ma) _ _ a.data.two.low a.data.two.high).1
    have mem : z ∈ rest := by
      rw [EnclosedSpan.following,on_,shape] at mz
      exact mz
    exact (((shield_right on_ a.key a.data.arc).trans_eq end_.symm).trans_lt
      (coherent.wide _ ma)).trans_le
      ((List.pairwise_cons.mp (List.pairwise_cons.mp lit).2).1 z mem)
  have dist := guard_distinct w.faces.q right (fr.edit.old_right_link fr.right).2.1
    (span_before fr.shrink (fr.domain _ ⟨fr.width.le,le_rfl⟩).2) fr.oldGP fr.oldDis fr.cuts
  exact (lt_of_le_of_ne (le_of_not_gt (mt Boundary.east_eq.mpr on_)) dist.symm).trans_le (bound z sub)

theorem flank_bounds {x : Data} {a b l r : ℝ} {e : Bool}
    (cut : spine x = us ++ (ms ++ vs))
    (all_ : SpineCore.Interval c a b (spine x))
    (mid : SpineCore.Interval c l r ms) (ne : ms ≠ []) (ord : Ordered x c) :
    (∀ z ∈ Outlook.side us e, c.hi z ≤ l) ∧ (∀ z ∈ Outlook.side vs e, r ≤ c.lo z) := by
  have width := ord.width
  rw [cut] at all_ width
  obtain ⟨_,flank,rest⟩ := Sequence.split all_
  obtain ⟨_,center,edge⟩ := Sequence.split rest
  obtain ⟨rfl,rfl⟩ := same_end center mid ne
  have l₀ := (EnclosedSpan.extent flank (fun _ m => width _ (List.mem_append_left _ m))).2
  have r₀ := (EnclosedSpan.extent edge
    (fun _ m => width _ (List.mem_append_right _ (List.mem_append_right _ m)))).2
  exact ⟨fun _ m => (l₀ _ (List.mem_filter.mp m).1).2.2,fun _ m => (r₀ _ (List.mem_filter.mp m).1).1⟩

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
