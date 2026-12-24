module
public import DCH.Unified.Merger.TwoPhaseEngine.GuardedStack
public import DCH.Unified.Merger.TwoPhaseEngine.RecoveredWindow
public import DCH.Merger.Machine.ReverseBoundaryAction
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Second
open DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp Overlay Historical PhysMergerStep ArchiveWindow
open scoped Classical
variable {τ : Params} {r : ℕ} {I J : Inputs} {K G : Finset Point} {b flip : Bool}
  {p : Point} {xs : List Point} {f : Heap} {scan : StageSource r I J K G b flip p xs f}
  {a : Slab τ scan} {raw : List (Bands τ scan)}
  {rows : CandidateTable ((painted τ J G).side b).toFinset}


open Reestablish DCH.Merger.Physical.PaperReplace.EqualityIndex
open Set

abbrev Flanks (a : Slab τ scan) (raw : List (Bands τ scan))
    (core : Opposite (K:=scan.x.family τ (!b)) rows (interiorBands raw)) (credit : ℕ) :=
  WindowResult a.view a.w.faces.part a.w.pair.back rows
    (scan.lo.eval τ) (scan.hi.eval τ) raw core.blocks (siteOrigins raw) credit core.energy
    (fun csp => 2*((8+csp)*a.view.fresh.length+417)) 4

def endpoints (a : Slab τ scan) (raw : List (Bands τ scan)) (d : Bool) :=
  let bs := SiteBand.fuse raw
  bandTip d (if d then a.w.faces.q.point else a.w.faces.p.point)
    (if d then bs.getLast? else bs.head?)

def volumeAt (_a : Slab τ scan) (raw : List (Bands τ scan)) :=
  Historical.volume (UpperChain (discretize ((painted τ J G).side (!b)).toFinset
    (scan.x.family τ (!b)))) (SiteBand.fuse raw)

def HasAccess (_a : Slab τ scan) (read : GuardAccess) :=
  read.Valid ((painted τ J G).side (!b)).toFinset ((painted τ I K).side b).toFinset
    (scan.x.family τ b) (scan.x.family τ (!b))

structure Margin (a : Slab τ scan) (raw : List (Bands τ scan))
    (core : Opposite (K:=scan.x.family τ (!b)) rows (interiorBands raw))
    (read : GuardAccess) where
  credit : ℕ
  window : Flanks a raw core credit
  middle : List (HeldSegment ((painted τ J G).side (!b)).toFinset (scan.x.family τ (!b)) rows)
  cost : ℕ
  action : BoundaryAction a.view read a.w.faces.p.point a.w.faces.q.point a.w.pair.back.blocks
    (endpoints a raw false) (endpoints a raw true) core.blocks middle cost
  ranks : Ranked a.view a.w.faces.p.point a.w.faces.q.point a.w.pair.back.blocks middle
    window.reverse.blocks a.w.faces.part.before.spans a.w.faces.part.after.spans
  price : cost ≤ 34*window.work+40*volumeAt a raw+5*a.view.fresh.length+
    12*(SiteBand.fuse raw).length+2426

theorem HistoryStack.margin (h : HistoryStack a raw)
    (core : Opposite (K:=scan.x.family τ (!b)) rows (interiorBands raw))
    {read : GuardAccess} (valid : HasAccess a read) :
    Nonempty (Margin a raw core read) := by
  obtain ⟨credit,⟨result⟩⟩ := h.window core
  obtain ⟨middle,t,run,ranks,paid⟩ := result.trace read valid
  have g := h.repaired.geometry.roofSite
  have clean := SiteBand.fuse_correct h.repaired.tiling g
  obtain ⟨cost,action,le⟩ := BoundaryAction.of_margin clean g a.fr.width.le run
  exact ⟨credit,result,middle,cost,action,ranks,le.trans paid⟩

end DCH.Unified.Merger.TwoPhaseEngine.Second
