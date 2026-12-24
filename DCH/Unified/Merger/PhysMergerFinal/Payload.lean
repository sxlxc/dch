module
public import DCH.Unified.Merger.PhysMergerFinal.Queue
public import DCH.Unified.Merger.TwoPhaseEngine.StampPayload
import Mathlib.Tactic

/-! Read the two kinds of records from the actual heap after the walks. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work r I J K G u b flip p xs h f s out} (a : Enclosed w t) {site : SiteData}

include a

theorem Enclosed.stationary (mem : site ∈ stream false w.hist) :
    StampedPayload w.x (!b) t.heap site (.ptr a.left.addr) (.ptr a.right.addr) := by
  obtain ⟨_,e,st,_,_,_,_,order,_⟩ := w.ordered.exists
  have log := a.writes.stamped
  rw [w.heap] at log
  have start : routeStart e.toEngineInput = frontRoute w.t := by
    unfold routeStart
    rw [st]
    simp only [frontRoute,frontState,Fusion.reg_low,Store.put,Function.update_self]
    rfl
  have release := w.released
  rw [←start] at release
  exact order.stamped_payload release w.patch log mem

theorem Enclosed.reverse (mem : site ∈ stream true w.hist) :
    site.owner = none ∧ CutList.ClosedSite w.x t.heap site := by
  obtain ⟨_,e,_,_,_,_,_,order,_⟩ := w.ordered.exists
  have log := a.writes.stamped
  rw [w.heap] at log
  exact order.stamped_reverse w.patch log mem

theorem Enclosed.plain (mem : site ∈ w.sites) : site.owner = none := by
  rcases List.mem_append.mp ((collect w.hist).subset mem) with fw|bw
  · exact (a.stationary fw).plain
  exact (a.reverse bw).1

end DCH.Unified.Merger.PhysMergerFinal.Start
