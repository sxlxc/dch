module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Routed
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Reset
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClearJumps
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

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open LocalSearch (Clipped Fence)
open CrossingWire (restrictRows restrictRows_lookup QueueRows)
open SymbolicBridgeSearch (SymSepRow TaggedPointRow)
variable {finalHeap phy : Heap} {e : Event} {ys : List Event}

open TaggedLane
variable {words : Cost.Words} {patched : Heap} {jump : Bypasses}

def plain (x : Data) := { x with jump := scopedLinks x }

theorem plain_model (w : Work root I J K G u b flip p xs h f src out) :
    SpineFront.Forecast w.x (plain w.data) I J K G b flip w.a w.lo w.hi xs w.vs := by
  have m := w.post.model
  refine ⟨m.span,m.other,m.src,m.cuts,m.retained,?_⟩
  filter_upwards [m.exact] with τ all
  intro d
  obtain ⟨geom,eq,own⟩ := all d
  exact ⟨⟨geom.valid,geom.exactFamily,geom.active,geom.apart,geom.owners,geom.region,
    geom.shrink⟩,eq,own⟩

structure Temp (job : Work root I J K G u b flip p xs h f src out)
    (frame : Heap) (words : Cost.Words) (patched : Heap) (jump : Bypasses) : Prop where
  run : (Cost.patch false).Runs ⟨words,frame⟩ ⟨words,patched⟩ 950 frame.keys.card
  effect : Cost.Effect words Cost.cells false frame patched
  tags : ∀ d, Tagged patched (job.data.lane d) (jump d)
  safe : ∀ᶠ τ in levels, Bridge.Protected { job.data with jump := jump } τ (painted τ J G)
  rest : ∀ i, Away job.data i → patched.lookup i = frame.lookup i
  undo : ∀ es, (∀ i ∈ es.map Event.slot ++ dividers es, Away job.data i) →
    ∀ qs rs k, Drained es patched k qs rs → ∃ t,
      (Cost.patch true).Runs ⟨words,k⟩ ⟨words,t⟩ 950 k.keys.card ∧ Drained es frame t qs rs

theorem temporary (actual : Start.Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (nil : ∀ d i dir, job.x.jump d i dir = none)
    (rec_ : Cost.Recorded words job.x job.lo job.a.pivot job.hi)
    (tracks : Tracks job.data (scopedLinks job.data) finalHeap) :
    ∃ patched jump, Temp job finalHeap words patched jump := by
  obtain ⟨_,_,old⟩ := job.post.slab
  obtain ⟨prior,_,_,_,_,_,live,logic,_,_,ov,hdr⟩ := old.source
  have lay : HistoricalLayout job.x root I K u prior := ⟨⟨_,_,_,live,ov⟩,logic,hdr⟩
  have tag : ∀ d, Tagged finalHeap ((plain job.data).lane d) ((plain job.data).jump d) := tracks.lane
  have nd : ((plain job.data).all.map Loc.node).Nodup := by
    rw [Data.all,List.map_append,List.nodup_append]
    exact ⟨(tag _).nd,(tag _).nd,fun i m _ n e => tracks.apart false true (by decide) m (e.symm ▸ n)⟩
  have empty : ∀ d i dir, (plain job.data).jump d i dir = none := Cleared.after actual edit nil
  have model := plain_model job
  obtain ⟨g,run,go⟩ := Cost.patch_runs false (rec_.readable lay model tag empty)
  choose j rows using fun d => go.tagged rec_ lay model edit old.near nd (tag d) (empty d)
  exact ⟨g,j,run,go,rows,go.guard lay model edit old.near old.pivot rec_ tag empty nd rows,
    fun _ off => go.outside rec_ lay model off,fun _ free _ _ _ done =>
      Cost.reset go rec_ lay model tag empty free done⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
