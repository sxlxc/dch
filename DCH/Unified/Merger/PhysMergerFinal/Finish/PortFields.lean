module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TestPorts
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ExitWords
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

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open Boundary

theorem archive_off {d : Bool} (l : Choice job d) {i : ℕ}
    (hit : i ∈ job.x.both.flatMap SiteData.ids) : i ∉ l.cs.map Cut.addr := by
  intro m
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
  have old : c ∈ job.x.cuts d := (CutList.retained_mem.mp (l.inc mc)).1
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  have cut : c.addr ∈ (job.x.cuts false ++ job.x.cuts true).flatMap Cut.ids := by
    refine List.mem_flatMap.mpr ⟨c,?_,List.mem_cons_self⟩
    cases d
    · exact List.mem_append_left _ old
    exact List.mem_append_right _ old
  exact (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).2.2
    _ (List.mem_append_right _ cut) _ hit rfl

theorem Routed.outer_read {z : SiteData} (actual : Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (m : z ∈ job.data.both) (east : Bool) :
    Boundary.readable q.output.heap east z := by
  obtain ⟨d,md⟩ := DisjointCoreCreate.Log.group m
  have old : z ∈ job.x.both := by
    have inside : z ∈ job.x.archive d := by rw [job.post.archive] at md;exact (List.mem_filter.mp md).1
    cases d
    · exact List.mem_append_left _ inside
    exact List.mem_append_right _ inside
  have keep (i) (key : i ∈ z.ids) {row} (rd : job.ext.lookup i = some row) :
      q.output.heap.lookup i = some row := by
    have hit : i ∈ job.x.both.flatMap SiteData.ids := List.mem_flatMap.mpr ⟨_,old,key⟩
    obtain ⟨_,one,two⟩ := q.selected.batch.scrub.batch.changes
    exact q.included _ _ ((two.off _ (archive_off _ hit)).trans
      ((one.off _ (archive_off _ hit)).trans rd))
  obtain ⟨_,_,_,_,rd⟩ := Indexing.Reads.kept actual edit md
  have cl := job.post.residents d z md
  refine ⟨⟨_,_,_,_,keep _ List.mem_cons_self rd⟩,?_⟩
  cases east
  · exact keep _ (.tail _ (.tail _ List.mem_cons_self)) cl.hi.2.1
  exact keep _ (.tail _ List.mem_cons_self) cl.lo.2.1

open BackPrep (Source)

def flag (east : Bool) : Fin 8 → Source WindowSize :=
  ![.copy (argIx (if east then 6 else 7)),.copy (argIx (if east then 127 else 126)),
    .nil,.nil,.nil,.nil,.nil,.nil]

def flagInput (east : Bool) : Boundary.Mem := ⟨Dock.data (flag east) q.packet,q.output.heap⟩

theorem Routed.flag_site (east : Bool) : (flagInput q east).reg 0 =
    if east then front job.right else optPtr job.l.getLast? := by
  cases east
  · exact q.beforeReg
  exact q.afterReg

theorem Routed.flag_pivot (east : Bool) : (flagInput q east).reg 1 =
    .ptr (if east then job.hi else job.lo).addr := by
  cases east
  · exact (q.oldArg 126).trans job.west
  exact (q.oldArg 127).trans job.east

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
