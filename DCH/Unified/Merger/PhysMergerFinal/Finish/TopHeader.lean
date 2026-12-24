module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TopWindow
import Mathlib.Tactic

/-! The root row of the concrete committed heap agrees with all ten fields of the updated logical graph. -/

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
set_option maxHeartbeats 110000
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


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)



open GraphRows (Raw)
variable {v : Loc} {word : Word} {g : Heap} {d : Bool} {w : SpineBack.Window}
  {name : Name} {row : TieBookWrapper.Row} {a'}

open PinCourse (Interval)
open Overlay Historical Set SpineCore.Init


open TieBookWrapper (Row)
open ArchivePath

def HeadCuts (q : Block.Routed r y events div initial final s a elapsed work) (x : Data) :=
    (x.cuts false).map Cut.addr = (q.selected.low.left ++ q.selected.low.right).map Cut.addr ∧
    (x.cuts true).map Cut.addr = (q.selected.high.left ++ q.selected.high.right).map Cut.addr

theorem final_row (z y : Data) (r : Row)
    (rd : ∀ j, staticHead j → r j = DisjointCore.headerRow y j)
    (l : r 6 = front ((z.cuts false).map Cut.addr))
    (u : r 7 = front ((z.cuts true).map Cut.addr))
    (one : ∀ d, front ((z.lane d).map Loc.addr) = front ((y.lane d).map Loc.addr))
    (two : ∀ d, front ((z.lane d).map Loc.node) = front ((y.lane d).map Loc.node)) :
    Function.update (writeHeads r (ArchivePath.archives z)) 8 (front (z.hull.map Loc.addr)) =
      DisjointCore.headerRow z := by
  have e0 := rd 0 (by unfold staticHead;decide)
  have e1 := rd 1 (by unfold staticHead;decide)
  have e2 := rd 2 (by unfold staticHead;decide)
  have e3 := rd 3 (by unfold staticHead;decide)
  have e9 := rd 9 (by unfold staticHead;decide)
  funext j
  fin_cases j <;> simp [writeHeads,ArchivePath.archives,DisjointCore.headerRow,e0,e1,e2,e3,e9,l,u,one,two]

theorem Replayed.header_row (replay : a'.Replayed x tags)
    (cuts : HeadCuts q x) (rd : ∀ j, staticHead j → row j = headerRow job.x j)
    (l : row 6 = front ((q.selected.low.left ++ q.selected.low.right).map Cut.addr))
    (u : row 7 = front ((q.selected.high.left ++ q.selected.high.right).map Cut.addr)) :
    Function.update (writeHeads row (ArchivePath.archives x)) 8 (front (x.hull.map Loc.addr)) =
      headerRow x := by
  have one (d) : front ((x.lane d).map Loc.addr) = front ((job.x.lane d).map Loc.addr) := by
    rw [replay.data.projection.lane,List.map_map]
    exact lane_head job d Loc.addr
  have two (d) : front ((x.lane d).map Loc.node) = front ((job.x.lane d).map Loc.node) := by
    rw [replay.data.projection.lane,List.map_map]
    exact lane_head job d Loc.node
  exact final_row _ _ _ rd (by rw [cuts.1];exact l) (by rw [cuts.2];exact u) one two

theorem Replayed.header (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (cuts : HeadCuts q x)
    (off : c.win.root ∉ x.bodyIds) (live : c.win.root ∈ a'.core) :
    (a'.sewn D name).lookup c.plan.hull.root = some (headerRow x) := by
  have no : root ∉ x.bodyIds :=
    (congrArg (fun i => i ∉ x.bodyIds) c.read.rootAt).mp off
  obtain ⟨r,lk,same,l,t⟩ := replay.top_installed actual edit no
  have aligned : a'.join.t.heap.lookup c.win.root = some (writeHeads r (ArchivePath.archives x)) :=
    (congrArg (fun i => a'.join.t.heap.lookup i) c.read.rootAt).trans lk
  have switched : a'.dst.lookup c.win.root = a'.join.t.heap.lookup c.win.root :=
    (congrArg (fun i => a'.dst.lookup i = a'.join.t.heap.lookup i) c.read.rootAt).mpr
      (a'.top_shortened actual edit old)
  have core := (a'.core_read live).trans (switched.trans aligned)
  exact (sew_top rim off core).trans (congrArg some (replay.header_row cuts same l t))
end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
