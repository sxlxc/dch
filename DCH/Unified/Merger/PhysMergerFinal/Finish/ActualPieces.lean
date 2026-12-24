module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ActualGraph
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SiteResident
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneComplete
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookMarks
import Mathlib.Tactic

/-! Reconstructing both layers of the installed graph from the physical replay and the archive semantics. -/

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


open GraphRows
variable {pre post : Bool → List SiteData} {vs : List Loc}

theorem hull_simple
    (raw : Raw x root tab g) (hull : x.hull ⊆ x.all)
    (visible : ∀ᶠ t in levels, x.hull.map (Loc.eval t) = (painted t J G).visible) :
    (x.hull.map Loc.addr).Nodup := by
  obtain ⟨t,e⟩ := visible.exists
  have nd : (x.hull.map (Loc.eval t)).Nodup := by
    rw [e]
    exact (upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e))
  apply List.Nodup.map_on _ (List.Nodup.of_map _ nd)
  intro v mv z mz eq
  have names := raw.unique_body
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at names
  exact List.inj_on_of_nodup_map names.1.1.1.1 (hull mv) (hull mz) eq

open Assemble
theorem actual_parts
    (replay : a'.Replayed (result q c a'.ids a'.join.t.heap pre post vs) (relabel q))
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : ∀ d, SpineFront.HistoricalTips job.x I K d)
    (rim : IndexedHull.Updated job.x (result q c a'.ids a'.join.t.heap pre post vs) c.win D I J K G p u name)
    (search : Bridge.Searches job events div) (free : job.x.Unanchored)
    (nil : ∀ d i dir, job.x.jump d i dir = none)
    (facts : let x := result q c a'.ids a'.join.t.heap pre post vs
      ∀ d, ∀ z ∈ x.archive d, SiteFacts x d z)
    (visible : ∀ᶠ t in levels, vs.map (Loc.eval t) = (painted t J G).visible) :
    let x := result q c a'.ids a'.join.t.heap pre post vs
    Raw x c.plan.hull.root (a'.installedTable (relabel q)) (a'.sewn D name) ∧
    Pieces x (GraphRows.body x (a'.restored x D name)) := by
  intro x
  have raw := full_raw replay actual edit (old b) rim search free
  have clean : x.Unanchored := Outlook.clean
  have vis : ∀ᶠ t in levels, x.hull.map (Loc.eval t) = (painted t J G).visible := visible
  refine ⟨raw,parts_of_raw raw.canonical rim.1 vis ?_
    (replay.resident actual edit search (old b) rim raw facts) clean
    (Assemble.shortcut q c _ _ _ _ _ old edit)⟩
  exact replay.lanes actual edit (old b) raw rim (hull_simple raw rim.1 vis) clean
    (Assemble.jump q c _ _ _ _ _ actual edit nil) (fun _ => rfl)
end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
