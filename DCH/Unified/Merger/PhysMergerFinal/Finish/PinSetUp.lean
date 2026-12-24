module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinReturn
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinDeliver
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MaskData
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ServicePair
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPatchFinish
import Mathlib.Tactic

/-! The pin repair runs on the sewn hull, keeping the graph base and placement fixed throughout. -/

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
open PinCourse (Circuit)
variable {k : Heap} {key : ℕ} {rs : Fin 128 → Word}

def Covered (a' : Body q c) (D : Directory) (name : Name) (x : Data) (w : SpineBack.Window) :=
  ∀ {g : Heap}, PinUndo.Cleaned job (a'.sewn D name) g →
    ∀ᶠ t in levels, PinFrame x w t (painted t J G) (Axis.columns t (painted t J G) x) g

theorem Replayed.setup (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (old : SpineFront.HistoricalTips job.x I K b)
    (raw : Raw x c.plan.hull.root tab (w.clean (a'.sewn D name)))
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
    (parts : Pieces x (GraphRows.body x (canonical x (a'.sewn D name))))
    (circuit : Circuit x (a'.sewn D name) w) (ord : Interval x w)
    (safe : ∀ᶠ t in levels, ∀ cols, SpineCore.Geometry t (painted t I K) job.x h cols →
      SafeColumns job x w t cols)
    (names : IndexedHull.Names x J G name)
    (prior : AtView D root I K u key h job.x p)
    (packet : ∀ v ∈ job.vs, ∀ i ∈ v.base, i = D.base v.point.pt)
    (fc : Predict q c a'.ids x tags) (geo : Body.Geometry job x tags ctx.bg)
    (perm : ∀ d, (History.plain x d).Perm (DisjointCoreCreate.Archive.ordinary (x.archive d)))
    (jump : x.jump = installed c.plan.jumps c.plan.jobs)
    (nil : ∀ d i dir, job.x.jump d i dir = none)
    (search : Bridge.Searches job events div) (track : MaskData job x (masked x (a'.sewn D name)))
    (mask : Repair.SafeMask x w (a'.sewn D name))
    (pins : Covered a' D name x w)
    (notes : Repair.Notes) (owners : OwnerPatch.Plan x tab (a'.sewn D name) w.band.mid
      (Repair.moreNotes notes))
    (input : Repair.Stored job notes) (idle : Repair.tailNotes notes 2 = .nil)
    :
    let placed := GraphRows.placed x c.plan.hull.root tab (canonical x (a'.sewn D name))
    ∃ setup : Repair.Prepared x tab w J G root placed (a'.sewn D name),
      setup.code = Repair.triple flip ∧ MaskData job x setup.masks ∧ setup.accepts notes := by
  obtain ⟨avail,orig⟩ := replay.beforeErase actual edit old raw rim
  obtain ⟨g,erased,run⟩ := PinUndo.service input edit avail orig
  have support := replay.support actual edit old raw rim ord erased safe
  have both := replay.frame_pins actual erased
  rw [ord.clean] at raw
  have sub : w.sites.full ⊆ x.both := by rw [←ord.order]; exact (spine_scan x).sub
  have prior_ := ((circuit.restore sub parts.unique).restored sub raw.canonical).pack
  have live := replay.live actual edit old raw.canonical rim parts prior_ names prior packet fc geo
    perm jump nil search
  obtain ⟨dst,dest,links,patch,loc,ok⟩ := owners.finish live.1.graph ord raw parts circuit both
    support (pins erased)
  have eq : c.plan.hull.root = root := c.read.rootAt
  generalize h₀ : GraphRows.placed x c.plan.hull.root tab (canonical x (a'.sewn D name)) =
    placed at ok prior_ ⊢
  rw [eq] at ok
  obtain ⟨setup,code,same,accept⟩ := Repair.prepared_triple run (OpenPin.inactive idle _) prior_ both links patch
    ord.clear mask loc ok
  exact ⟨setup,code,same.symm ▸ track,accept⟩

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
