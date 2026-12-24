module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardArchive
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceReset
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceDisplay
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinLive
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ActualPieces
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossFacts
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinCanonical
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RestoredRows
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

set_option maxRecDepth 16384
namespace Block
open DisjointCoreCreate Relabel
open ArchiveNames
open Assemble
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {ctx : Context q} {c : Records q ctx} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open GraphRows
variable {a' : Body q c} {name : Name}

structure Booked (D : Directory) (k : ℕ) (q : Routed r y events div initial final s a elapsed work)
    (ctx : Context q) : Prop where
  built : Built job
  edit : PerturbedEdit I K b p xs J G flip
  search : Start.Bridge.Searches job events div
  graph : AtView D root I K u k h job.x p
  packet : ∀ v ∈ job.vs, ∀ i ∈ v.base, i = D.base v.point.pt
  old : ∀ d, SpineFront.HistoricalTips job.x I K d
  tags : TaggedCuts job.x
  guards : Guarded job.x I K
  free : job.x.Unanchored
  nil : ∀ d i dir, job.x.jump d i dir = none
  clean : Boundaries job.x
  valid : Context.Valid q ctx

abbrev Body.proposedData (a' : Body q c) (pre post : Bool → List SiteData) (rim : List Loc) :=
  result q c a'.ids a'.join.t.heap pre post rim

abbrev Body.proposedTable (a' : Body q c) := a'.installedTable (relabel q)

/-- Facts about the post-commit records that are independent of the refresh window. -/
structure Provisional (a' : Body q c) (D : Directory) (x : Data) (name : Name) : Prop where
  names : IndexedHull.Names x J G name
  updated : IndexedHull.Updated job.x x c.win D I J K G p u name
  raw : Raw x c.plan.hull.root a'.proposedTable (a'.sewn D name)
  parts : Pieces x (GraphRows.body x (a'.restored x D name))
  jump : x.jump = installed c.plan.jumps c.plan.jobs
  replay : a'.Replayed x (relabel q)
  geo : Body.Geometry job x (relabel q) ctx.bg
  fc : Predict q c a'.ids x (relabel q)
  clean : Boundaries x

theorem Booked.snapshot (s : Booked D k q ctx)
    (view : Display (a'.proposedData pre post rim) J G)
    (names : IndexedHull.Names (a'.proposedData pre post rim) J G name)
    (updated : IndexedHull.Updated job.x (a'.proposedData pre post rim) c.win D I J K G p u name)
    (visible : ∀ᶠ t in levels, rim.map (Loc.eval t) = (painted t J G).visible) :
    Provisional a' D (a'.proposedData pre post rim) name := by
  obtain ⟨geo,fc,clean⟩ := predictAt s.built s.edit s.old s.tags s.valid.image a'.alloc view updated.1 visible
  have replay := a'.replayed s.built s.edit s.search fc
  obtain ⟨t,tiles,pad,model⟩ := (view.tiles.and
    ((TieBookWrapper.padded s.edit.pivot.2.2.2 G).and job.post.model.exact)).exists
  have align (d) : ((a'.proposedData pre post rim).lane d).map (Loc.eval t) =
      (painted t J G).side d := by
    change ((job.data.lane d).map (loc (relabel q))).map _ = _
    rw [List.map_map]
    exact (model d).2.1
  have facts := site_facts q c _ _ _ _ _ a'.alloc s.clean view.ordinary pad.legal align tiles
  obtain ⟨raw,parts⟩ := Body.actual_parts replay s.built s.edit s.old updated s.search s.free s.nil
    facts visible
  exact ⟨names,updated,raw,parts,Assemble.jump q c _ _ _ _ _ s.built s.edit s.nil,
    replay,geo,fc,clean⟩

theorem Provisional.live (sn : Provisional a' D x name) (s : Booked D k q ctx)
    (circuit : PinCourse.Circuit x (a'.sewn D name) w) (sub : w.sites.full ⊆ x.both) :
    LiveGraph x c.plan.hull.root (GraphRows.base x c.plan.hull.root (a'.restored x D name))
      (GraphRows.placed x c.plan.hull.root a'.proposedTable (a'.restored x D name)) a'.proposedTable ∧
      BareLogical x J G name :=
  sn.replay.live s.built s.edit (s.old b) sn.raw.canonical sn.updated sn.parts
    ((circuit.restore sub sn.parts.unique).restored sub sn.raw.canonical).pack sn.names s.graph s.packet sn.fc sn.geo (Outlook.perm_plain x)
    sn.jump s.nil s.search

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
