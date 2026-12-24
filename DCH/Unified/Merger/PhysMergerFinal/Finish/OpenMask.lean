module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenCircuit
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinEvidence
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MaskSafe
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MaskSewn
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceWindow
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

open Border.Sequence
variable {us vs : List SiteData} {a' : Body q c} {name : Name}


theorem Provisional.safe_mask (sn : Provisional a' D x name) (s : Booked D k q ctx)
    (graph : Graph x c.plan.hull.root g) (logic : BareLogical x J G name)
    (parts : w.cuts = spans q) (ord : spine x = w.sites.full)
    (limit : ∀ d i, w.limit d = .ptr i →
      ¬scalarTag job.ext i ∧ ∃ v ∈ job.data.lane d, v.addr = i) :
    MaskData job x (GraphRows.masked x (a'.sewn D name)) ∧
    Repair.SafeMask x w (a'.sewn D name) := by
  have lane : ∀ d, x.lane d = (job.data.lane d).map (Relabel.loc (relabel q)) :=
    sn.fc.projection.lane
  have same := Excursion.keep q.selected.choice.lo q.selected.choice.hi
  have pass : Body.TagRead a' := fun _ _ mv _ rd mark =>
    sn.replay.locator_tag s.built s.edit (s.old b) mv rd mark
  have tags := sn.replay.tag_equal sn.raw pass
  have none_ (d : Bool) : Retiring.toRetire b d q.selected.ls q.selected.rs = [] := by
    simp [Retiring.toRetire,Tip.picked,q.selected.choice.lo.nil,q.selected.choice.hi.nil]
  have low := q.selected.choice.west_.idle (none_ false)
  have high := q.selected.choice.east_.idle (none_ true)
  have empty : ∀ d, (w.cuts d).mid = [] := by
    rw [parts]
    intro d
    cases d <;> simp [spans,Body.cutsOf,Retiring.selectedCuts,low,high,Retiring.Choice.idle]
  have valid := Exposure.valid (w:={w with limit := originLimit b a.left})
    a graph logic lane same tags empty ord rfl
  refine ⟨Exposure.track s.built s.edit lane same tags, valid.shelter,valid.cuts,?_,valid.reset⟩
  intro d i eq masked
  obtain ⟨no,v,mv,rfl⟩ := limit d i eq
  exact no ((tags d v mv).mp masked.2)

theorem wing_span_addr (c : Records q ctx) (same : w.cuts = spans q) :
    (w.cuts false).mid.map Loc.addr = c.plan.left.vs.map Loc.addr ∧
    (w.cuts true).mid.map Loc.addr = c.plan.right.vs.map Loc.addr := by
  rw [same]
  change (((spans q false).mid.map Loc.addr = c.inputs.l.plan.vs.map Loc.addr) ∧
    (spans q true).mid.map Loc.addr = c.inputs.r.plan.vs.map Loc.addr)
  refine ⟨Eq.trans ?_ (congrArg (List.map Loc.addr) c.inputs.left.plan.1.symm),
    Eq.trans ?_ (congrArg (List.map Loc.addr) c.inputs.right.plan.1.symm)⟩
  all_goals rw [spans];simp only [List.map_map];rfl

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
