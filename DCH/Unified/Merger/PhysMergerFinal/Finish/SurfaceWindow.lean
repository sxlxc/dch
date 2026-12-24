module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceGraph
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinWindow
public import DCH.Unified.Merger.PhysMergerFinal.Border.SpineExact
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
  {c : Records q} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open Border.Sequence
variable {us vs : List SiteData} {a' : Body q c} {name : Name}

open SpineCore.Init
variable {sites : Slice SiteData}

def spans (q : Routed r y events div initial final s a elapsed work) (d : Bool) : Slice Loc :=
  let pick := Body.cutsOf q d
  let tag := loc (relabel q)
  ⟨pick.pre.map tag,pick.vs.map tag,pick.tail.map tag⟩

theorem span_exact (q : Routed r y events div initial final s a elapsed work) (d : Bool) :
    (job.data.lane d).map (loc (relabel q)) = (spans q d).full := by
  simp only [(Body.cutsOf q d).span,spans,Slice.full,List.map_append,List.append_assoc]

theorem span_addr (c : Records q) (same : w.cuts = spans q) :
    (w.cuts false).mid.map Loc.addr = c.plan.left.vs.map Loc.addr ∧
    (w.cuts true).mid.map Loc.addr = c.plan.right.vs.map Loc.addr := by
  rw [same,Records.plan,proposal]
  change (((spans q false).mid.map Loc.addr = c.inputs.l.plan.vs.map Loc.addr) ∧
    (spans q true).mid.map Loc.addr = c.inputs.r.plan.vs.map Loc.addr)
  refine ⟨Eq.trans ?_ (congrArg (List.map Loc.addr) c.inputs.left.plan.1.symm),
    Eq.trans ?_ (congrArg (List.map Loc.addr) c.inputs.right.plan.1.symm)⟩
  all_goals rw [spans];simp only [List.map_map];rfl

theorem inside (logical : BareLogical x J G name) (ord : spine x = sites.full) :
    ∀ᶠ t in levels, ∃ L R, SpineCore.Interval (Axis.columns t (painted t J G) x) L R sites.mid := by
  filter_upwards [models_before logical] with t m
  obtain ⟨pair⟩ := m.strip false
  have all := forget (m.tiles pair)
  rw [ord,Slice.full] at all
  obtain ⟨l,_,rest⟩ := Border.Sequence.split all
  obtain ⟨r,mid,_⟩ := Border.Sequence.split rest
  exact ⟨l,r,mid⟩

theorem Snapshot.window (sn : Snapshot a' D (a'.currentData us vs rim) name) (s : Surface D k q c)
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (ord : spine (a'.currentData us vs rim) = (slice q us vs).full)
    (limit : Bool → Word) :
    let x := a'.currentData us vs rim
    ∃ w : SpineBack.Window, w.sites = slice q us vs ∧ w.cuts = spans q ∧ w.limit = limit ∧
      PinCourse.Interval x w ∧ PinCourse.Exact x w J G := by
  obtain ⟨live,logic⟩ := sn.graph s cut
  exact PinCourse.choose live.graph logic _ _ limit ord (span_exact q) (inside logic ord)

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
