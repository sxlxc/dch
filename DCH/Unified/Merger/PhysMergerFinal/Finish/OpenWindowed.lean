module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenStarts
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
set_option maxHeartbeats 220000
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
set_option maxHeartbeats 1400000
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


variable {us left right vs leading trailing : List SiteData} {l r' : Bool}

namespace Expanded

local notation "present" => a'.movingData us vs rim
local notation "grouped" => expandedSlice q us leading trailing vs


open EnclosedSpan SweepEdges SideRun PhysMergerStep Excursion

variable {sc : Margin.Scope job} {bank : Fin Board.DeviceWidth → Word} {n : ℕ} {word : Word}

theorem windowed (exp : Expanded q ctx us sc.us sc.vs vs l r')
    (rows : ctx.rows = leading ++ revised q ++ trailing)
    (input : PathInputs q ctx us vs leading trailing)
    (proofs : Booked D k q ctx)
    (sn : Provisional a' D present name)
    (fill : Fuse.AlignedFill q (us ++ sc.us) (sc.vs ++ vs) l r' leading trailing)
    (eqL : sc.l = us.map SiteData.addr) (eqR : sc.r = vs.map SiteData.addr)
    (served : Board.Served q first l r' sc bank leading trailing n)
    (rec_ : Recovered job l (bank (Board.tabs l r' 2)) word) :
    ∃ w : SpineBack.Window, w.sites = grouped ∧ w.cuts = spans q ∧
      w.limit = Opened.startLimit b l a.left word ∧
      PinCourse.Interval present w ∧ PinCourse.Exact present w J G ∧
      PinCourse.Circuit present (a'.sewn D name) w ∧ SavedColumns q present us vs ∧
      w.left = sc.l ∧ w.right = sc.r ∧ PlannedSweep q present w ∧
      Selective.Starts present w J G ∧ Selective.Local present w J G := by
  obtain ⟨w,sw,cuts,limit,interval,exact_,circuit,saved⟩ :=
    exp.window rows input proofs sn fill (Opened.startLimit b l a.left word)
  obtain ⟨live,logic⟩ := exp.graph rows input proofs sn
  have ord := exp.order rows proofs.clean proofs.edit proofs.search a'.alloc logic fill
  refine ⟨w,sw,cuts,limit,interval,exact_,circuit,saved,?_,?_,
    exp.planned rows sw ord proofs.clean proofs.edit,
    exp.starts rows proofs fill (from_served served) rec_ live.graph logic sw limit,exact_.local⟩
  · rw [Window.left,sw,eqL]
    exact Indexing.refresh_addr _ _
  rw [Window.right,sw,eqR]
  exact Indexing.refresh_addr _ _

end Expanded
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
