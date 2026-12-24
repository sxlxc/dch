module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenGateEnds
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRetile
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

abbrev Body.movingData (a' : Body q c) (us vs : List SiteData) (rim : List Loc) :=
  a'.proposedData (Outlook.side us) (Outlook.side vs) rim

namespace Expanded

local notation "present" => a'.movingData us vs rim
local notation "grouped" => expandedSlice q us leading trailing vs

variable (exp : Expanded q ctx us left right vs l r')
  (rows : ctx.rows = leading ++ revised q ++ trailing)
  (input : PathInputs q ctx us vs leading trailing)
  (proofs : Booked D k q ctx)
  (sn : Provisional a' D (a'.movingData us vs rim) name)

include exp rows input proofs sn







theorem circuit (sw : w.sites = grouped) :
    PinCourse.Circuit present (a'.sewn D name) w := by
  obtain ⟨sub,all⟩ := exp.members (g:=a'.join.t.heap) (rim:=rim) rows proofs.clean proofs.edit a'.alloc
  have links := sn.paths proofs exp.outside rows input sub
  refine ⟨?_,?_,?_,fun _ mo _ rd => sn.owner_ports proofs input mo rd,
    OpenGates.endpoints sn proofs (fun _ => rfl)⟩
  · intro z m no
    have mem : z ∈ w.sites.full := sw.symm ▸ all _ m no
    have here := List.mem_map_of_mem (f:=SiteData.addr) mem
    simp only [Window.left,Window.right,Window.fresh,Slice.full,List.map_append,List.mem_append] at here ⊢
    tauto

  · rw [Window.left,Window.right,sw]
    exact (show Extract.line (a'.sewn D name)
        ((us.map (Incident.site (relabel q))).map SiteData.addr ++
         (vs.map (Incident.site (relabel q))).map SiteData.addr) from by
      change Extract.line _ ((Indexing.refresh (relabel q) us).map SiteData.addr ++
         (Indexing.refresh (relabel q) vs).map SiteData.addr)
      rw [Indexing.refresh_addr,Indexing.refresh_addr,←List.map_append]
      exact links.1)
  rw [Window.fresh,sw]
  exact (Indexing.refresh_addr (relabel q) (leading ++ q.pass.result.fresh.map Prod.snd ++ trailing)).symm ▸ links.2

theorem graph :
    LiveGraph present c.plan.hull.root (GraphRows.base present c.plan.hull.root (a'.restored present D name))
      (GraphRows.placed present c.plan.hull.root a'.proposedTable (a'.restored present D name)) a'.proposedTable ∧
      BareLogical present J G name := by
  let w : SpineBack.Window := ⟨grouped,fun _ => ⟨[],[],[]⟩,fun _ => [],fun _ => [],
    fun _ => [],fun _ => .nil,fun _ => .nil,fun _ => List.nil_subset _⟩
  exact sn.live proofs (exp.circuit rows input proofs sn (w:=w) rfl)
    (exp.members rows proofs.clean proofs.edit a'.alloc).1

theorem window
    (fill : Fuse.AlignedFill q (us ++ left) (right ++ vs) l r' leading trailing)
    (limit : Bool → Word) :
    ∃ w : SpineBack.Window, w.sites = grouped ∧ w.cuts = spans q ∧ w.limit = limit ∧
      PinCourse.Interval present w ∧ PinCourse.Exact present w J G ∧
      PinCourse.Circuit present (a'.sewn D name) w ∧ SavedColumns q present us vs := by
  obtain ⟨live,logic⟩ := exp.graph rows input proofs sn
  have ord := exp.order rows proofs.clean proofs.edit proofs.search a'.alloc logic fill
  obtain ⟨w,eq,cuts,start,pin,exact_⟩ :=
    PinCourse.choose live.graph logic _ _ limit ord (span_exact q) (Block.inside logic ord)
  exact ⟨w,eq,cuts,start,pin,exact_,exp.circuit rows input proofs sn eq,
    exp.saved rows proofs.clean proofs.edit a'.alloc logic⟩



end Expanded
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
