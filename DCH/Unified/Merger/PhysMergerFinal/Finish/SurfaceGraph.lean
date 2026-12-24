module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceEndpoints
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

abbrev Body.currentData (a' : Body q c) (us vs : List SiteData) (rim : List Loc) :=
  a'.nextData (Outlook.side us) (Outlook.side vs) rim

theorem slice_ports (q : Routed r y events div initial final s a elapsed work)
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (sw : w.sites = slice q us vs) :
    w.left = job.l ∧ w.right = job.right ∧ w.fresh = feeds q.pass 2 := by
  obtain ⟨l,r⟩ := Boundary.names job cut
  rw [l,r,Window.left,Window.right,Window.fresh,sw]
  exact ⟨Indexing.refresh_addr _ _,Indexing.refresh_addr _ _,Indexing.refresh_addr _ _⟩

theorem Snapshot.circuit (sn : Snapshot a' D (a'.currentData us vs rim) name) (s : Surface D k q c)
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (sw : w.sites = slice q us vs) :
    PinCourse.Circuit (a'.currentData us vs rim) (a'.sewn D name) w := by
  obtain ⟨sub,all⟩ := s.members (a':=a') (rim:=rim) cut
  obtain ⟨l,r,head⟩ := slice_ports q cut sw
  have links := sn.paths s cut sub
  refine ⟨?_,by rw [l,r];exact links.1,by rw [head];exact links.2,?_,?_⟩
  · intro z m no
    have mem : z ∈ w.sites.full := sw.symm ▸ all _ m no
    have here := List.mem_map_of_mem (f:=SiteData.addr) mem
    simp only [Window.left,Window.right,Window.fresh,Slice.full,List.map_append,List.mem_append] at *
    tauto
  · exact fun _ mo _ rd => sn.owner_ports s mo rd
  exact GateRows.endpoints sn s (fun _ => rfl)

theorem Snapshot.graph (sn : Snapshot a' D (a'.currentData us vs rim) name)
    (s : Surface D k q c) (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs)) :
    let x := a'.currentData us vs rim
    LiveGraph x c.plan.hull.root (GraphRows.base x c.plan.hull.root (a'.restored x D name))
      (GraphRows.placed x c.plan.hull.root a'.nextTable (a'.restored x D name)) a'.nextTable ∧
      BareLogical x J G name := by
  let w : SpineBack.Window := ⟨slice q us vs,fun _ => ⟨[],[],[]⟩,fun _ => [],fun _ => [],
    fun _ => [],fun _ => .nil,fun _ => .nil,fun _ => List.nil_subset _⟩
  exact sn.live s (sn.circuit s cut (w:=w) rfl) (s.members cut).1

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
