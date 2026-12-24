module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OuterWords
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IncidentTargets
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

open SpineCore.Init SpineCore.Init.Cross OwnerPatch
open TieBookWrapper (Row)
variable {o v : OwnerRec} {base placed : Heap} {tab : IncidentTable}

theorem Surface.chain (s : Surface D k q c) :
    ∃ base placed tab, LiveGraph job.x root base placed tab ∧ Logical job.x I K u ∧
      (∀ o ∈ owners job.x, OwnerPatch.Linked job.x tab h o) ∧
      ∀ o ∈ owners job.x, o ∉ damageOwners job.x job.lo job.a.pivot job.hi →
        OwnerPatch.Linked job.x tab job.ext o := by
  obtain ⟨_,⟨base,tab,g,live,logic,_⟩,_⟩ := s.graph.canonical
  obtain ⟨t,⟨k,geo,_,outer⟩,model⟩ := (job.post.links.and (SpineBack.models logic)).exists
  refine ⟨_,_,_,live,logic,fun _ m => past live logic.bare model geo m,?_⟩
  intro o mo free
  obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp mo
  exact linked live logic.bare model geo mo (outer z mz o own free)

def notes64 (q : Routed r y events div initial final s a elapsed work) :=
  Repair.moreNotes (regs q ∘ Repair.serviceSlot)

theorem Surface.tokens (s : Surface D k q c) : OwnerPatch.Tokens (notes64 q) := by
  obtain ⟨_,_,_,_,_,links,_⟩ := s.chain
  intro p ok
  obtain ⟨o,inc,_,cap⟩ := s.contacts.eligible ok
  obtain ⟨_,_,_,row,lk,ptr⟩ := links o inc.mem
  obtain ⟨r,rd,one,two⟩ := cap.owner
  cases Option.some.inj (lk.symm.trans rd)
  change notes64 q (Ticket.caption p.2 2) = row 6 at one
  change notes64 q (Ticket.caption p.2 3) = row 7 at two
  rw [one,two,show row 6 = _ from ptr true,show row 7 = _ from ptr false]
  exact ⟨Snapshot.pointer _,Snapshot.pointer _⟩

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
