module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenGateMove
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

open Retiring
namespace OpenGates
variable {d e : Bool} {z z' : Cut} {l u v : Loc} {bank ls rs : Tip.Register} {i : ℕ}
  {row : TieBookWrapper.Row} {dst : Heap}
open Body

theorem endpoints (sn : Block.Provisional a' D x name) (s : Booked D k q ctx)
    (view : DeckView a' x) : CutEndpoints x (a'.sewn D name) := by
  intro d z mc
  have m := mc
  rw [view d] at m
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
  have input := indexed sn s my mc rfl
  obtain ⟨l,r,left,right,dst⟩ := a'.shorten_exact s.built s.edit (s.old b)
  have le : l = a'.join.t.heap := left.same
  have re : r = l := right.same
  have other (fl : flip = true) : y.addr ≠ u p := by
    obtain ⟨q,mq,e⟩ := List.mem_map.mp (c.read.pivot_in s.built fl)
    obtain ⟨_,n⟩ := Ticket.locate mq
    rw [←e]
    exact nonloc s.built s.edit my n List.mem_cons_self
  obtain ⟨off,_,_,key⟩ := cut_ne_lane sn.raw.unique_body mc List.mem_cons_self
  change y.addr ∉ x.all.map Loc.addr at off
  have kept : (a'.sewn D name).lookup y.addr = a'.join.t.heap.lookup y.addr := by
    rw [sewn_read (i:=y.addr) sn.updated sn.raw.unique (fun _ k => sn.raw.live
      (List.mem_cons_of_mem _ k)) key off,dst,re,le,detached_off other]
  rw [sn.fc.projection.lane]
  exact (transport (t:=a'.sewn D name) input
    (fun _ lk => ⟨_,kept.trans lk,rfl,rfl⟩)).relabel
    (Excursion.keep q.selected.choice.lo q.selected.choice.hi) _

end OpenGates
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
