module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IncidentJobs
import Mathlib.Tactic

/-! The source locators of a scheduled job come from a reverse band or an old incident bridge. -/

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



open DisjointCoreCreate Relabel
open ArchiveNames
namespace Assemble
variable {ctx : Context q} (c : Records q ctx) (ids : List ℕ) (g : Heap)
  (pre post : Bool → List SiteData) (rim : List Loc)
  {z : SiteData} {o : OwnerRec} {d : Bool} {k : Heap} {j : Job}


open SpineCore.Init SpineCore.Init.Cross
open Reverse (EventAt)
open Contact (firstNode lastNode)
open Ticket (Trace Stamped Mark)
open Set
variable {item : Event} {pt : Mark job τ} {ms : List (Mark job τ)}
  {east : Bool} {e : EventAt job τ}

def Issued (job : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (j : Job) (m : Mark job τ) := ∃ ask, Ticket.Found job τ m.1 m.2 ask ∧
    j.a = firstNode m.1 ask ∧ j.b = lastNode m.1 ask

def OldJob (job : Work root I J K G u b flip p xs h f src out) (j : Job) :=
  ∃ d z, Ticket.Incident job d z ∧ z.leftSrc = j.a ∧ z.rightSrc = j.b

theorem marked_old (ctx : Stage2Input τ (frontSource job.post))
    (side : Ticket.Fringe job τ east ms)
    (prior : ms = [] ∨ ∃ o, Ticket.Incident job east o ∧ Ticket.OriginAt job τ east o ms)
    (m : pt ∈ ms) (issue : Issued job τ j pt) : OldJob job j := by
  rcases prior with rfl|⟨o,inc,e,ask,n,hit,orig⟩
  · contradiction
  have eq : pt = (east,e) := by
    have small := side.1
    rcases ms with _ | ⟨_,_ | ⟨_,_⟩⟩
    · contradiction
    · exact (List.mem_singleton.mp m).trans (List.mem_singleton.mp n).symm
    simp at small
  rw [eq] at issue
  obtain ⟨q,ready,s,t⟩ := issue
  cases Ticket.found_unique ctx (side.2 _ n).2 hit ready
  exact ⟨_,o,inc,orig.first.symm.trans s.symm,orig.last.symm.trans t.symm⟩

theorem item_job {x : Data} {ps : List CrossingWire.Item} {js : List Job}
    (order : CrossingWire.ItemJobs x ps js) (m : j ∈ js) :
    ∃ it ∈ ps, j.a = it.edges.source ∧ j.b = it.edges.target ∧ j.box = it.event.query.sep := by
  induction order with
  | nil => contradiction
  | @cons p ps js spec rest ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨p,List.mem_cons_self,rfl,rfl,rfl⟩
    obtain ⟨it,m,eq⟩ := ih m
    exact ⟨it,.tail _ m,eq⟩

theorem raw_event (m : j ∈ c.plan.jobs) :
    ∃ it ∈ events, j.box = it.query.sep ∧
      ∀ τ (a : Mark job τ), Stamped job τ div a it → Issued job τ j a := by
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
  obtain ⟨it,mem,l,r,e⟩ := item_job ctx.batch.order mu
  have ev : it.event ∈ emitted events := by
    rw [←ctx.batch.after_.originals.1];exact List.mem_map_of_mem mem
  obtain ⟨x,mx,ys,eq⟩ := Ticket.from_collect ev
  refine ⟨x,mx,e.trans (by rw [eq];rfl),?_⟩
  intro τ pt stamp
  obtain ⟨ask,found,wire,_⟩ := (ctx.batch.marks it mem).identify (show Stamped job τ div pt it.event by rw [eq]; exact Ticket.retie stamp rfl)
  exact ⟨ask,found,l.trans (by rw [wire];rfl),r.trans (by rw [wire];rfl)⟩

theorem trace (pass : Passage first s y events div initial final work) (m : j ∈ c.plan.jobs) :
    OldJob job j ∨ ∃ pt ∈ (Reverse.bands first).reverse.flatMap Ticket.ends, Issued job τ j pt := by
  obtain ⟨item,mem,_,issue⟩ := raw_event q c m
  obtain ⟨l,r,L,R,old₁,old₂,rows⟩ := pass.taken.origins
  obtain ⟨p,m,ok⟩ := Ticket.stamp_mem rows mem
  have found := issue _ p ok
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with n|n
    · exact .inl (marked_old first.pass.ctx L old₁ n found)
    exact .inr ⟨p,n,found⟩
  exact .inl (marked_old first.pass.ctx R old₂ m found)

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
