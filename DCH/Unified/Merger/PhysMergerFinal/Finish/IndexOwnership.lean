module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexAllocated
import Mathlib.Tactic

/-! Matching allocated owner rows to the crossing list without depending on row order. -/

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
  {job : Start.Work root I J K G u b flip p xs h f src out} {bg : Basis job}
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

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open LocalSearch (Clipped Fence)
open CrossingWire (restrictRows restrictRows_lookup QueueRows)
open SymbolicBridgeSearch (SymSepRow TaggedPointRow)
variable {finalHeap phy : Heap} {e : Event} {ys : List Event}

open ArchivePath (Walk)
open BackPrep (FreshSites siteLinkHeap)
open CrossingWire (sideSites)
variable {first : First a target elapsed τ} {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}

open BackChain (Preparation)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}

variable {plan : Plan} {win : Hull.Window} {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}

variable {beforeHeap : Heap} {ls rt : Tip.Register} {c : Cut} {z : Choice job d}
  {pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩}


open Indexing
open HitBalance (edge)
variable {σ : Loc → Loc} {keep : Bool → List SiteData}

namespace Indexing
variable {left right : Word}

variable {ids : List ℕ} {z y' : SiteData} {j : Job} {it : Item} {row : Row}
  {ss : List SiteData} {word : Word}

def allocated (jobs : List Job) (ids : List ℕ) (z : SiteData) : SiteData :=
  if e : ∃ p ∈ jobs.zip ids, p.1.site = z then
    z.assign (e.choose.1.owner e.choose.2)
  else z

def assignedSide (jobs : List Job) (ids : List ℕ) (ps : List Item) (sta change : List SiteData)
    (b d : Bool) := plainSide b d sta change ++ (sideSites ps d).map (allocated jobs ids)

theorem allocated_addr (jobs : List Job) (ids : List ℕ) (z : SiteData) :
    (allocated jobs ids z).addr = z.addr := by unfold allocated;split <;> rfl

theorem allocated_inner (jobs : List Job) (ids : List ℕ) (z : SiteData) :
    (allocated jobs ids z).inner = z.inner := by unfold allocated;split <;> rfl

theorem assigned_refers (job : Work root I J K G u b flip p xs h f src out) (jobs : List Job)
    (ids : List ℕ) (ps : List Item) (sta change : List SiteData) (d : Bool) (bg : Basis job := .original job) :
    Refers (bg.segment ps sta change d) (assignedSide jobs ids ps sta change b d) := by
  constructor <;>
    simp [Basis.segment,assignedSide,List.map_map,Function.comp_def,allocated_addr,allocated_inner]

theorem assignment_header (a : Assignments x h jobs events) (mj : j ∈ jobs) :
    h.lookup j.site.addr = some (siteRow j.site j.before j.after_) := by
  induction jobs generalizing events with
  | nil => contradiction
  | cons z zs ih =>
    cases events with
    | nil => contradiction
    | cons _ _ =>
      rcases List.mem_cons.mp mj with rfl|m
      · exact a.1.header
      exact ih a.2 m

theorem in_jobs (ord : CrossingWire.ItemJobs x ps jobs) (frame : Heap) (m : it ∈ ps) :
    ∃ j ∈ reheader frame jobs, j.site = it.site := by
  induction ord with
  | nil => contradiction
  | cons spec tail ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self,rfl⟩
    obtain ⟨j,mj,e⟩ := ih m
    exact ⟨_,.tail _ mj,e⟩

theorem zipped (a : List.Forall₂ (fun (j : Job) i => j.Written k i) jobs ids) :
    (∀ j ∈ jobs, ∃ p ∈ jobs.zip ids, p.1 = j) ∧
      ∀ p ∈ jobs.zip ids, p.1 ∈ jobs ∧ p.2 ∈ ids ∧ p.1.Written k p.2 := by
  induction a with
  | nil => simp
  | cons h _ ih =>
    constructor
    · intro j m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,List.mem_cons_self,rfl⟩
      obtain ⟨p,h,e⟩ := ih.1 j m
      exact ⟨_,.tail _ h,e⟩
    intro p m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨List.mem_cons_self,List.mem_cons_self,h⟩
    obtain ⟨mj,mi,eq⟩ := ih.2 p m
    exact ⟨.tail _ mj,.tail _ mi,eq⟩

theorem Allocated.assignment (a : Allocated job plan k archive boxes ids bg)
    (m : ∃ j ∈ plan.jobs, j.site = z) :
    ∃ j ∈ plan.jobs, ∃ i ∈ ids, j.site = z ∧ j.Written k i ∧
      allocated plan.jobs ids z = z.assign (j.owner i) := by
  obtain ⟨j,mj,e⟩ := m
  obtain ⟨p,mp,rfl⟩ := (zipped a.writes).1 _ mj
  have yes : ∃ p ∈ plan.jobs.zip ids, p.1.site = z := ⟨_,mp,e⟩
  obtain ⟨m1,m2,wr⟩ := (zipped a.writes).2 _ yes.choose_spec.1
  exact ⟨_,m1,_,m2,yes.choose_spec.2,wr,by rw [allocated,dite_eq_left yes]⟩

def Under (h : Heap) (z : SiteData) := ∀ o ∈ z.owner, h.lookup o.addr = some (ownerRow o z.addr)

theorem Allocated.header (a : Allocated job plan k archive boxes ids bg)
    (m : ∃ j ∈ plan.jobs, j.site = z) (prep : Prepared plan) :
    let y := allocated plan.jobs ids z
    Under k y ∧ y.owner ≠ none ∧
      ∃ p q, k.lookup y.addr = some (siteRow y p q) ∧
        plan.frame.lookup z.addr = some (siteRow z p q) := by
  obtain ⟨j,mj,i,_,rfl,wr,eq⟩ := a.assignment m
  dsimp only
  rw [eq]
  refine ⟨?_,by simp [SiteData.assign],_,_,wr.2,assignment_header prep.wire.assignments mj⟩
  intro o n
  obtain rfl := Option.some.inj n
  exact wr.1

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
