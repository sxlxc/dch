module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Layout
public import DCH.Unified.Merger.PhysMergerFinal.Finish.WireAfterScrub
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

namespace Block
open Retiring
open CrossingWire (Item WireStore)
variable {ls rs : Tip.Register} {west : Choice job false} {east : Choice job true}
  {z : Store Wipe 10} {g post boxes : Heap} {wire : WireStore} {ps : List Item} {jobs : List Job}

theorem Carrier.ext {u : Heap} (c : Carrier y events div u job.ext f) :
    Contains job.ext y.heap := by
  intro i r rd
  have one := c.inc _ _ rd
  have two := Finmap.mem_of_lookup_eq_some one
  rw [c.eq,Finmap.lookup_union_right (fun m => c.boxes _ m two),
    Finmap.lookup_union_right (fun m => c.separate _ m two)]
  exact one

def install (r : Frame N) (z : Store Wipe 10) (ls rs : Tip.Register)
    (west : Choice job false) (east : Choice job true) :=
  RegisterMap.store (kit N) r.reg (written (r.reg ∘ layout _) ls rs west east z)

def code (N : ℕ) (b : Bool) := RegisterMap.program (dispatch b) (kit N)

structure Result (job : Work root I J K G u b flip p xs h f src out)
    (y : DisjointCoreTwoPhase.State) (events : List Event) (div : Heap)
    (a : Enclosed job mid) (target : RunMem) (elapsed : ℕ) (s : DisjointCoreTwoPhase.State)
    (initial final : Refine.Scratch) (work : ℕ) where
  ls : Tip.Register
  rs : Tip.Register
  low : Choice job false
  high : Choice job true
  archive : Heap
  t : Store Wipe 10
  base : Heap
  wire : WireStore
  post : Heap
  boxes : Heap
  items : List Item
  jobs : List Job
  choice : Choices job y.heap ls rs low high
  batch : WiredBatch low high y events div archive t base wire post boxes items jobs
  passages : ∀ᶠ τ in levels, ∃ first : First a target elapsed τ,
    ∃ p : Passage first s y events div initial final work,
      Split p.result.heap (CrossingWire.eventHeap (emitted events)) archive

def Result.output (q : Result job y events div a target elapsed s initial final work)
    (r : Frame N) := install r q.t q.ls q.rs q.low q.high

theorem code_runs (r : Frame N) (d : Saved job y (r.reg ∘ layout _)) (hp : r.heap = y.heap)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) (old : SpineFront.HistoricalTips job.x I K b)
    (search : Bridge.Searches job events div)
    (all : ∀ᶠ τ in levels, ∃ first : First a target elapsed τ,
      Nonempty (Passage first s y events div initial final work)) :
    ∃ q : Result job y events div a target elapsed s initial final work,
      (code N b).Runs r (q.output r) (cost b) y.size := by
  obtain ⟨_,_,⟨p⟩⟩ := all.exists
  obtain ⟨_,c,_⟩ := carrier p
  obtain ⟨t,v,u,eq⟩ := slate_eq r
  rw [hp] at eq
  obtain ⟨l,h,w,e,go,sel⟩ := select_runs d (Carrier.ext c) c.nil actual old edit t v
  obtain ⟨archive,z,g,wire,post,boxes,items,jobs,batch,trace⟩ :=
    wire_after_scrub w e actual edit search all
  let q : Result job y events div a target elapsed s initial final work :=
    ⟨l,h,w,e,archive,z,g,wire,post,boxes,items,jobs,sel,batch,trace⟩
  have run := dispatch_runs (extraRegs:=u) d c.nil sel go (batch.scrub.run rfl)
  exact ⟨q,BackChain.embed_runs _ eq run⟩
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
