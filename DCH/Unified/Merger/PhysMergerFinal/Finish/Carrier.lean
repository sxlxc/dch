module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Execute
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Jobs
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


def wireFrame (archive ext f : Heap) := archive ∪ (ext ∪ f)
def emitted (es : List Event) := Emit.collect es []

structure Carrier (y : DisjointCoreTwoPhase.State) (events : List Event)
    (div archive ext f : Heap) : Prop where
  eq : y.heap = div ∪ (CrossingWire.eventHeap (emitted events) ∪ wireFrame archive ext f)
  separate : (CrossingWire.eventHeap (emitted events)).Disjoint (wireFrame archive ext f)
  boxes : div.Disjoint (wireFrame archive ext f)
  blocks : archive.Disjoint (ext ∪ f)
  head : y.reg (port 0) = headE (emitted events)
  nil : y.reg (port 8) = .nil

theorem Carrier.inc (a : Carrier y events div archive job.ext f) :
    Contains job.ext (wireFrame archive job.ext f) := by
  intro i r rd
  have hit : i ∈ job.ext ∪ f := Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd))
  rw [wireFrame,Finmap.lookup_union_right (fun m => a.blocks _ m hit)]
  exact TieBookWrapper.leftRead rd

theorem heap_eq (events : List Event) :
    Emit.eventHeap events = CrossingWire.eventHeap events := by
  induction events with
  | nil => rfl
  | cons e es ih => rw [Emit.eventHeap,CrossingWire.eventHeap,ih]

theorem carrier {first : First a target elapsed τ}
    (p : Passage first s y events div initial final work) :
    ∃ archive, Carrier y events div archive job.ext f ∧
      Split p.result.heap (CrossingWire.eventHeap (emitted events)) archive := by
  have pub := p.result.published
  have dst := pub.split
  obtain ⟨rest,log⟩ := Emit.stream_split pub.schedule.stream
  rw [heap_eq] at log
  have sub : Contains (CrossingWire.eventHeap (emitted events)) p.result.heap := by
    intro i r rd
    have m : i ∈ p.result.heap := by
      have mem := Finmap.mem_of_lookup_eq_some rd
      rw [← Finmap.mem_keys,CrossingWire.eventHeap_keys,List.mem_toFinset] at mem
      rw [← Finmap.mem_keys,pub.keys,List.mem_toFinset]
      exact List.mem_append_right _ mem
    have lk := log.read rd
    rwa [dst.eq,Finmap.lookup_union_left m] at lk
  obtain ⟨g,sp,_⟩ := separate sub
  have sep := dst.sep
  rw [sp.eq,rows_disjoint_union_left] at sep
  have dis := rows_disjoint_union_right.mp sep.2
  obtain ⟨_,q,_⟩ := pub.exactQueue
  refine ⟨g,⟨?_,rows_disjoint_union_right.mpr ⟨sp.sep,(rows_disjoint_union_right.mp sep.1).2⟩,
    rows_disjoint_union_right.mpr ⟨rows_disjoint_comm dis.1,pub.partition.sep⟩,dis.2,
    pub.schedule.head,q.nil⟩,sp⟩
  rw [(dst.swap pub.partition.sep).1.eq,sp.eq,Finmap.union_assoc]
  rfl

end DCH.Unified.Merger.PhysMergerFinal.Finish
