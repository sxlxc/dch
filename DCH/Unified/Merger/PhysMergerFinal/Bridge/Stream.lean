module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Witness
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Collect
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Surviving
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Retarget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {mid : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out}
variable {q z : Loc} {d dir : Bool} {τ : Params} {o : OwnerRec} {i j : ℕ} {x : Data}
open Set
open Launch (oldInner edited family)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
variable {div : Heap} {east : Bool} {item : Event}
  {eqn : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)}
  {ask₀ : Exact.Query}

open Contact (separator divider firstNode lastNode)
variable {s t : State} {es : List Reverse.Entry} {events : List Event}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}

structure Searches (w : Work root I J K G u b flip p xs h f src out)
    (events : List Event) (div : Heap) : Prop where
  stream : LocalSearch.Stream (Emit.eventHeap events) (div ∪ (w.ext ∪ f)) J.points [] events
  located : ∀ᶠ τ in levels, ∀ v ∈ events, Located w.data v τ

theorem stream (a : Ticket.Output w τ s t es bands events div)
    (ok : ∀ v ∈ events, (∃ base, Schedule.Valid base J.points [] v) ∧
      Nonempty (Clipped (div ∪ (w.ext ∪ f)) v)) :
    LocalSearch.Stream (Emit.eventHeap events) (div ∪ (w.ext ∪ f)) J.points [] events := by
  have src : LocalSearch.Stream t.heap (div ∪ (w.ext ∪ f)) J.points [] events :=
    a.log.stream (fun v m => ⟨(ok v m).1,(ok v m).2,a.storage.sep _ (event_live m)⟩)
  apply src.move
  intro i m
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
  exact (event_read a.log.unique hv).trans (a.log.live _ hv).symm

theorem retargeted (a : Ticket.Output w τ s t es bands events div)
    (ready : ∀ v ∈ events, ∃ q, Solution (div ∪ (w.ext ∪ f)) J.points v q ∧
      ∀ᶠ τ in levels, Located w.data (retarget v q) τ) :
    ∃ pick, Searches w (events.map (Ticket.retarget pick)) div := by
  obtain ⟨pick,ok,loc⟩ := gather ready
  have eq (v : Event) (m : v ∈ events) :
      Ticket.retarget pick v = retarget v (pick v) := by
    unfold Ticket.retarget retarget
    congr 1
    have same (q : Update.Query) (z : SymbolicBridgeSearch.SymSep) (i : ℕ)
        (ez : q.z = z) (ei : q.sep = i) : {q with z := z, sep := i} = q := by
      subst z i;rfl
    exact same _ _ _ (ok v m).1 (ok v m).2.1
  refine ⟨pick,stream (a.retarget pick) ?_,?_⟩
  · intro v m
    obtain ⟨u,mem,rfl⟩ := List.mem_map.mp m
    rw [eq _ mem]
    exact (ok u mem).2.2
  filter_upwards [loc] with t facts
  intro v m
  obtain ⟨u,mem,rfl⟩ := List.mem_map.mp m
  rw [eq _ mem]
  exact facts u mem

theorem uniform (actual : Built w) (edit : PerturbedEdit I K b p xs J G flip)
    (runs : ∀ᶠ τ in levels, ∃ es bands, Ticket.Output w τ s t es bands events div ∧
      Nonempty (Second.Repaired bands)) :
    ∃ pick, Searches w (events.map (Ticket.retarget pick)) div := by
  obtain ⟨_,_,_,a,_⟩ := runs.exists
  apply retargeted a
  intro v m
  have slot : v.query.sep ∈ div := by
    rw [←Finmap.mem_keys,a.keys,List.mem_toFinset]
    exact List.mem_map_of_mem m
  apply solve (backing a.split slot) (fun τ => painted τ J G)
  filter_upwards [runs,protected_arcs actual edit,w.ordered] with τ current safe ordered
  obtain ⟨es,bands,tk,⟨rep⟩⟩ := current
  obtain ⟨ctx,_⟩ := ordered
  exact ⟨ctx.chains,safe,witnessed ctx rep tk m⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
