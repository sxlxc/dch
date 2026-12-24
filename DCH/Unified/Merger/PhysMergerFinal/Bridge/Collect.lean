module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Front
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

variable {events : List Event} {pool : Finset Point} {g : Heap}

theorem event_live (m : item ∈ events) : item.slot ∈ Emit.eventHeap events := by
  rw [←Finmap.mem_keys, Emit.event_keys,List.mem_toFinset]
  exact List.mem_map_of_mem m

theorem event_read (nd : (events.map Event.slot).Nodup) (m : item ∈ events) :
    (Emit.eventHeap events).lookup item.slot = some item.row := by
  obtain ⟨v,n,eq,rd⟩ := Emit.event_read item.slot (event_live m)
  cases List.inj_on_of_nodup_map nd n m eq
  exact rd

theorem gather
    (ready : ∀ v ∈ events, ∃ q, Solution g pool v q ∧
      ∀ᶠ τ in levels, Located x (retarget v q) τ) :
    ∃ pick : Event → Update.Query, (∀ v ∈ events, Solution g pool v (pick v)) ∧
      ∀ᶠ τ in levels, ∀ v ∈ events, Located x (retarget v (pick v)) τ := by
  let pick (v : Event) := if m : v ∈ events then (ready v m).choose else v.query
  refine ⟨pick,fun v m => ?_,(eventually_all_finite events.finite_toSet).mpr ?_⟩
  · rw [show pick v = _ from dite_eq_left m]
    exact (ready v m).choose_spec.1
  intro v m
  change v ∈ events at m
  rw [show pick v = _ from dite_eq_left m]
  exact (ready v m).choose_spec.2

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
