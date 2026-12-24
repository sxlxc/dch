module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Facing
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Columns
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Identify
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

theorem witnessed (ctx : Stage2Input τ (frontSource w.post))
    (rep : Second.Repaired bands) (a : Ticket.Output w τ s t es bands events div)
    (m : item ∈ events) :
    ∃ d l r, Crossing w.data (div ∪ (w.ext ∪ f)) J.points (painted τ J G) item τ d l r := by
  obtain ⟨⟨east,e⟩,mem,ask₀,found,fields,eq,rd⟩ := a.stamp m
  change Ticket.Found w τ east e ask₀ at found
  change item.row = Ticket.fields east ask₀ item.query.sep (item.row 3) at fields
  obtain ⟨other,same⟩ : ∃ other : EdgeEquality (edited w τ) (oldInner w τ) ∅,
      other.point = e.point := by
    rcases mem with mem|ext
    · exact Ticket.swap rep (Ticket.column_range rep.tiling mem)
    obtain ⟨other,same,_⟩ := ext.2
    exact ⟨other,same⟩
  have known := backing a.split (Finmap.mem_of_lookup_eq_some rd)
  have first := first_side ctx found.first.1 found.first.2 found.left found.right
  have last := second_side ctx found.second.1 found.second.2 found.facing found.along other same
  refine choose_edges (east:=east) (ask₀:=ask₀) first last ?_ ?_ ?_ ?_ ?_ ?_
    ⟨e.point,front_equiv ctx e,rfl⟩ ?_
  · rw [fields];rfl
  · rw [fields];rfl
  · rw [eq];exact Contact.separator_row found.ready known.inc (a.split.read rd)
  · rw [eq]
    intro v mv
    simp only [separator,SymbolicBridgeSearch.SymSep.points,List.mem_cons,List.not_mem_nil,
      or_false] at mv
    rcases mv with rfl|rfl|rfl|rfl
    · exact in_pool w _ _ found.first.1
    · exact in_pool w _ _ found.first.2
    · exact in_pool w _ _ found.second.1
    exact in_pool w _ _ found.second.2
  · intro F p q
    refine ⟨p,q,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals rw [fields] at p q ⊢
    all_goals first | rfl | exact p | exact q
  · rw [eq];exact found.column.1
  rw [eq];exact found.column.2

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
