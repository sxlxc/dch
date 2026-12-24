module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactSupport
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open Set Refine
open GuardWindowBridge Schedule
variable {S T U : Finset Point} {H : Finset Shortcut} {e : EdgeEquality S T H}
  {x : Data} {sd : Bool} {loc : Point → Loc} {lo hi : ℝ} {a : Event} {xs : List Event}
  {bank : State}

def crossing (east : Bool) (q : Exact.Query) (a : Event) (old : Line) : Crossing.Contact :=
  ⟨a.query,if east then q.b else q.a,q.c,q.d,old⟩

theorem geometry (log : Logged x sd f τ east e bank s t xs a)
    (_input : Input x sd f τ S T H loc) (_cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (_roof : RoofSite S T (discretize T H) H lo hi) (_range : e.point.1 ∈ Icc lo hi) (old : Line) :
    ∃ c : Crossing.Contact, c.query = a.query ∧ c.old = old ∧ Crossing.Geometry c (!east) τ e ∧
      c.source ∈ x.lane sd ∧ c.a ∈ x.lane (!sd) ∧ c.b ∈ x.lane (!sd) ∧
      ∃ row, t.heap.lookup c.query.sep = some row ∧
        row (if east then 2 else 1) = .ptr c.source.cache ∧
        row 3 = .ptr c.a.cache ∧ row 4 = .ptr c.b.cache := by
  have col := log.column
  obtain ⟨q,v,res,_,_,issued⟩ := log
  have exact_ := issued.valid
  rw [issued.symbolic] at exact_
  obtain ⟨row,lk,_,l,r,u,d,_⟩ := exact_
  refine ⟨crossing east q a old,rfl,rfl,⟨?_,res.facing,res.along,col.2.symm⟩,
    ?_,res.second.1,res.second.2,row,lk,?_,u,d⟩
  · cases east;exact res.left;exact res.right
  · cases east;exact res.first.1;exact res.first.2
  cases east;exact l;exact r

end DCH.Unified.Merger.TwoPhaseEngine.Contact
