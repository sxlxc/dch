module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanDeleted
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open CertRefine
open SymbolicBridgeSearch (SymSep SymSepRow)
open GuardWindowBridge Schedule
variable {S T U : Finset Point} {H : Finset Shortcut} {e : EdgeEquality S T H}
  {xs ys : List Loc} {v : Loc}

def separator (q : Exact.Query) : SymSep :=
  .meet q.a.point q.b.point q.c.point q.d.point q.a.cache q.b.cache q.c.cache q.d.cache

def divider (q : Exact.Query) : TieBookWrapper.Row :=
  ![.scalar 1,.ptr q.a.cache,.ptr q.b.cache,.ptr q.c.cache,.ptr q.d.cache,.nil,.nil,.nil,.nil,.nil]

def firstNode (east : Bool) (q : Exact.Query) := if east then q.c else q.a
def lastNode (east : Bool) (q : Exact.Query) := if east then q.b else q.d

def Node (h : Heap) (v : Loc) :=
  (∃ row, h.lookup v.cache = some row ∧ row 6 = .ptr v.addr) ∧
    ∃ row, h.lookup v.addr = some row ∧ row 5 = .ptr v.node

theorem Node.mono {h : Heap} (at_ : Node f v) (inc : Seed.Contains f h) : Node h v := by
  obtain ⟨⟨_,a,b⟩,_,c,d⟩ := at_
  exact ⟨⟨_,inc _ _ a,b⟩,_,inc _ _ c,d⟩

theorem nodes {d : Bool} (lane : SpineFront.LaneRows f d xs) (mem : v ∈ xs) : Node f v := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨_,_,⟨_,loc,_,_,_,_,_,nd,_⟩,_,cache,_,ptr⟩ := lane.cells i hi
  exact ⟨⟨_,cache,ptr⟩,_,loc,nd⟩

theorem Result.nodes {d : Bool} (r : Result f east τ xs ys U e s q)
    (lane : SpineFront.LaneRows f d xs) (other : SpineFront.LaneRows f (!d) ys) :
    Node f (firstNode east q) ∧ Node f (lastNode east q) := by
  cases east
  · exact ⟨Contact.nodes lane r.first.1,Contact.nodes other r.second.2⟩
  exact ⟨Contact.nodes other r.second.1,Contact.nodes lane r.first.2⟩

theorem Result.column (r : Result f east τ xs ys U e s q) :
    (separator q).denomNeZero τ ∧ (separator q).evalX τ = e.point.1 :=
  ⟨r.exact.1,congrArg Prod.fst r.exact.2⟩

theorem separator_row {h : Heap} {i : ℕ} (ready : q.ready f) (inc : Seed.Contains f h)
    (row : h.lookup i = some (divider q)) : SymSepRow h i (separator q) := by
  have copy (w : Loc) (cached : TaggedPointRow f w.cache w.point) :
      SymbolicBridgeSearch.TaggedPointRow h w.cache w.point := by
    obtain ⟨_,lk,fields⟩ := cached
    exact ⟨_,inc _ _ lk,fields⟩
  exact ⟨_,row,rfl,rfl,rfl,rfl,rfl,copy _ ready.1,copy _ ready.2.1,copy _ ready.2.2.1,
    copy _ ready.2.2.2⟩

end DCH.Unified.Merger.TwoPhaseEngine.Contact
