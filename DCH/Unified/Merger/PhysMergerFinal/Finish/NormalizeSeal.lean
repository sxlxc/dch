module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.JoinedRun
public import DCH.Unified.Merger.DisjointCoreCreate.TreeClose
import Mathlib.Tactic

/-! Packing a nonempty ordinary tree with both sentinels and locally owned pointer fields. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace Normal
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Split)
open FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem Row
open FingerTree24SplitJoin (Rep)
open SplitterFast DisjointCoreCreate
open Splitter.Full (Side protect overlay protect_runs flip_runs)
open scoped Classical
open DisjointCoreTwoPhase (traversal)

variable {s t : Mem} {xs ys zs : List Item} {p q : ℕ} {a g b f h : Rows}
  {es : Entries} {c : ProtectedColoring es.length} {w : Word} {v : Regs}
  {back : Bool} {far credit : ℕ}
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

def Fresh (w : Word) (es : Entries) (p : ℕ) (h : Heap) :=
  Payload.Sealed w es p h ∧ Wrapped false Single w es (SplitterIO.allBoth es) p h

theorem fresh_runs (rep : Rep (s.reg 0) (s.reg 24) (s.reg 25) es p a)
    (heap : s.heap = a ∪ f) (dis : a.Disjoint f) (ne : es ≠ []) :
    ∃ t h, fastSplitter.close.Runs s t 42 (s.size+1) ∧ Split t.heap h f ∧
      Fresh (t.reg 0) es (openPhi es p) h := by
  let u := s.put 27 .nil
  have cp : Splitter.Full.testInit.Runs s u 1 s.size := Assignment.runs rfl
  have us : u.size = s.size := rfl
  obtain ⟨xs,model,rfl,left,right⟩ := rep.unpack
  rcases model with ⟨nil,rfl,rfl,rfl⟩ | ⟨root,rt,tree⟩
  · exact (ne rfl).elim
  have ur : u.reg 0 = .ptr root := by simp +decide [u,Store.put,rt]
  have test : (Comparison.equal 0 27).target u = some false := by
    simp [Comparison.target,u,Store.put,rt]
  obtain ⟨v,go,hv,safe,r⟩ := Payload.prepare tree ur
    (by simp +decide [u,Store.put,left,FingerTree24SplitJoin.endWord,firstPtr])
    (by simp +decide [u,Store.put,right,FingerTree24SplitJoin.endWord,lastPtr]) heap
  obtain ⟨t,h,last,out,d,_,hdr⟩ := pack_runs false (hv.trans heap) dis
  have := go.output_size
  exact ⟨t,h,(Routine.seq_runs 27 cp (Routine.branch_runs test (Routine.seq_runs 27 go last))).mono
    le_rfl (by omega),⟨out,d⟩,Payload.packed tree r hdr safe,_,_,hdr,r⟩

def pure (es : Entries) (back : Bool) : ProtectedColoring es.length :=
  if back then ⟨⟨es.length,Nat.lt_succ_self _⟩,⟨es.length,Nat.lt_succ_self _⟩⟩
  else ⟨0,0⟩

def vacant (back : Bool) : Fin 10 := if back then 4 else 0

theorem empty_open {i : ℕ} {row : Row}
    (rep : Wrapped true JoinedRep (.ptr i) es c p h)
    (head : h.lookup i = some row) (nil : row (vacant back) = .nil) :
    Wrapped true JoinedRep (.ptr i) es (pure es back) p h := by
  obtain ⟨v,g,hdr,xs,ys,zs,k,j,a,b,l,eq,ord,valid,val⟩ := rep
  refine ⟨v,g,hdr,xs,ys,zs,k,j,a,b,l,eq,ord,⟨⟨valid.bracket.ordered,
    valid.bracket.bounded,?_,?_⟩⟩,val⟩
  all_goals
    obtain ⟨i',e,_,rfl⟩ := hdr
    cases e
    rw [Finmap.lookup_insert] at head
    obtain rfl := Option.some.inj head
    have len := size_eq eq
    simp only [List.length_append] at len
  · cases back
    · have m : v 0 = .nil := nil
      have shape := l.root
      rw [m] at shape
      cases shape
      exact le_rfl
    simp [pure];omega
  cases back
  · simp [pure]
  have m : v 7 = .nil := nil
  have shape := l.side.shape
  rw [m] at shape
  cases shape
  simp only [List.length_nil,Nat.add_zero] at len
  simp [pure];omega

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish
