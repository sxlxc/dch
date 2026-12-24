module

public import DCH.Parametric.TicketTreeFlagsCommit
import Mathlib.Tactic

/-! Search, rotation, allocation and flag initialization in one physical call.
The calling program retains register 18 for a subsequent constant-time change. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree.Flags
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical

variable {h frame k : ArenaRows} {s t : Wide} {b : TicketBook} {d e : Directory} {p q : Point}
  {n i j : ℕ} {f : Point → Status} {r : Record}

def prepare : Script 24 6 := .seq (assign (.copy 16 23)) (assign (.clear 19))

def get : Routine 24 6 :=
  .seq 0 (prepare.code 0) (.seq 0 (TicketTree.issue.bank 1) ((commit observe).code 0))

def budget := 64+54*factor

theorem get_runs (a : State h s f n) (heap : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (x : s.reg 6=.scalar p.1) (y : s.reg 13=.scalar p.2) (limit : n≤2^(j+1)) :
    ∃t k i,get.Runs s t (budget*(j+1)) (s.size+2) ∧ t.heap=k ∪ frame ∧
      k.Disjoint frame ∧ Ready k t f (n+1) p ∧ t.reg 18=.ptr i ∧ t.reg 20=encode i (f p) := by
  let u := (s.put 23 (s.reg 16)).put 19 .nil
  have start : prepare.exec s=some u := rfl
  have init := (prepare.sound 0 start).1
  obtain ⟨d,b,v⟩ := a
  have local_ : Valid h u f n d b := v.transfer ⟨rfl,rfl,rfl⟩
  obtain ⟨l,g,e,run,out⟩ := call (p:=p) (core u) heap dis local_.tree x y rfl
  let mid := l.extend (Store.extra (K:=1) u)
  have go := TicketTree.issue.bank_runs (Store.extra (K:=1) u) run
  unfold core at go
  rw [Store.extend_base] at go
  have callOut : Output h frame (core mid) d (b.intern p).ret p g e := by
    simpa [mid,core] using out
  obtain ⟨i,cert⟩ := local_.issue callOut rfl
  obtain ⟨t,k,resolve,union,apart,ready,ptr,value⟩ := cert.resolve out.union out.apart
  refine ⟨t,k,i,(Routine.seq_runs 0 init (Routine.seq_runs 0 go resolve)).mono ?_ ?_,
    union,apart,ready,ptr,value⟩
  · have le := price v.tree.model (v.tickets.trans limit)
    have low : prepare.cost≤4 := by decide
    unfold budget
    nlinarith only [le,low]
  · exact max_le (Nat.le_add_right ..) (max_le le_rfl go.output_size)

end DCH.Parametric.Outer.Catalog.TicketTree.Flags
