module

public import DCH.Parametric.TicketTreeNew
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! The native intern call on a represented directory. On a hit the saved
address is the old payload. Only the missing case executes the allocator. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


def decideMiss : Comparison (16+3) := .equal 5 15
def choose : Program := .branch decideMiss newPoint ((save false).code 0)
def intern : Program := .seq 0 (find.bank 3) choose

def cost (d : Directory) := fee d.tree.depth+toll d+33

theorem choose_runs {d b p} (s : Work) (rep : At s.heap d b) (arg : Input s.base b d p)
    (nilreg : s.reg 15=.nil) (res : result d.ids d.read (s.reg 5) (query d.read (toLex p) d.tree)) :
    ∃ t e, choose.Runs s t (toll d+23) (s.size+2) ∧
      Ready t e (b.intern p).ret p ∧ Change s.heap t.heap d e := by
  have read_ := (LineMap.lookup_ok b.index p).1
  rcases rep.located res with ⟨blank,absent⟩ | ⟨i,member,j,ptr,old,entry⟩
  · have miss : decideMiss.target s=some true := by simp [decideMiss,Comparison.target,blank,nilreg]
    have ret : (b.intern p).ret=b.push p := by simp [TicketBook.intern,read_,absent]
    obtain ⟨t,e,go,ok,change⟩ := new_runs s rep arg
    have branch := Routine.branch_runs (P:=newPoint) (Q:=(save false).code 0) miss go
    rw [ret]
    exact ⟨t,e,branch.mono le_rfl (by omega),ok,change⟩
  · have hit : decideMiss.target s=some false := by simp [decideMiss,Comparison.target,ptr,nilreg]
    have ret : (b.intern p).ret=b := by simp [TicketBook.intern,read_,old]
    obtain ⟨u,go,ready,heap,_,bank⟩ := save_runs s arg false
    have branch := Routine.branch_runs (P:=newPoint) (Q:=(save false).code 0) hit go
    rw [ret]
    rw [ptr] at bank entry
    refine ⟨u,d,branch.mono (by omega) (by omega),⟨heap ▸ rep,ready.rt,i,member,bank,?_⟩,?_⟩
    · simpa [TicketBook.tag,old] using entry
    · rw [heap];exact Change.refl ..

theorem intern_runs {d b p} (s : Work) (rep : At s.heap d b) (arg : Input s.base b d p) :
    ∃ t e, intern.Runs s t (cost d) (s.size+2) ∧
      Ready t e (b.intern p).ret p ∧ Change s.heap t.heap d e := by
  obtain ⟨a,op,heap,pre,nil_,res⟩ := find_runs s.base rep arg
  have go := find.bank_runs s.extra op
  rw [Store.extend_base] at go
  let u := a.extend s.extra
  have ub : u.base=a := Store.base_extend ..
  have same : u.heap=s.heap := heap
  have ready : Input u.base b d p := ub.symm ▸ pre
  have terminal : u.reg 15=.nil := by change u.base.reg 15=_;rw [ub,nil_]
  obtain ⟨t,e,call,out,kept⟩ := choose_runs u (same.symm ▸ rep) ready terminal
    (by change result _ _ (u.base.reg 5) _;rw [ub];exact res)
  have full := Routine.seq_runs 0 go call
  have eq : u.size=s.size := congrArg (fun h => h.keys.card) same
  rw [same] at kept
  refine ⟨t,e,full.mono ?_ ?_,out,kept⟩
  · unfold cost; omega
  · change max s.size (u.size+2)≤_
    omega

end DCH.Parametric.Outer.Catalog.TicketTree
