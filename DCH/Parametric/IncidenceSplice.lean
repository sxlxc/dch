module

public import DCH.Parametric.IncidencePayload
import Mathlib.Tactic

/-! Intrusive removal and insertion update the live rows in place. Both
programs handle aliasing at the sentinel of a singleton or empty list. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Incidence.Native
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open scoped Classical

def cut := Script.seq cutLoad cutStore
def add := Script.seq addLoad addStore

structure Edited (C : Code) (s t : Mem) (d : Sites) (m : Fields) (e : Tail) : Prop where
  execution : C.exec s=some t
  state : Holds d t.heap (values d m e)
  frame : Framed d s.heap t.heap
  saved : ∀j : Fin 10,j.val≤2 → t.reg j=s.reg j

theorem cut_exec {s : Mem} {d m e u i} (state : Holds d s.heap (values d m e))
    (line : Ref.line i∈d.live) (head : Ref.head u∈d.live)
    (p : m.prev (.line i)∈d.live) (n : m.next (.line i)∈d.live) (owned : m.owner i=some u) (pos : 0<m.count u)
    (atLine : s.reg 0=.ptr (d.address (.line i))) (zero : s.reg 2=.nil) (atHead : s.reg 3=.ptr (d.address (.head u))) :
    ∃ t,Edited cut s t d (unlink m i).ret e := by
  let b := s.put 4 (.ptr (d.address (m.prev (.line i)))) |>.put 5 (.ptr (d.address (m.next (.line i))))
    |>.put 6 (.scalar (m.count u)) |>.put 7 (.scalar 1) |>.put 8 (.scalar (m.count u-1 : ℕ))
  have sub : ((m.count u-1 : ℕ) : ℝ)=(m.count u : ℝ)-1 := by rw [Nat.cast_sub pos,Nat.cast_one]
  have load_ : cutLoad.exec s=some b := by
    simp [cutLoad,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,b,Store.put,atLine,atHead,state _ line,state _ head,values,aux,sub]
  have valid (w) (hw : w∈cutWrites d m u i) : w.ready d b.reg := by
    simp only [cutWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> simp [Patch.ready,b,Store.put,p,n,line,head,atLine,atHead,zero]
  obtain ⟨t,copied,regs,model,frame⟩ := stores_exec (s:=b) _ state valid
  change cutStore.exec b=some t at copied
  rw [cut_values d m u i e owned] at model
  refine ⟨t,⟨?_,model,frame,?_⟩⟩
  · simp [cut,Script.exec,load_,copied]
  · intro j hj
    rw [regs];fin_cases j <;> first | rfl | norm_num at hj

theorem add_exec {s : Mem} {d m e u i} (state : Holds d s.heap (values d m e))
    (line : Ref.line i∈d.live) (head : Ref.head u∈d.live) (next : m.next (.head u)∈d.live)
    (atLine : s.reg 0=.ptr (d.address (.line i))) (atHead : s.reg 1=.ptr (d.address (.head u))) :
    ∃ t,Edited add s t d (prepend m u i).ret e := by
  let b := (((s.put 5 (.ptr (d.address (m.next (.head u))))).put 6 (.scalar (m.count u))).put 7 (.scalar 1)).put 8 (.scalar (m.count u+1 : ℕ))
  have load_ : addLoad.exec s=some b := by
    simp [addLoad,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,b,Store.put,atHead,state _ head,values,aux]
  have valid (w) (hw : w∈addWrites d m u i) : w.ready d b.reg := by
    simp only [addWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Patch.ready,b,Store.put,line,head,next,atLine,atHead]
  obtain ⟨t,copied,regs,model,frame⟩ := stores_exec (s:=b) _ state valid
  change addStore.exec b=some t at copied
  rw [add_values] at model
  refine ⟨t,⟨?_,model,frame,?_⟩⟩
  · simp [add,Script.exec,load_,copied]
  · intro j hj
    rw [regs];fin_cases j <;> first | rfl | norm_num at hj

end DCH.IntervalTree.Incidence.Native
