module

public import DCH.Hull.ChartSlotField
import Mathlib.Tactic

/-! The upper five logical fields require an extra pointer read.
Both read and write use the same address selection code. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame FingerTree.Code.Flow
open scoped Classical

variable {R : ℕ}

variable {P : Code R} {i j : Fin P.labels} {m k frame : Rows 6} {H : Rows 9} {mate : ℕ → ℕ}
  {a b : ℕ} {v : Primary.Record} {p r : Fin R} {s t : Host R} {x : Fin R → Word} {f : Field}
@[simp] theorem head_ne_tmp : (head : Index R) ≠ tmp := by
  intro eq;have h := congrArg Fin.val eq;change R+1=R at h;omega


theorem seek (op : P.code i=.read p f r j ∨ P.code i=.write p f r j)
    (hi : ¬ f.val<4) (ptr : s.reg (reg p)=.ptr a) (pair : Pair s.heap a b v) :
    ∃t,Trace (program P).machine ((program P).state (entry P i) s)
      ((program P).state (pc P i 1) t) 1 s.size ∧
      t.reg tmp=.ptr b ∧ Ports (s.reg ∘ reg) t ∧ t.reg head=s.reg head ∧ t.heap=s.heap := by
  obtain ⟨row,rd,lo⟩ := pair.low
  have link : row 4=.ptr b := lo 4
  let t := s.put tmp (.ptr b)
  have ev : Step P (entry P i) (pc P i 1) s t := by
    rcases op with op|op <;>
      simp [Step,entry,Routine.state,Routine.machine,PointerMachine.step,instr,op,hi,ptr,rd,link,t,Store.put]
  exact ⟨t,(Trace.step ev (.refl _)).weaken le_rfl (max_le le_rfl le_rfl),by simp [t,Store.put],
    fun z => by simp [t,Store.put],by simp [t,Store.put],rfl⟩

structure View (H : Rows 9) (x : Fin R → Word) (s : Host R) (m frame : Rows 6) (mate : ℕ → ℕ) : Prop where
  union : s.heap=m ∪ frame
  disjoint : m.Disjoint frame
  release : Release m (s.reg head)
  heap : Packed H m mate
  ports : Ports x s

theorem View.fetch (ok : View H x s m frame mate) (rd : H.lookup a=some v) :
    Pair s.heap a (mate a) v := by
  have pair := ok.heap.at_ _ _ rd
  rw [ok.union]
  exact pair.move (Finmap.lookup_union_left pair.low.live) (Finmap.lookup_union_left pair.high.live)

abbrev Action (P : Code R) (i j : Fin P.labels) (s t : Host R) :=
  Run P i j s t 7 s.size

theorem read_runs (ok : View H x s m frame mate) (op : P.code i=.read p f r j)
    (ptr : x p=.ptr a) (rd : H.lookup a=some v) :
    ∃t,Action P i j s t ∧ View H (Function.update x r (v f)) t m frame mate := by
  obtain ⟨row,hit,value,_⟩ := logical ok.heap rd f
  have data_ : s.heap.lookup (target a (mate a) f)=some row := by
    rw [ok.union,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hit),hit]
  have src := (ok.ports p).trans ptr
  by_cases lo : f.val<4
  · rw [target,ite_eq_left lo] at data_
    let t := s.put (reg r) (v f)
    have ev : Step P (entry P i) (entry P j) s t := by
      simp [Step,entry,Routine.state,Routine.machine,PointerMachine.step,instr,op,lo,src,data_,value,t,Store.put]
    refine ⟨t,(Trace.step ev (.refl _)).weaken (by decide) (max_le le_rfl le_rfl),
      ok.union,ok.disjoint,?_,ok.heap,ports_put ok.ports _ _⟩
    simpa [t,Store.put,Function.update_of_ne (head_ne r).symm] using ok.release
  · rw [target,ite_eq_right lo] at data_
    obtain ⟨u,go,pos,held,top,heap⟩ := seek (Or.inl op) lo src (ok.fetch rd)
    let t := u.put (reg r) (v f)
    have ev : Step P (pc P i 1) (entry P j) u t := by
      simp [Step,entry,Routine.state,Routine.machine,PointerMachine.step,instr,op,lo,pos,heap,data_,value,t,Store.put]
    have cap : u.size=s.size := by simp [Store.size,heap]
    refine ⟨t,(go.then_ (Trace.step ev (.refl _))).weaken (by decide) ?_,
      heap.trans ok.union,ok.disjoint,?_,ok.heap,ports_put (fun i => (held i).trans (ok.ports i)) _ _⟩
    · change max s.size (max u.size u.size)≤_;rw [cap,max_self,max_self]
    · simpa [t,Store.put,Function.update_of_ne (head_ne r).symm,top] using ok.release

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
