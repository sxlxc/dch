module

public import DCH.Hull.ChartSlotKept
import Mathlib.Tactic

/-! The field write changes neither the current heap size nor the
caller frame. The release link of each row is preserved. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame FingerTree.Code.Flow
open scoped Classical

variable {R : ℕ}

variable {P : Code R} {i j : Fin P.labels} {m frame : Rows 6} {H : Rows 9} {mate : ℕ → ℕ}
  {a : ℕ} {v : Primary.Record} {p r : Fin R} {s : Host R} {x : Fin R → Word} {f : Field}

theorem write_runs (ok : View H x s m frame mate) (op : P.code i=.write p f r j)
    (ptr : x p=.ptr a) (rd : H.lookup a=some v) :
    ∃t k,Action P i j s t ∧ View (H.insert a (Function.update v f (x r))) x t k frame mate ∧
      k.keys=m.keys ∧ Kept H m mate (H.insert a (Function.update v f (x r))) k mate := by
  obtain ⟨row,hit,value,put⟩ := logical ok.heap rd f
  obtain ⟨edit,done_⟩ := put (x r)
  let id_ := target a (mate a) f
  let k := m.insert id_ (Function.update row (field f) (x r))
  have data_ : s.heap.lookup id_=some row := by
    rw [ok.union,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hit),hit]
  have here : k ∪ frame=s.heap.insert id_ (Function.update row (field f) (x r)) := by
    rw [ok.union,Finmap.insert_union]
  have keys : (k ∪ frame).keys=s.heap.keys := by
    rw [ok.union];ext i; simp [Finmap.mem_keys]; exact or_congr (show i∈k ↔ i∈m from by change i∈k.keys ↔ i∈m.keys;rw [edit.keys]) Iff.rfl
  have src := (ok.ports p).trans ptr
  by_cases lo : f.val<4
  · have loc : id_=a := ite_eq_left lo
    rw [loc] at data_ here
    let t : Host R := ⟨s.reg,k ∪ frame⟩
    have ev : Step P (entry P i) (entry P j) s t := by
      simp [Step,entry,Routine.state,Routine.machine,PointerMachine.step,instr,op,lo,src,data_,ok.ports r,t,here]
    refine ⟨t,k,(Trace.step ev (.refl _)).weaken (by decide) ?_,⟨rfl,edit.away ok.disjoint,
      edit.keep ok.release,done_,ok.ports⟩,edit.keys,Kept.write (Finmap.mem_of_lookup_eq_some rd) edit⟩
    change max s.size (k ∪ frame).keys.card≤_;rw [keys];exact max_le le_rfl le_rfl
  · have loc : id_=mate a := ite_eq_right lo
    rw [loc] at data_ here
    obtain ⟨u,go,pos,held,top,heap⟩ := seek (Or.inr op) lo src (ok.fetch rd)
    let t : Host R := ⟨u.reg,k ∪ frame⟩
    have ports : Ports x t := fun i => (held i).trans (ok.ports i)
    have src_ : u.reg (reg r)=x r := ports r
    have ev : Step P (pc P i 1) (entry P j) u t := by
      simp [Step,entry,Routine.state,Routine.machine,PointerMachine.step,instr,op,lo,pos,heap,data_,src_,t,here]
    refine ⟨t,k,(go.then_ (Trace.step ev (.refl _))).weaken (by decide) ?_,⟨rfl,edit.away ok.disjoint,
      ?_,done_,ports⟩,edit.keys,Kept.write (Finmap.mem_of_lookup_eq_some rd) edit⟩
    · change max s.size (max u.heap.keys.card (k ∪ frame).keys.card)≤_
      rw [heap,keys];exact max_le le_rfl (max_le le_rfl le_rfl)
    · change Release k (u.reg head)
      rw [top];exact edit.keep ok.release

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
