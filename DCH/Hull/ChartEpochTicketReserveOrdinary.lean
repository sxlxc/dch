module

public import DCH.Hull.ChartEpochTicketReserveWrite
import Mathlib.Tactic

/-! Actions on the high end of a reserved address interval. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Reserve
open HeapFrame Protection FingerTree.Code.Flow
open Arena (port Plain dataFields)
open scoped Classical

variable {R : ℕ} {h : Rows 6} {k : Rows 8} {z a b i : ℕ}


variable {s : State R} {t : Host R} {v : Row} {r : Data}

theorem ordinary_step (P : Routine R 6) {x y : P.machine.State}
    (old : View z a b (data x) t) (plain : Plain (P.code x.pc)) (run : P.machine.step x=some y) :
    ∃u,View z a b (data y) u ∧ (program P).machine.step
      ((program P).state (entry P x.pc) t)=some ((program P).state (entry P y.pc) u) := by
  obtain ⟨i,g,h⟩ := x
  change View z a b ⟨g,h⟩ t at old
  have port_ (j) : t.reg (Fin.castAdd 4 j)=g j := old.ports j
  change Plain (P.code i) at plain
  cases op : P.code i with
  | alloc _ _ | release _ _ => simp [op,Plain] at plain
  | halt => simp [PointerMachine.step,Routine.machine,op] at run
  | clear d j | constant _ d j | copy _ d j =>
    simp [PointerMachine.step,Routine.machine,op] at run
    subst y
    refine ⟨_,old.put d _,?_⟩
    simp [PointerMachine.step,Routine.machine,Routine.state,entry,body,dispatch,op,ordinary,
      RecordFields.routine,Routine.bank,Instruction.registers,FingerTree.Code.Link.rename,
      RecordFields.fields,Store.put,port_,port]
  | equal u v j k =>
    simp [PointerMachine.step,Routine.machine,op] at run
    subst y
    refine ⟨t,old,?_⟩
    simp [PointerMachine.step,Routine.machine,Routine.state,entry,body,dispatch,op,ordinary,
      RecordFields.routine,Routine.bank,Instruction.registers,FingerTree.Code.Link.rename,
      RecordFields.fields,port_]
    congr 1
    exact (apply_ite (fun x => label P x (.inl ())) ..).symm
  | arithmetic _ u v d j =>
    cases x₀ : g u <;> cases y₀ : g v <;> simp [PointerMachine.step,Routine.machine,op,x₀,y₀] at run
    subst y
    refine ⟨_,old.put d _,?_⟩
    simp [PointerMachine.step,Routine.machine,Routine.state,entry,body,dispatch,op,ordinary,
      RecordFields.routine,Routine.bank,Instruction.registers,FingerTree.Code.Link.rename,
      RecordFields.fields,port_,x₀,y₀,Store.put,port]
  | less u v j k =>
    cases x₀ : g u <;> cases y₀ : g v <;> simp [PointerMachine.step,Routine.machine,op,x₀,y₀] at run
    subst y
    refine ⟨t,old,?_⟩
    simp [PointerMachine.step,Routine.machine,Routine.state,entry,body,dispatch,op,ordinary,
      RecordFields.routine,Routine.bank,Instruction.registers,FingerTree.Code.Link.rename,
      RecordFields.fields,port_,x₀,y₀]
    congr 1
    exact (apply_ite (fun x => label P x (.inl ())) ..).symm
  | read u f d j =>
    cases x₀ : g u <;> simp [PointerMachine.step,Routine.machine,op,x₀] at run
    rename_i addr
    cases rd : h.lookup addr <;> simp [rd] at run
    rename_i r
    subst y
    obtain ⟨v,hit,same⟩ := old.shape.data _ _ rd
    have eq : v (Fin.castAdd 2 f)=r f := congrFun same f
    refine ⟨_,old.put d _,?_⟩
    simp [PointerMachine.step,Routine.machine,Routine.state,entry,body,dispatch,op,ordinary,
      RecordFields.routine,Routine.bank,Instruction.registers,FingerTree.Code.Link.rename,
      RecordFields.fields,port_,x₀,hit,eq,Store.put,port]
  | write u f d j =>
    cases x₀ : g u <;> simp [PointerMachine.step,Routine.machine,op,x₀] at run
    rename_i addr
    cases rd : h.lookup addr <;> simp [rd] at run
    rename_i r
    subst y
    obtain ⟨v,hit,same⟩ := old.shape.data _ _ rd
    refine ⟨_,old.write f (g d) rd hit same,?_⟩
    simp [PointerMachine.step,Routine.machine,Routine.state,entry,body,dispatch,op,ordinary,
      RecordFields.routine,Routine.bank,Instruction.registers,FingerTree.Code.Link.rename,
      RecordFields.fields,port_,x₀,hit]

end DCH.PointerMachine.Reserve
