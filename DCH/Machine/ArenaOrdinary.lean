module

public import DCH.Machine.ArenaRegion
public import DCH.Machine.RoutineStep
import Mathlib.Tactic

/-! Ordinary instructions in a region retain their original operands,
execution time, ownership links, and set of allocated addresses. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Arena
open HeapFrame RecordFields Protection FingerTree.Code.Flow
open scoped Classical

def Plain : Instruction R F L→Prop
  | .alloc .. | .release .. => False
  | _ => True

theorem ordinary_keys {M : PointerMachine} {s t : M.State} (run : M.step s=some t) (plain : Plain (M.code s.pc)) :
    t.heap.keys=s.heap.keys := by
  cases op : M.code s.pc with
  | alloc _ _ | release _ _ => simp [op,Plain] at plain
  | halt => simp [PointerMachine.step,op] at run
  | clear _ _ | constant _ _ _ | copy _ _ _ | equal _ _ _ _ => simp [PointerMachine.step,op] at run;subst t;rfl
  | arithmetic _ x y _ _ | less x y _ _ =>
    cases hx : s.reg x <;> cases hy : s.reg y <;> simp [PointerMachine.step,op,hx,hy] at run
    subst t;rfl
  | read p _ _ _ | write p _ _ _ =>
    cases hp : s.reg p <;> simp [PointerMachine.step,op,hp] at run
    rename_i a
    cases rd : s.heap.lookup a <;> simp [rd] at run
    subst t
    first | rfl | ext j;simp [Finmap.mem_keys];exact fun eq => eq ▸ Finmap.mem_of_lookup_eq_some rd

structure View (D : Finset ℕ) (s : Store R F) (t : Mem R F) (e : Extra 2) (xs : List ℕ) : Prop where
  region : Region D s.heap e xs
  heap : t.heap=RecordFields.heap e s.heap
  ports : ∀ r,t.reg (port r)=s.reg r
  first : t.reg (head R)=front xs .nil
  zero : t.reg (null R)=.nil

theorem View.bank {D s t e xs} (v : View (R:=R) (F:=F) D s t e xs) :
    (store e s).extend t.extra = t := by
  cases t with
  | mk regs h =>
    obtain ⟨_,rfl,ports,_,_⟩ := v
    simp only [store,Store.extend,Store.mk.injEq,and_true]
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [Fin.addCases_left,port] using (ports i).symm
    · simp [Store.extra]

theorem ordinary_run (P : Routine R F) {a b : P.machine.State} {D s e xs}
    (old : View D (data a) s e xs) (plain : Plain (P.code a.pc)) (run : P.machine.step a=some b) :
    ∃ t,View D (data b) t e xs ∧ Trace (program P).machine ((program P).state (entry P a.pc) s)
      ((program P).state (entry P b.pc) t) 1 (max a.heap.keys.card b.heap.keys.card) := by
  let extra := s.extra
  let t := (store e (data b)).extend extra
  have more := RecordFields.step e run
  have intact : stepExtra a e=e := by cases op : P.code a.pc <;> simp_all [stepExtra,Plain,Routine.machine]
  rw [intact] at more
  have base := (RecordFields.routine P 2).bank_step extra more
  have inst : (program P).code (entry P a.pc)=FingerTree.Code.Link.rename (entry P) ((ordinary P).code a.pc) := by
    change (program P).code (label P a.pc _)=_
    rw [at_label]
    cases op : P.code a.pc <;> simp_all [body,dispatch,Plain] <;> rfl
  have ev := Routine.lift_step_at (ordinary P) (program P) (entry P) base inst
  change (program P).machine.step ((program P).state (entry P a.pc) ((store e (data a)).extend s.extra))=
    some ((program P).state (entry P b.pc) t) at ev
  rw [old.bank] at ev
  have keys := ordinary_keys run plain
  have start : s.size=a.heap.keys.card := by simp [Store.size,old.heap,data]
  refine ⟨t,⟨⟨old.region.nodup,by simpa only [data,keys] using old.region.keys,old.region.thread⟩,rfl,
    by simp [t,Store.extend,store,port],by simpa only [t,Store.extend,head,Fin.addCases_right,extra,Store.extra] using old.first,
    by simpa only [t,Store.extend,null,Fin.addCases_right,extra,Store.extra] using old.zero⟩,?_⟩
  have walked := Trace.step ev (Trace.refl _)
  exact walked.weaken le_rfl (by change max s.size (heap e b.heap).keys.card≤_;rw [start,RecordFields.keys])

end DCH.PointerMachine.Arena
