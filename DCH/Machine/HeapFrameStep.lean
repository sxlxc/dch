module

public import DCH.Machine.HeapFrame
import Mathlib.Tactic

/-! Instruction-by-instruction transport, including deallocation. The
freshness equation is used only by an actual allocation instruction. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.HeapFrame
open scoped Classical
variable {M : PointerMachine} {f : Names} {frame : Rows M.fields}

def atHeap (f : Names) (s : M.State) (h : Rows M.fields) : M.State := ⟨s.pc,row f s.reg,h⟩

def Compatible (f : Names) (s t : M.State) :=
  ∀ dst next,M.code s.pc=.alloc dst next → f s.fresh=t.fresh

theorem one {s after : M.State} {h : Rows M.fields}
    (run : M.step s=some after) (heap : Embeds f frame s.heap h) (alloc : Compatible f s (atHeap f s h)) :
    ∃ k,M.step (atHeap f s h)=some (atHeap f after k) ∧ Embeds f frame after.heap k := by
  cases op : M.code s.pc with
  | halt => simp [PointerMachine.step,op] at run
  | clear dst next | constant value dst next | copy src dst next =>
    simp [PointerMachine.step,op] at run;subst after
    exact ⟨h,by simp [PointerMachine.step,atHeap,op,row_update,word],heap⟩
  | arithmetic ar x y dst next | less x y yes no =>
    cases hx : s.reg x <;> cases hy : s.reg y <;> simp [PointerMachine.step,op,hx,hy] at run
    subst after
    exact ⟨h,by simp [PointerMachine.step,atHeap,op,row_update,hx,hy,word],heap⟩
  | equal x y yes no =>
    simp [PointerMachine.step,op] at run;subst after
    refine ⟨h,?_,heap⟩
    simp [PointerMachine.step,atHeap,op,(word_inj f).eq_iff]
  | alloc dst next =>
    have fi := alloc dst next op
    have no : f s.fresh∉frame.keys := fun hit => fresh_not_mem (atHeap f s h) (fi ▸ heap.external hit)
    simp [PointerMachine.step,op] at run;subst after
    refine ⟨_,?_,heap.put s.fresh (fun _ => .nil) no⟩
    change f s.fresh=({ pc:=s.pc,reg:=row f s.reg,heap:=h } : M.State).fresh at fi
    simp [PointerMachine.step,atHeap,op,row_update,word,←fi]
    rfl
  | release ptr next =>
    cases hp : s.reg ptr with
    | nil => simp [PointerMachine.step,op,hp] at run
    | scalar v => simp [PointerMachine.step,op,hp] at run
    | ptr a =>
      by_cases live : a∈s.heap
      · simp [PointerMachine.step,op,hp,live] at run;subst after
        have isLive : f a∈h := heap.member live
        exact ⟨_,by simp [PointerMachine.step,atHeap,op,hp,word,isLive],heap.erase a (heap.separate _ live)⟩
      · simp [PointerMachine.step,op,hp,live] at run
  | read ptr field dst next | write ptr field src next =>
    cases hp : s.reg ptr with
    | nil => simp [PointerMachine.step,op,hp] at run
    | scalar v => simp [PointerMachine.step,op,hp] at run
    | ptr a =>
      cases lookup : s.heap.lookup a with
      | none => simp [PointerMachine.step,op,hp,lookup] at run
      | some r =>
        have translated := heap.localRow _ _ lookup
        simp [PointerMachine.step,op,hp,lookup] at run;subst after
        first
        | exact ⟨h,by simp [PointerMachine.step,atHeap,op,hp,word,translated,row_update],heap⟩
        | refine ⟨_,?_,heap.put a (Function.update r field (s.reg src)) (heap.separate _ (Finmap.mem_of_lookup_eq_some lookup))⟩
          simp [PointerMachine.step,atHeap,op,hp,word,translated,row_update]

end DCH.PointerMachine.HeapFrame
