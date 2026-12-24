module

public import DCH.Hull.ChartSlotAlloc
import Mathlib.Tactic

/-! A growing program can never observe a recycled address. Initially
closed heaps and registers remain closed throughout such a run. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame FingerTree.Code.Flow
open scoped Classical

variable {R : ℕ}

variable {P : Code R} {H K : Rows 9} {s t : P.machine.State}
  {x : Fin R → Word} {v : Primary.Record} {f : Names}

def Live (H : Rows 9) (w : Word) := ∀a,w=.ptr a → a∈H
def Closed (H : Rows 9) := ∀i row,H.lookup i=some row → ∀j,Live H (row j)
def Opened (H : Rows 9) (x : Fin R → Word) := Closed H ∧ ∀i,Live H (x i)

theorem Live.grow {w} (ok : Live H w) (sub : H.keys ⊆ K.keys) : Live K w :=
  fun a hit => sub (ok a hit)

theorem Closed.put (ok : Closed H) (a : ℕ) (val : ∀j,Live H (v j)) :
    Closed (H.insert a v) := by
  have sub : H.keys ⊆ (H.insert a v).keys := by rw [keys_insert];exact Finset.subset_insert ..
  intro i row rd j
  by_cases eq : i=a
  · subst i;rw [Finmap.lookup_insert] at rd;cases Option.some.inj rd
    exact (val _).grow sub
  rw [Finmap.lookup_insert_of_ne _ eq] at rd
  exact (ok _ _ rd _).grow sub

theorem Opened.set (ok : Opened H x) (r : Fin R) {w : Word} (hw : Live H w) :
    Opened H (Function.update x r w) := by
  refine ⟨ok.1,fun i => ?_⟩
  by_cases eq : i=r
  · subst i;rw [Function.update_self];exact hw
  rw [Function.update_of_ne eq];exact ok.2 _

theorem Opened.safe (ok : Opened s.heap s.reg) (a : ℕ) (member : Mentioned s a) :
    a∈s.heap.keys := by
  cases member with
  | register i eq => exact ok.2 i a eq
  | field i row j hit eq => exact ok.1 i row hit j a eq

theorem Opened.advance (ok : Opened s.heap s.reg) (ev : P.machine.step s=some t)
    (grow : RecordFields.Allowed true (P.code s.pc)) :
    Opened t.heap t.reg ∧ s.heap.keys ⊆ t.heap.keys := by
  cases op : P.code s.pc with
  | halt => simp [PointerMachine.step,Routine.machine,op] at ev
  | release _ _ => simp [RecordFields.Allowed,op] at grow
  | clear r j | constant _ r j | copy _ r j | equal _ _ _ _ =>
    simp [PointerMachine.step,Routine.machine,op] at ev
    subst t;refine ⟨?_,Finset.Subset.refl _⟩
    first | exact ok | exact ok.set _ (ok.2 _) | apply ok.set; simp [Live]
  | arithmetic _ a b r j | less a b _ _ =>
    cases ha : s.reg a <;> cases hb : s.reg b <;>
      simp [PointerMachine.step,Routine.machine,op,ha,hb] at ev
    subst t;refine ⟨?_,Finset.Subset.refl _⟩
    first | exact ok | apply ok.set; simp [Live]
  | read p f r j =>
    cases hp : s.reg p <;> simp [PointerMachine.step,Routine.machine,op,hp] at ev
    rename_i a
    cases rd : s.heap.lookup a <;> simp [rd] at ev
    subst t
    exact ⟨ok.set _ (ok.1 _ _ rd _),Finset.Subset.refl _⟩
  | write p f r j =>
    cases hp : s.reg p <;> simp [PointerMachine.step,Routine.machine,op,hp] at ev
    rename_i a
    cases rd : s.heap.lookup a <;> simp [rd] at ev
    rename_i v
    subst t
    have sub : s.heap.keys ⊆ (s.heap.insert a (Function.update v f (s.reg r))).keys := by
      rw [keys_insert];exact Finset.subset_insert ..
    refine ⟨⟨ok.1.put _ ?_,fun i => (ok.2 i).grow sub⟩,sub⟩
    intro z
    by_cases eq : z=f
    · subst z;rw [Function.update_self];exact ok.2 _
    rw [Function.update_of_ne eq];exact ok.1 _ _ rd _
  | alloc r j =>
    simp [PointerMachine.step,Routine.machine,op] at ev;subst t
    let K : Rows 9 := s.heap.insert s.fresh (fun _ => .nil)
    have sub : s.heap.keys ⊆ K.keys := by rw [show K=_ from rfl,keys_insert];exact Finset.subset_insert ..
    have empty_ : Closed K := ok.1.put _ (by simp [Live])
    exact ⟨Opened.set ⟨empty_,fun z => (ok.2 z).grow sub⟩ _ (by simp [Live,K]),sub⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
