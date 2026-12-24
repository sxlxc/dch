module

public import DCH.Hull.ChartSlotWireHeaderProgram
import Mathlib.Tactic

/-! Fresh rows in the source-header routine are allocated with field zero empty and keep that value until return. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation.Reset
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Alignment
open scoped Classical

variable {n i time peak : ℕ} {R : Link.Bytecode n} {before after_ : (withCode R).State}

def Blank (h : Storage) (i : ℕ) := ∀row,h.lookup i=some row → row 0=.nil

theorem blank_step (safe : Checked R) (one : (withCode R).step before=some after_)
    (hp : Blank before.heap i) : Blank after_.heap i := by
  have checked := safe before.pc
  cases op : R before.pc with
  | halt => simp [PointerMachine.step,withCode,op] at one
  | clear | constant | copy | equal =>
    simp [PointerMachine.step,withCode,op] at one
    subst after_;exact hp
  | less x y _ _ | arithmetic _ x y _ _ =>
    cases hx : before.reg x <;> cases hy : before.reg y <;>
      simp [PointerMachine.step,withCode,op,hx,hy] at one
    subst after_;exact hp
  | read src f dst k =>
    cases hs : before.reg src with
    | nil | scalar => simp [PointerMachine.step,withCode,op,hs] at one
    | ptr j =>
      cases lk : before.heap.lookup j <;> simp [PointerMachine.step,withCode,op,hs,lk] at one
      subst after_;exact hp
  | release => simp [op,Stable] at checked
  | alloc dst k =>
    simp [PointerMachine.step,withCode,op] at one
    subst after_
    intro row rd
    by_cases h : i=before.fresh
    · subst i
      cases Option.some.inj ((Finmap.lookup_insert ..).symm.trans rd)
      rfl
    exact hp row ((Finmap.lookup_insert_of_ne _ h).symm.trans rd)
  | write src f v k =>
    have off : f≠0 := by simpa [op,Stable] using checked
    cases hs : before.reg src with
    | nil | scalar => simp [PointerMachine.step,withCode,op,hs] at one
    | ptr j =>
      cases lk : before.heap.lookup j with
      | none => simp [PointerMachine.step,withCode,op,hs,lk] at one
      | some old =>
        simp [PointerMachine.step,withCode,op,hs,lk] at one
        subst after_
        intro row rd
        by_cases h : i=j
        · subst i
          cases Option.some.inj ((Finmap.lookup_insert ..).symm.trans rd)
          rw [Function.update_of_ne (Ne.symm off)]
          exact hp old lk
        exact hp row ((Finmap.lookup_insert_of_ne _ h).symm.trans rd)

theorem blank_trace (safe : Checked R) (path : Trace (withCode R) before after_ time peak)
    (hp : Blank before.heap i) : Blank after_.heap i := by
  induction path with
  | refl => exact hp
  | step one _ ih => exact ih (blank_step safe one hp)
  | weaken _ _ _ ih => exact ih hp

theorem setup_blank {m n : Memory} (run : setup.Runs m n time peak)
    (new_ : i∉m.heap.keys) (live : i∈n.heap.keys) :
    FingerTree.Code.read n.heap i 0=some .nil := by
  have hp : Blank m.heap i := fun _ h => False.elim (new_ (Finmap.mem_of_lookup_eq_some h))
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp live
  exact Option.map_eq_some_iff.mpr ⟨_,rd,blank_trace setup_checked run hp row rd⟩

end DCH.Merger.Physical.SharedHandle.Creation.Reset
