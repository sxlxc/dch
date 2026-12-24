module

public import DCH.Merger.Machine.BridgeScript
import Mathlib.Tactic

/-! Allocate one four-field record and initialize every field from a
specified register. The destination register receives the fresh pointer. -/

@[expose] public section
noncomputable section
namespace DCH.PointerMachine.MakeRecord
open Merger.Physical.BridgeCode FingerTree.Code.Flow
open scoped Classical

abbrev Mem := PointerMachine.Store 16 4
abbrev Code := Script 16 4
abbrev Words := Fin 4 → Word

def fresh (h : Finmap (fun _ : ℕ => Words)) := h.keys.sup Nat.succ

private theorem inserted_size (h : Finmap (fun _ : ℕ => Words)) (r : Words) :
    (h.insert (fresh h) r).keys.card=h.keys.card+1 := by
  have keys : (h.insert (fresh h) r).keys=insert (fresh h) h.keys := by ext i;simp [Finmap.mem_keys]
  have free : fresh h ∉ h.keys := fun a => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) a)
  rw [keys,Finset.card_insert_of_notMem free]

def alloc (d : Fin 16) : Routine 16 4 := ⟨2,0,fun i => if i=0 then .alloc d 1 else .halt⟩
def allocated (s : Mem) (d : Fin 16) : Mem :=
  ⟨Function.update s.reg d (.ptr (fresh s.heap)), s.heap.insert (fresh s.heap) (fun _ => .nil)⟩

private theorem alloc_runs (s : Mem) (d : Fin 16) :
    (alloc d).Runs s (allocated s d) 1 (s.size+1) := by
  have st : (alloc d).machine.step ((alloc d).state (alloc d).first s)=
      some ((alloc d).state (1 : Fin 2) (allocated s d)) := rfl
  have size := inserted_size s.heap (fun _ => .nil)
  exact ⟨(1 : Fin 2),rfl,(Trace.step st (Trace.refl _)).weaken le_rfl
    (by simp [Routine.state,allocated,Store.size,size])⟩

def fields (d : Fin 16) (src : Fin 4 → Fin 16) : Code := ops [
  .write d 0 (src 0),.write d 1 (src 1),.write d 2 (src 2),.write d 3 (src 3)]
def make (d : Fin 16) (src : Fin 4 → Fin 16) : Routine 16 4 :=
  .seq 0 (alloc d) ((fields d src).code 0)
def made (s : Mem) (d : Fin 16) (src : Fin 4 → Fin 16) : Mem :=
  ⟨Function.update s.reg d (.ptr (fresh s.heap)),s.heap.insert (fresh s.heap) (s.reg ∘ src)⟩

theorem make_runs (s : Mem) (d : Fin 16) (src : Fin 4 → Fin 16) (apart : ∀ j,src j ≠ d) :
    (make d src).Runs s (made s d src) 10 (s.size+1) := by
  let blank : Words := fun _ => .nil
  have eq : Function.update (Function.update (Function.update (Function.update blank
        0 (s.reg (src 0))) 1 (s.reg (src 1))) 2 (s.reg (src 2))) 3 (s.reg (src 3))=s.reg ∘ src := by
    funext j;fin_cases j <;> rfl
  have ev : (fields d src).exec (allocated s d)=some (made s d src) := by
    simp [fields,ops,Script.exec,Atom.exec,allocated,made,Function.update_of_ne,apart,←eq,blank]
  have n : (allocated s d).size=s.size+1 := inserted_size ..
  exact (Routine.seq_runs 0 (alloc_runs s d) ((fields d src).sound 0 ev).1).mono (by rfl) (by simp [n])

end DCH.PointerMachine.MakeRecord
