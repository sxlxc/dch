module

public import DCH.Hull.ChartSlotCompanionStep
import Mathlib.Tactic

/-! Extend the pointer renaming at a fresh allocation, fixing all older addresses. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

open PointerMachine.Protection (data)
open PointerMachine.Reserve (Sealed)
variable {P : Native R} {s u : Machine R} {x : Fin R → Word}
  {a b : P.machine.State} {f : Names}

theorem new_cell (ok : View H x s z xs) {i j : Fin P.labels} {d : Fin R}
    (op : P.code i=.alloc d j) :
    let q := Reserve.high s.heap
    let t := allocated s (port d)
    Path P i j s t ∧ View (H.insert q (fun _ => .nil))
      (Function.update x d (.ptr q)) t z xs ∧ q∉H := by
  let q := Reserve.high s.heap
  have free : q∉s.heap := Reserve.missing le_rfl
  have next := ok.data.new free
  have put := ok.put d (.ptr q)
  have ev : Step P i j s (allocated s (port d)) := by
    simp [Step,entry,Routine.state,Routine.machine,PointerMachine.step,body,dispatch,op,allocated,
      Reserve.high,PointerMachine.State.fresh]
  refine ⟨single ev (alloc_runs _ _).output_size,⟨⟨?_,put.stamp,put.zero⟩,put.ports⟩,
    fun h => free (ok.data.sub h)⟩
  simpa only [allocated,head,Function.update_of_ne (off_port _ _)] using next

structure Sim (P : Native R) (a : P.machine.State) (s : Machine R) (f : Names)
    (H : Rows 11) (z : ℕ) (xs : Links) : Prop where
  closed : Sealed ∅ (data a)
  names : Embeds f ∅ a.heap H
  map : View H (HeapFrame.row f a.reg) s z xs

theorem Sim.safe (ok : Sim P a s f H z xs) (i) (hit : Mentioned a i) : i∈a.heap.keys := by
  cases hit with
  | register j eq => exact (Finset.mem_sdiff.mp (ok.closed.ports j i eq)).1
  | field j r l rd eq => exact (Finset.mem_sdiff.mp (ok.closed.rows (by simp) rd l i eq)).1

theorem simulate (ok : Sim P a s f H z xs)
    (ev : P.machine.step a=some b) (safe : RecordFields.Allowed true (P.code a.pc)) :
    ∃u g K ys,Path P a.pc b.pc s u ∧ Sim P b u g K z ys ∧
      a.heap.keys⊆b.heap.keys ∧ (∀i∈a.heap.keys,g i=f i) ∧ ys.length≤xs.length+1 := by
  have end_ := Reserve.sealed_step ok.closed safe ev
  by_cases allocated : ∃d j,P.code a.pc=.alloc d j
  · obtain ⟨d,j,op⟩ := allocated
    obtain ⟨run,post,fresh⟩ := new_cell ok.map op
    let i := Reserve.high s.heap
    change i∉H at fresh
    let g := HeapFrame.extend f a.fresh i
    have agree (r) (hr : r∈a.heap.keys) : g r=f r :=
      extend_same f (fun eq => fresh_not_mem a (eq ▸ hr))
        (fun eq => fresh (eq ▸ ok.names.member hr))
    have renamed : StateRep f ∅ a (atHeap f a H) := ⟨rfl,rfl,ok.names⟩
    have same := renamed.relabel g agree (fun z mem => agree _ (ok.safe z mem))
    have name : g a.fresh=i := extend_new ..
    simp [PointerMachine.step,Routine.machine,op] at ev
    subst b
    refine ⟨_,g,H.insert i (fun _ => .nil),xs,run,⟨end_,?_,?_⟩,
      fun _ h => Finmap.mem_insert.mpr (.inr h),agree,Nat.le_succ _⟩
    · have added := same.heap.put a.fresh (fun _ => .nil) (by simp)
      rw [name] at added
      exact added
    have held : HeapFrame.row f a.reg=HeapFrame.row g a.reg := same.registers
    change View _ (HeapFrame.row g (Function.update a.reg d (.ptr a.fresh))) _ _ _
    rw [row_update,←held,word,name];exact post
  · have no : ∀r j,P.code a.pc≠.alloc r j := fun r j hit => allocated ⟨r,j,hit⟩
    obtain ⟨K,step,emb⟩ := HeapFrame.one ev ok.names (fun r j hit => (no r j hit).elim)
    obtain ⟨t,ys,run,view,len⟩ := ordinary ok.map step safe no
    refine ⟨t,f,K,ys,run,⟨end_,emb,view⟩,?_,fun _ _ => rfl,len⟩
    have plain : Arena.Plain (P.machine.code a.pc) := by
      change Arena.Plain (P.code a.pc)
      cases op : P.code a.pc <;> first | trivial | exact (no _ _ op).elim | simp [op,RecordFields.Allowed] at safe
    rw [Arena.ordinary_keys ev plain]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
