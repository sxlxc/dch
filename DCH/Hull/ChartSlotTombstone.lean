module

public import DCH.Hull.ChartSlotDefer
import Mathlib.Tactic

/-! The queue sweep follows exactly the recorded list. Each old queue
row is marked by replacing field zero with a self-link, while all
rows of the native post-cleanup heap remain present unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame FingerTree.Code.Flow Merger.Physical
open Group.Native
open Arena (front clearedRows)
open scoped Classical

variable {H K J : Rows 9} {ids : List ℕ} {a : ℕ} {row : Fin 9 → Word}

structure Tombstones (H K : Rows 9) (ids : List ℕ) : Prop where
  same : K.keys=H.keys
  keep : ∀i,i∉ids → K.lookup i=H.lookup i
  marked : ∀i∈ids,FingerTree.Code.read K i 0=some (.ptr i)

theorem Tombstones.extends_ (q : Tombstones H K ids) : Extends (clearedRows H ids) K := by
  intro i v rd
  rw [Arena.clearedRows_lookup] at rd
  split at rd
  · contradiction
  · rename_i miss;exact (q.keep _ miss).trans rd

def mark (H : Rows 9) (a : ℕ) (v : Fin 9 → Word) := H.insert a (Function.update v 0 (.ptr a))

theorem Tombstones.cons (q : Tombstones (mark H a row) K ids) (hit : H.lookup a=some row)
    (no : a∉ids) : Tombstones H K (a::ids) := by
  refine ⟨q.same.trans ((keys_insert ..).trans
    (Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some hit))),?_,?_⟩
  · intro i hi
    simp only [List.mem_cons,not_or] at hi
    rw [q.keep _ hi.2,mark,Finmap.lookup_insert_of_ne _ hi.1]
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|mem
    · simp [FingerTree.Code.read,q.keep _ no,mark]
    · exact q.marked _ mem

theorem spine_mark (ok : Arena.SpineAt (F:=7) 0 H ids) (no : a∉ids) :
    Arena.SpineAt (F:=7) 0 (mark H a row) ids := by
  induction ids with
  | nil => trivial
  | cons i ids ih =>
    obtain ⟨⟨_,rd,next⟩,rest⟩ := ok
    have ne : i≠a := fun eq => no (eq ▸ List.mem_cons_self)
    exact ⟨⟨_,(Finmap.lookup_insert_of_ne _ ne).trans rd,next⟩,ih rest (fun h => no (.tail _ h))⟩

def sweep : Code 20 := defer (Arena.sweepFrom 16 7 0)

theorem sweep_runs (s : Group.Native.Work) (unique : ids.Nodup)
    (chain : Arena.SpineAt (F:=7) 0 s.heap ids)
    (ptr : s.reg 16=front ids .nil) (zero : s.reg 19=.nil) :
    ∃t,sweep.Runs s t (4*ids.length+1) s.size ∧ Tombstones s.heap t.heap ids ∧
      t.reg 13=s.reg 13 := by
  induction ids generalizing s with
  | nil =>
    have stop : sweep.machine.step (sweep.state (0 : Fin 5) s)=some (sweep.state (4 : Fin 5) s) := by
      have eq : s.reg (Arena.head 16)=.nil := ptr
      have z : s.reg (Arena.null 16)=.nil := zero
      simp [sweep,defer,markOp,Arena.sweepFrom,Routine.machine,Routine.state,PointerMachine.step,eq,z]
    exact ⟨s,⟨(4 : Fin 5),rfl,(Trace.step stop (.refl _)).weaken le_rfl
      (max_le le_rfl le_rfl)⟩,⟨rfl,fun _ _ => rfl,by simp⟩,rfl⟩
  | cons a ids ih =>
    obtain ⟨⟨v,rd,link⟩,rest⟩ := chain
    obtain ⟨no,nd⟩ := List.nodup_cons.mp unique
    let n := front ids .nil
    let k := mark s.heap a v
    let u := s.put (Arena.next 16) n
    let w : Group.Native.Work := ⟨u.reg,k⟩
    let y := w.put (Arena.head 16) n
    have z : s.reg (Arena.null 16)=.nil := zero
    have cur : s.reg (Arena.head 16)=.ptr a := ptr
    have e1 : sweep.machine.step (sweep.state (0 : Fin 5) s)=some (sweep.state (1 : Fin 5) s) := by
      simp [sweep,defer,markOp,Arena.sweepFrom,Routine.machine,Routine.state,PointerMachine.step,cur,z]
    have e2 : sweep.machine.step (sweep.state (1 : Fin 5) s)=some (sweep.state (2 : Fin 5) u) := by
      simp [sweep,defer,markOp,Arena.sweepFrom,Routine.machine,Routine.state,PointerMachine.step,cur,rd,link,u,n,Store.put]
    have e3 : sweep.machine.step (sweep.state (2 : Fin 5) u)=some (sweep.state (3 : Fin 5) w) := by
      have cursor : u.reg (Arena.head 16)=.ptr a := ptr
      have read_ : u.heap.lookup a=some v := rd
      simp [sweep,defer,markOp,Arena.sweepFrom,Routine.machine,Routine.state,PointerMachine.step,cursor,read_,w,k,mark];rfl
    have e4 : sweep.machine.step (sweep.state (3 : Fin 5) w)=some (sweep.state (0 : Fin 5) y) := by
      have saved : w.reg (Arena.next 16)=n := rfl
      simp [sweep,defer,markOp,Arena.sweepFrom,Routine.machine,Routine.state,PointerMachine.step,saved,y,Store.put]
    obtain ⟨t,⟨j,halt,tail⟩,effect,kept⟩ := ih y nd (spine_mark rest no) rfl zero
    have sz : y.size=s.size := congrArg Finset.card ((keys_insert ..).trans
      (Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some rd)))
    have run := Trace.step e1 (Trace.step e2 (Trace.step e3 (Trace.step e4 tail)))
    refine ⟨t,⟨j,halt,run.weaken (by rw [List.length_cons];omega) ?_⟩,
      Tombstones.cons effect rd no,kept⟩
    change max s.size (max s.size (max s.size (max y.size y.size)))≤s.size;omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
