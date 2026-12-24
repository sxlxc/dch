module

public import DCH.Machine.ArenaRetirement
import Mathlib.Tactic

/-! Bulk reclamation follows the physical next field. Each iteration reads
one row, releases it, and carries the saved next pointer to the loop head. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Arena
open RecordFields HeapFrame FingerTree.Code.Flow
open scoped Classical

def sweepFrom (R F : ℕ) (field : Fin (F+2)) : Routine (R+4) (F+2) :=
  ⟨5,0,![.equal (head R) (null R) 4 1, .read (head R) field (next R) 2,
    .release (head R) 3, .copy (next R) (head R) 0, .halt]⟩

def sweep (R F : ℕ) := sweepFrom R F (after F)

def SpineAt (field : Fin (F+2)) (h : Rows (F+2)) : List ℕ → Prop
  | [] => True
  | a::xs => (∃ row,h.lookup a=some row ∧ row field=front xs .nil) ∧ SpineAt field h xs

abbrev Spine (h : Rows (F+2)) := SpineAt (after F) h

theorem spine_of_thread {h : Rows F} {e : Extra 2} {xs p} (thread : Thread e p xs .nil)
    (live : ∀ a∈xs,a∈h) : Spine (heap e h) xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (live a (.head _))
    exact ⟨⟨extend row (e a),by simp [rd],(last ..).trans thread.2.1⟩,ih thread.2.2 (fun i hi => live i (.tail a hi))⟩

theorem SpineAt.erase {h : Rows (F+2)} {field xs a} (ok : SpineAt field h xs) (miss : a∉xs) : SpineAt field (h.erase a) xs := by
  induction xs with
  | nil => trivial
  | cons b xs ih =>
    obtain ⟨⟨row,rd,tail⟩,rest⟩ := ok
    have ne : b≠a := fun eq => miss (List.mem_cons.mpr (.inl eq.symm))
    have tailMiss : a∉xs := fun hi => miss (.tail _ hi)
    exact ⟨⟨row,(Finmap.lookup_erase_ne ne).trans rd,tail⟩,ih rest tailMiss⟩

def clearedRows (h : Rows F) (xs : List ℕ) := xs.foldl (fun k i => k.erase i) h

theorem clearedRows_keys (h : Rows F) (xs : List ℕ) : (clearedRows h xs).keys=h.keys\xs.toFinset := by
  induction xs generalizing h with
  | nil => simp [clearedRows]
  | cons a xs ih =>
    change (clearedRows (h.erase a) xs).keys=_
    rw [ih,Finmap.keys_erase];ext i;simp;tauto

theorem sweepFrom_runs (field : Fin (F+2)) (s : Mem R F) (xs : List ℕ) (nd : xs.Nodup) (spine : SpineAt field s.heap xs)
    (first : s.reg (head R)=front xs .nil) (zero : s.reg (null R)=.nil) :
    ∃ t,(sweepFrom R F field).Runs s t (4*xs.length+1) s.size ∧ t.heap=clearedRows s.heap xs ∧
      t.reg (head R)=.nil ∧ t.reg (null R)=.nil ∧ ∀ r : Fin R,t.reg (port r)=s.reg (port r) := by
  let P := sweepFrom R F field
  induction xs generalizing s with
  | nil =>
    have stop : P.machine.step (P.state (0 : Fin 5) s)=some (P.state (4 : Fin 5) s) := by
      simp [P,sweepFrom,Routine.machine,Routine.state,PointerMachine.step,first,zero]
    exact ⟨s,⟨(4 : Fin 5),rfl,(Trace.step stop (.refl _)).weaken le_rfl (by simp [Routine.state,Store.size])⟩,
      rfl,first,zero,fun _ => rfl⟩
  | cons a xs ih =>
    obtain ⟨⟨row,rd,link⟩,rest⟩ := spine
    let n := front xs .nil
    let v := Function.update s.reg (next R) n
    let k := s.heap.erase a
    let t : Mem R F := ⟨Function.update v (head R) n,k⟩
    have ptr : s.reg (head R)=.ptr a := first
    have vp : v (head R)=.ptr a := (Function.update_of_ne (extra_ne (by decide : (0 : Fin 4)≠2)) ..).trans ptr
    have vn : v (next R)=n := Function.update_self ..
    have zt : t.reg (null R)=.nil := (Function.update_of_ne (extra_ne (by decide : (3 : Fin 4)≠0)) ..).trans
      ((Function.update_of_ne (extra_ne (by decide : (3 : Fin 4)≠2)) ..).trans zero)
    have cap : t.size≤s.size := by change (s.heap.erase a).keys.card≤_;rw [Finmap.keys_erase];exact Finset.card_erase_le
    obtain ⟨out,⟨j,halt,trail⟩,eq,hd,z,ports⟩ := ih t (List.nodup_cons.mp nd).2
      (rest.erase (List.nodup_cons.mp nd).1) (Function.update_self ..) zt
    have one : P.machine.step (P.state (0 : Fin 5) s)=some (P.state (1 : Fin 5) s) := by
      simp [P,sweepFrom,Routine.machine,Routine.state,PointerMachine.step,ptr,zero]
    have two : P.machine.step (P.state (1 : Fin 5) s)=some (P.state (2 : Fin 5) ⟨v,s.heap⟩) := by
      simp [P,sweepFrom,Routine.machine,Routine.state,PointerMachine.step,ptr,rd,link,v,n]
    have three : P.machine.step (P.state (2 : Fin 5) ⟨v,s.heap⟩)=some (P.state (3 : Fin 5) ⟨v,k⟩) := by
      simp [P,sweepFrom,Routine.machine,Routine.state,PointerMachine.step,vp,Finmap.mem_of_lookup_eq_some rd,k]
    have four : P.machine.step (P.state (3 : Fin 5) ⟨v,k⟩)=some (P.state (0 : Fin 5) t) := by
      simp [P,sweepFrom,Routine.machine,Routine.state,PointerMachine.step,vn,t]
    have run := Trace.step one (Trace.step two (Trace.step three (Trace.step four trail)))
    refine ⟨out,⟨j,halt,run.weaken (by simp;omega) ?_⟩,eq,hd,z,fun r => (ports r).trans ?_⟩
    · change max s.size (max s.size (max s.size (max t.size t.size)))≤s.size;omega
    · exact (Function.update_of_ne (port_ne r 0) ..).trans (Function.update_of_ne (port_ne r 2) ..)

theorem Spine.erase {h : Rows (F+2)} {xs a} (ok : Spine h xs) (miss : a∉xs) : Spine (h.erase a) xs :=
  SpineAt.erase ok miss

theorem sweep_runs (s : Mem R F) (xs : List ℕ) (nd : xs.Nodup) (spine : Spine s.heap xs)
    (first : s.reg (head R)=front xs .nil) (zero : s.reg (null R)=.nil) :
    ∃ t,(sweep R F).Runs s t (4*xs.length+1) s.size ∧ t.heap=clearedRows s.heap xs ∧
      t.reg (head R)=.nil ∧ t.reg (null R)=.nil ∧ ∀ r : Fin R,t.reg (port r)=s.reg (port r) :=
  sweepFrom_runs (after F) s xs nd spine first zero

theorem sweep_owned (regs : Fin (R+4)→Word) (e : Extra 2) (h : Rows F) (xs : List ℕ) (owned : Owned h e xs)
    (first : regs (head R)=front xs .nil) (zero : regs (null R)=.nil) :
    ∃ t,(sweep R F).Runs (wrap regs e h) t (4*h.keys.card+1) h.keys.card ∧ t.heap=∅ ∧
      t.reg (head R)=.nil ∧ t.reg (null R)=.nil ∧ ∀ r : Fin R,t.reg (port r)=regs (port r) := by
  obtain ⟨t,run,out,rest⟩ := sweep_runs (wrap regs e h) xs owned.1 (spine_of_thread owned.2.2 (fun _ => owned.live)) first zero
  have len : xs.length=h.keys.card := by rw [←owned.2.1,List.toFinset_card_of_nodup owned.1]
  refine ⟨t,by simpa only [len,wrap,Store.size,keys] using run,?_,rest⟩
  apply Finmap.ext_lookup
  intro i
  have empty : t.heap.keys=∅ := by rw [out,clearedRows_keys];simp [wrap,owned.2.1]
  have miss : i∉t.heap := by simpa only [←Finmap.mem_keys,empty] using Finset.notMem_empty i
  simp [Finmap.lookup_eq_none.mpr miss]

end DCH.PointerMachine.Arena
