module

public import DCH.Unified.Merger.DirectLinks.Matches
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Neighbor
open Repair Splice

def setup (side : Bool) : Step regs 10 :=
  .seq (.ifEq 21 8 (.read 18 (Seed.field side) 33) (.read 21 1 33)) (.read 16 1 36)

def routine (side : Bool) : Code :=
  ifEq 20 8 (Routine.skip regs 10) (.seq 8 ((setup side).toRoutine 8) loop)

def Matched (s : State) (h g : Rows 10) (cs : List Cell) (shared : Prop) :=
  (¬ shared ∧ g = h) ∨
    (shared ∧ ∃ pub, s.reg 16 = .ptr pub ∧
      g = pairLocal (s.reg 30) (fieldAt h pub 1) h cs)

variable {d : Directory} {I : Inputs} {loc : LocatorTable} {side : Bool}
    {p : Point} {L : List Point} {s t : State} {h f live : Rows 10}
    {cs : List Cell} {ls bs rs : List ℕ}

theorem routine_runs (a : Facts d I loc side p L h f s live cs ls bs rs)
    (k : Preserves s.heap t.heap live.keys) (high : High s t) (nil : t.reg 8 = .nil) :
    ∃ u, (routine side).Runs t u (25*cs.length+8) t.size ∧
      (∀ i : Fin regs, i.val ≤ 32 → u.reg i = t.reg i) ∧
      Preserves s.heap u.heap live.keys ∧ Matched s t.heap u.heap cs (p ∈ I.side (!side)) := by
  rcases a.other with ⟨gone,empty⟩|⟨shared,nz,i,r,ptr,lk,after,before,_⟩
  · have ev := ifEq_true (Q:=Routine.seq 8 ((setup side).toRoutine 8) loop)
      (show t.reg 20 = t.reg 8 by rw [high 20 (by decide),nil,empty]) (Routine.skip_runs t)
    exact ⟨t,ev.mono (by omega) (by omega),fun _ _ => rfl,k,.inl ⟨gone,rfl⟩⟩
  have ne : t.reg 20 ≠ t.reg 8 := by rw [high 20 (by decide),nil];exact nz
  obtain ⟨root,j,v,top,prev,read,edge⟩ := a.incoming
  obtain ⟨row,l,low⟩ := k.low _ _ read
  have right := (low (slot side root j) (by unfold slot;split <;> cases side <;> decide)).trans edge
  have full : s.heap.lookup i = some r := a.heap _ _ lk
  obtain ⟨y,rd,z⟩ := k.low _ _ full
  let u := (t.put 33 (first cs (s.reg 22))).put 36 (y 1)
  have pc := (high 16 (by decide)).trans ptr
  have pr := (high 21 (by decide)).trans prev
  have core := (high 18 (by decide)).trans top
  have ev : (setup side).exec t = some u := by
    by_cases e : j = root
    · subst j
      simp [slot] at right
      simp +decide [setup,Step.exec,Store.put,u,pc,pr,core,nil,DirectLinks.prev,l,rd,right]
    simp [slot,e] at right
    simp +decide [setup,Step.exec,Store.put,u,pc,pr,nil,DirectLinks.prev,e,l,rd,right]
  have enter : ((setup side).toRoutine 8).Runs t u 4 t.size := (Step.sound _ 8 ev).1
  have dom : live.keys ⊆ u.heap.keys := by
    change live.keys ⊆ t.heap.keys
    rw [k.keys]
    intro i m
    obtain ⟨_,l⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
    exact Finmap.mem_of_lookup_eq_some (a.heap _ _ l)
  obtain ⟨x,run,save,out,ef⟩ := loop_runs (s:=u) (prev:=s.reg 30) (next:=y 1)
    rfl (high _ (by decide)) nil (high _ (by decide)) rfl before
    (by rw [z 1 (by decide)];exact after) dom (k.links a.links) a.diff a.mem
  have sz := enter.output_size
  have tr := ifEq_false (P:=Routine.skip regs 10) ne (Routine.seq_runs 8 enter run)
  refine ⟨x,tr.mono (by omega) (by omega),?_,k.trans ef,.inr ⟨shared,i,ptr,?_⟩⟩
  · intro j m
    have e : j ≠ 33 ∧ j ≠ 36 ∧ j ≠ 37 ∧ j ≠ 38 := by unfold regs at *;omega
    rw [save j e.1 e.2.2.1 e.2.2.2]
    simp [u,Store.put,e.1,e.2.1]
  rw [at_read rd];exact out

end Neighbor

end DCH.Unified.Merger.DirectLinks
