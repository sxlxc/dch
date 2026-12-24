module
public import DCH.Unified.Merger.SpineFront.PassageWrite
import Mathlib.Tactic

/-! The leader-change case has a single surviving locator instead of a packet. It is inspected in place. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open DisjointCoreCreate.Bridge Extract CutList

namespace Passage
open FingerTree24Mut (Step)
open TaggedLane Release


variable {s : Machine} {u v p lo hi : Loc} {vs pre xs : List Loc} {k f : Heap}
  {a b : Option Loc} {node loc : Row}

def singleStep : Step 140 10 := .seq (.seq (.read 125 7 109) (.read 125 2 110)) cross

def singleScan := Routine.seq 104 (start.toRoutine 104)
  (.seq 104 (singleStep.toRoutine 104) (closeScan.toRoutine 104))

theorem single_step (ok : At s p u a b) (addr : s.reg 125 = .ptr v.addr)
    (read : s.heap.lookup v.addr = some loc) (tag : loc 7 = optPtr v.shortcut)
    (cache : loc 2 = .ptr v.cache) :
    ∃ t, (singleStep.toRoutine 104).Runs s t 26 s.size ∧ t.heap = s.heap ∧ Same s t ∧
      At t p v (edge p false u v a) (edge p true u v b) := by
  let y := (s.put 109 (optPtr v.shortcut)).put 110 (.ptr v.cache)
  have call : (Step.seq (.read 125 7 109) (.read 125 2 110)).exec s = some y := by
    simp +decide [Step.exec,addr,read,tag,cache,y,Store.put]
  have prep : At y p u a b := ⟨ok.nil,ok.core,ok.tag,ok.cache,ok.west,ok.east⟩
  obtain ⟨t,run,hp,keep,_,dest⟩ := cross_exec (v:=v) prep rfl rfl
  have all : singleStep.exec s = some t := by rw [singleStep,Step.exec,call,Option.bind_some,run]
  refine ⟨t,(Step.sound _ 104 all).1.mono (by decide) le_rfl,hp,?_,dest⟩
  intro i free
  apply (keep i free).trans
  unfold saved at free
  simp [y,Store.put,show i ≠ 109 by omega,show i ≠ 110 by omega]

theorem single_scan {x : Data} {pkt}
    (cand : Candidates (bank s) x lo p hi pkt) (addr : s.reg 125 = .ptr v.addr)
    (read : s.heap.lookup v.addr = some loc) (tag : loc 7 = optPtr v.shortcut)
    (cache : loc 2 = .ptr v.cache)
    {l r : Row} (left : s.heap.lookup lo.addr = some l) (lc : l 2 = .ptr lo.cache)
    (right : s.heap.lookup hi.addr = some r) (rc : r 2 = .ptr hi.cache) :
    ∃ t, singleScan.Runs s t 72 s.size ∧ t.heap = s.heap ∧ Same s t ∧
      t.reg 111 = value (picked lo p hi [v] false) ∧ t.reg 112 = value (picked lo p hi [v] true) := by
  obtain ⟨y,one,hp,save,_,ok⟩ := start_runs (s:=s) (p:=p) cand.before left lc cand.west cand.center
  obtain ⟨z,two,hp',keep,next⟩ := single_step ok
    ((save 125 (by unfold saved;decide)).trans addr) (hp.symm ▸ read) tag cache
  have same : Same s z := fun i m => (keep i m).trans (save i m)
  have eq := hp'.trans hp
  obtain ⟨t,three,hp'',hold,rest⟩ := closed (hi:=hi) next
    ((same 127 (by unfold saved;decide)).trans cand.after) (eq.symm ▸ right) rc
    ((same 133 (by unfold saved;decide)).trans cand.east)
  exact ⟨t,(Routine.seq_runs 104 one (Routine.seq_runs 104 two three)).mono (by omega)
    (max_le le_rfl (max_le one.output_size (two.output_size.trans one.output_size))),
    hp''.trans eq,fun i m => (hold i m).trans (same i m),rest⟩


end Passage
end DCH.Unified.Merger.SpineFront
