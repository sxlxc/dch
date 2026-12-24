module
public import DCH.Unified.Merger.SpineFront.PassageScan
import Mathlib.Tactic

/-! A bounded scan over the freshly linked nodes and one final comparison with the east sentinel. -/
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

def finish : Routine 140 10 := .seq 104 scan (closeScan.toRoutine 104)

theorem finish_runs (path : Tagged k xs (fun _ _ => none)) (assets : Assets k xs)
    (ptr : LocCaches k xs) (sp : Split s.heap k f) (span : xs = pre ++ vs)
    (cur : s.reg 105 = after vs) (ok : At s p u a b)
    (rp : s.reg 127 = .ptr hi.addr)
    (lk : s.heap.lookup hi.addr = some loc) (rc : loc 2 = .ptr hi.cache)
    (r : s.reg 133 = optPtr hi.shortcut) :
    ∃ t, finish.Runs s t (34*vs.length+28) s.size ∧ t.heap = s.heap ∧ Same s t ∧
      t.reg 111 = value (follow p false u (vs ++ [hi]) a) ∧
      t.reg 112 = value (follow p true u (vs ++ [hi]) b) := by
  suffices ∃ y t, scan.Runs s y (34*vs.length+1) s.size ∧
      (closeScan.toRoutine 104).Runs y t 26 s.size ∧ t.heap = s.heap ∧ Same s t ∧
      t.reg 111 = value (follow p false u (vs ++ [hi]) a) ∧
      t.reg 112 = value (follow p true u (vs ++ [hi]) b) by
    obtain ⟨_,_,go,last,hp,out⟩ := this
    exact ⟨_,(Routine.seq_runs 104 go last).mono (by omega) (max_le le_rfl le_rfl),hp,out⟩
  induction vs generalizing pre s u a b with
  | nil =>
    obtain ⟨t,done_,hp,rest⟩ := closed ok rp lk rc r
    exact ⟨_,_,whileNeq_done (cur.trans ok.nil.symm),done_,hp,rest⟩
  | cons v vs ih =>
    change s.reg 105 = .ptr v.node at cur
    have mv : v ∈ xs := by simp [span]
    obtain ⟨_,_,_,_,rd⟩ := TaggedLane.read path span
    obtain ⟨_,_,⟨⟨_,get,_,tag⟩,_⟩,_⟩ := assets v mv
    obtain ⟨_,q,cache⟩ := ptr v mv
    cases Option.some.inj (get.symm.trans q)
    obtain ⟨y,one,hp,save,head,next⟩ := visit_exec cur ok (sp.read rd) rfl (vs:=vs) rfl (sp.read get) tag cache
    have forward : xs = (pre ++ [v]) ++ vs := by simp [span]
    obtain ⟨w,t,go,done_,heap,keep,rest⟩ := ih (s:=y) (by rw [hp];exact sp) forward head next
      ((save 127 (by unfold saved;decide)).trans rp) (hp.symm ▸ lk) ((save 133 (by unfold saved;decide)).trans r)
    have ne : s.reg 105 ≠ s.reg 104 := by simp [cur,ok.nil]
    have sz : y.size = s.size := by simp only [Store.size,hp]
    exact ⟨_,_,(whileNeq_step ne one go).mono (by simp only [List.length_cons];omega)
      (by simp [sz]),sz ▸ done_,heap.trans hp,fun i m => (keep i m).trans (save i m),rest⟩

def start : Step 140 10 := .seqList [.clear 104,.clear 111,.clear 112,.copy 131 113,.read 126 2 114]

theorem start_runs (lp : s.reg 126 = .ptr lo.addr)
    (lk : s.heap.lookup lo.addr = some loc) (lc : loc 2 = .ptr lo.cache)
    (l : s.reg 131 = optPtr lo.shortcut) (owner : s.reg 132 = optPtr p.shortcut) :
    ∃ t, (start.toRoutine 104).Runs s t 18 s.size ∧ t.heap = s.heap ∧ Same s t ∧
      t.reg 105 = s.reg 105 ∧ At t p lo none none := by
  let t := ((((s.put 104 .nil).put 111 .nil).put 112 .nil).put 113
    (optPtr lo.shortcut)).put 114 (.ptr lo.cache)
  have go : start.exec s = some t := by
    simp +decide [start,Step.exec,Step.seqList,Store.put,t,l,lp,lk,lc]
  refine ⟨_,(Step.sound _ 104 go).1.mono (by decide) le_rfl,rfl,?_,rfl,rfl,owner,rfl,rfl,rfl,rfl⟩
  intro i m
  unfold saved at m
  simp [t,Store.put,show i ≠ 104 by omega,show i ≠ 111 by omega,show i ≠ 112 by omega,
    show i ≠ 113 by omega,show i ≠ 114 by omega]


end Passage
end DCH.Unified.Merger.SpineFront
