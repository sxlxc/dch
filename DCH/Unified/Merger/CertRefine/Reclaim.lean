module

public import DCH.Unified.Merger.CertRefine.Reach
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

namespace Release
def start : Step 16 10 :=
  .seqList [.read 9 0 0,.read 9 1 7,.clear 8,.free 9]

theorem start_runs (s : Mem) {root : ℕ} {b frame : Rows 10} {l r v : Word}
    (cur : s.reg 9 = .ptr root) (heap : s.heap = b.insert root (directoryRow l r v) ∪ frame)
    (free : root ∉ b) (dis : (b.insert root (directoryRow l r v)).Disjoint frame) :
    ∃ t, (start.toRoutine 8).Runs s t 7 s.size ∧ t.size ≤ s.size ∧
      t.reg 0 = l ∧ t.reg 7 = r ∧ t.reg 8 = .nil ∧ t.heap = b ∪ frame := by
  have m : root ∈ b.insert root (directoryRow l r v) := Finmap.mem_insert.mpr (.inl rfl)
  have mem : root ∈ s.heap := heap ▸ Finmap.mem_union.mpr (.inl m)
  have rd : s.heap.lookup root = some (directoryRow l r v) := by
    rw [heap,Finmap.lookup_union_left m,Finmap.lookup_insert]
  let t : Mem := ⟨(((s.put 0 l).put 7 r).put 8 .nil).reg,s.heap.erase root⟩
  have ev : start.exec s = some t := by
    simp +decide [start,Step.seqList,Step.exec,cur,rd,Store.put,mem,t,directoryRow]
  refine ⟨t,(Step.sound _ _ ev).1,keys_erase_card_le _ _,by simp +decide [t,Store.put],
    by simp +decide [t,Store.put],by simp [t,Store.put],?_⟩
  change s.heap.erase root = _
  have away : root ∉ frame := dis _ m
  rw [heap,← rows_insert_union away]
  apply Finmap.ext_lookup
  intro j
  by_cases e : j = root
  · subst j
    rw [Finmap.lookup_union_right free,Finmap.lookup_eq_none.mpr away];simp
  rw [Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ e]
end Release

def reclaimCoreRoutine : Program :=
  .seq 8 (Release.start.toRoutine 8) (.seq 8 Release.loop (.seq 8 (rCopy 7 0) Release.loop))

open Release

theorem reclaimCoreRoutine_runs {d : Directory} {root : ℕ} {I : Inputs} {loc : LocatorTable}
    (s : Mem) {owned frame : Rows 10} (rep : CoreRep d root I loc owned)
    (heap : s.heap = owned ∪ frame) (dis : owned.Disjoint frame) (cur : s.reg 9 = .ptr root) :
    ∃ t work, reclaimCoreRoutine.Runs s t work s.size ∧ t.heap = frame ∧
      work ≤ 11 * (1 + owned.keys.card) := by
  have sz := rep.live_space
  obtain ⟨A,B,out,a,b,load,chg,_,_,_,free,rfl,_⟩ := rep.graph
  obtain ⟨u,init,small,first,second,nil,hu⟩ := start_runs s cur heap free dis
  obtain ⟨ha,hb,eq,nd⟩ := reachable load chg
  obtain ⟨na,nb,apart⟩ := List.nodup_append.mp nd
  have lift (i) (m : i ∈ ids (cache b) A ++ ids (cache b) B) :
      u.heap.lookup i = b.lookup i := by
    have z : i ∈ b.keys := eq ▸ List.mem_toFinset.mpr m
    rw [hu,Finmap.lookup_union_left (Finmap.mem_keys.mp z)]
  obtain ⟨v,left,sv,lv,save,zero⟩ := loop_runs u first nil
    (ha.lift (fun i m => lift i (List.mem_append_left _ m))) na
  let w := v.put 0 (v.reg 7)
  have rr : w.reg 0 = head B := by simp [w,Store.put,save,second]
  have rz : w.reg 8 = .nil := by simp +decide [w,Store.put,zero]
  have rest : Thread w.heap (cache b) B := by
    apply hb.lift
    intro i mi
    have no : i ∉ ids (cache b) A := fun m => apart _ m _ mi rfl
    change v.heap.lookup i = _
    rw [lv,ite_eq_right no,lift i (List.mem_append_right _ mi)]
  obtain ⟨t,right,_,lt,_⟩ := loop_runs w rr rz rest nb
  have cost := Routine.seq_runs 8 init (Routine.seq_runs 8 left
    (Routine.seq_runs 8 (rCopy_runs v 7 0) right))
  refine ⟨t,_,cost.mono le_rfl (by have : w.size = v.size := rfl;omega),?_,?_⟩
  · apply Finmap.ext_lookup
    intro i
    rw [lt]
    change (if _ then none else v.heap.lookup i) = _
    rw [lv]
    have iff : i ∈ b ↔ i ∈ ids (cache b) A ∨ i ∈ ids (cache b) B := by
      rw [← Finmap.mem_keys,← eq,List.mem_toFinset,List.mem_append]
    by_cases m : i ∈ b
    · have away : i ∉ frame := dis i (Finmap.mem_insert.mpr (.inr m))
      rw [Finmap.lookup_eq_none.mpr away]
      rcases iff.mp m with h | h <;> simp [h]
    obtain ⟨x,y⟩ := not_or.mp (mt iff.mpr m)
    rw [ite_eq_right y,ite_eq_right x,hu,Finmap.lookup_union_right m]
  obtain ⟨pa,pb,_⟩ := load.info
  have la : A.length = I.left.length := by simpa using congrArg List.length pa
  have lb : B.length = I.right.length := by simpa using congrArg List.length pb
  omega

end DCH.Unified.Merger.CertRefine
