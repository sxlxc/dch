module

public import DCH.Unified.Merger.MergerBands.Sweep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Gaps
open SymbolicCreate

def enter : Step 16 10 := .seqList [.read 0 0 3,.read 0 1 4,.read 0 3 2,.read 0 2 0]
def loop : CertRefine.Program := repeatWhileNeq 0 8 8 (.seq 8 (enter.toRoutine 8) sweep)
def routine : CertRefine.Program := .seq 8 Copy.init loop

theorem Selections.pos {f : Rows 10} {w : Word} {lo hi : SymX} {ds : List SymGap}
    (items : Selections f lo w hi ds) : 0 < ds.length := by
  cases items <;> simp

theorem loop_runs {f base : Rows 10} {w : Word} {ds es : List SymGap} {s : Mem}
    (bands : Bands base w ds) (a : Out s f base es) (cur : s.reg 0 = w) :
    ∃ t, loop.Runs s t (29*ds.length+1) (s.size+ds.length) ∧ Out t f base (ds ++ es) := by
  induction bands generalizing s es with
  | nil => exact ⟨s,whileNeq_done (cur.trans a.nil.symm),a⟩
  | @step i r lo hi l h ds bs lk left right lx hy items _ ih =>
    let u := (((s.put 3 (.ptr l)).put 4 (.ptr h)).put 2 (r 3)).put 0 (r 2)
    have ev : enter.exec s = some u := by
      simp +decide [enter,Step.seqList,Step.exec,cur,a.read _ _ (a.inc _ _ lk),left,right,u,Store.put]
    have read : (enter.toRoutine 8).Runs s u 7 s.size := (Step.sound _ _ ev).1
    have b : Out u f base es := a.keep rfl (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put])
    obtain ⟨v,run,c,save⟩ := sweep_runs items b (by simp +decide [u,Store.put])
      ⟨l,by simp +decide [u,Store.put],lx⟩ ⟨h,by simp +decide [u,Store.put],hy⟩
    obtain ⟨t,go,out⟩ := ih c (save.trans (by simp [u,Store.put]))
    have sz := run.output_size
    have eq : u.size = s.size := rfl
    have pos := items.pos
    have ne : s.reg 0 ≠ s.reg 8 := by simp [cur,a.nil]
    rw [List.length_append,List.append_assoc]
    exact ⟨t,(whileNeq_step (g:=8) ne (Routine.seq_runs 8 read run) go).mono
      (by omega) (by omega),out⟩

theorem routine_runs {s : Mem} {ds : List SymGap} {base : Rows 10}
    (inc : Seed.Contains base s.heap) (bands : Bands base (s.reg 0) ds) :
    ∃ t g ads, routine.Runs s t (29*ds.length+5) (s.size+ds.length) ∧
      t.heap = g ∪ s.heap ∧ g.Disjoint s.heap ∧ g.keys = ads.toFinset ∧ ads.Nodup ∧
      ads.length = ds.length ∧ Spine 2 g (t.reg 1) ads ∧
      GapCells base g ds ads ∧ SymGapList t.heap (t.reg 1) ds ads := by
  let u := (s.put 8 .nil).put 1 .nil
  have init : Copy.init.Runs s u 3 s.size :=
    (Routine.seq_runs 8 (rClear_runs s 8) (rClear_runs (s.put 8 .nil) 1)).mono le_rfl
      (max_le le_rfl le_rfl)
  have empty : Out u s.heap base [] := by
    refine ⟨inc,by simp +decide [u,Store.put],∅,[],by simp [u,Store.put],
      fun _ m _ => Finmap.notMem_empty m,by simp,by simp,rfl,?_,trivial⟩
    change u.reg 1 = .nil; simp [u,Store.put]
  obtain ⟨t,loop',a⟩ := loop_runs bands empty (by simp +decide [u,Store.put])
  rw [List.append_nil] at a
  obtain ⟨g,ads,heap,sep,k,n,len,path,cells⟩ := a.rows
  have sz : u.size = s.size := rfl
  refine ⟨t,g,ads,(Routine.seq_runs 8 init loop').mono (by omega) (by omega),
    heap,sep,k,n,len,path,cells,Seed.Tape.front path,liftCells cells (fun _ _ l => a.read _ _ (inc _ _ l)) ?_⟩
  intro i r l
  rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some l),l]

end Gaps
end DCH.Unified.Merger.MergerBands
