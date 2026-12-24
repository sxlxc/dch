module

public import DCH.Unified.Merger.PhysMergerImpl.Paint
public import DCH.Unified.Merger.MergerReplace.SearchBuild
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Bypass
open MergerReplace.Search (atAddr node model front back first_eq last_eq bypass)
open PointerBridgeSearch

open MergerBands
open MergerReplace.Search (seek seek_runs save)

def reset : Step 16 10 := .seq (.copy 3 0) (.clear 1)
def index : CertRefine.Program :=
  .seq 8 (save.toRoutine 8) (.seq 8 seek (.seq 8 (reset.toRoutine 8) loop))
def build : CertRefine.Program := .seq 8 Vertices.routine index

variable {h f : Rows 10} {s : Mem} {xs : List TaggedPoint} {ads : List ℕ}

theorem index_runs (wide : 2 ≤ xs.length) (heap : s.heap = h ∪ f) (dis : h.Disjoint f) (keys : h.keys = ads.toFinset)
    (nd : ads.Nodup) (len : ads.length = xs.length) (src : Spine 2 h (s.reg 0) ads)
    (pts : SymbolicCreate.PtCells f h xs ads) :
    ∃ t g, index.Runs s t (44*xs.length+18) s.size ∧ t.heap = g ∪ f ∧
      g.Disjoint f ∧ Paired g xs ads ∧ t.reg 3 = front ads ∧ t.reg 4 = back ads := by
  let u := ((s.put 3 (s.reg 0)).put 4 .nil).put 8 .nil
  have init : (save.toRoutine 8).Runs s u 5 s.size :=
    (Step.sound _ _ (by simp [save,Step.seqList,Step.exec,u])).1
  have path : Spine 2 u.heap (u.reg 0) ads := by
    rw [show u.reg 0 = s.reg 0 by simp +decide [u,Store.put]]
    apply src.mono
    intro i m
    change s.heap.lookup i = _
    rw [heap,Finmap.lookup_union_left (Finmap.mem_keys.mp (src.mem_keys _ m))]
  obtain ⟨v,scan,hv,first,nil,last⟩ := seek_runs path (by simp [u,Store.put])
  let z := (v.put 0 (v.reg 3)).put 1 .nil
  have set : (reset.toRoutine 8).Runs v z 3 v.size :=
    (Step.sound _ _ (by simp [reset,Step.exec,z])).1
  have first' : v.reg 3 = front ads := first.trans
    ((show u.reg 3 = s.reg 0 by simp +decide [u,Store.put]).trans (Vertices.front src))
  have last' : v.reg 4 = back ads := by
    rw [last,show u.reg 4 = .nil by simp +decide [u,Store.put]];rfl
  obtain ⟨t,g,run,out,sep,key,rows,l,r,_⟩ := loop_runs (s:=z)
    (hv.trans heap) dis pts nd (by simp +decide [z,Store.put,first'])
    (by simp +decide [z,Store.put,nil])
  have le := scan.output_size
  have sz : z.size = v.size := rfl
  have us : u.size = s.size := rfl
  refine ⟨t,g,(Routine.seq_runs 8 init (Routine.seq_runs 8 scan (Routine.seq_runs 8 set run))).mono
    (by omega) (by omega),out,sep,ofPath (key.trans keys) nd len ?_ wide,?_,?_⟩
  · simpa +decide [z,Store.put,first',last'] using rows
  · simp +decide [l,z,Store.put,first']
  simp +decide [r,z,Store.put,last']

theorem build_runs (wide : 2 ≤ xs.length) (a : Renew.Cursor s.heap (s.reg 0) xs) :
    ∃ t g ads, build.Runs s t (70*xs.length+30) (s.size+xs.length) ∧
      t.heap = g ∪ s.heap ∧ g.Disjoint s.heap ∧ Paired g xs ads ∧
      t.reg 3 = front ads ∧ t.reg 4 = back ads := by
  obtain ⟨u,h,ads,copy,hu,dis,keys,nd,len,sp,_,pts⟩ := a.project (s:=s) (fun _ _ l => l)
  obtain ⟨t,g,run,rest⟩ := index_runs wide hu dis keys nd len sp pts
  exact ⟨t,g,ads,(Routine.seq_runs 8 copy run).mono (by omega) (max_le le_rfl copy.output_size),rest⟩


end Bypass

end DCH.Unified.Merger.PhysMergerImpl
