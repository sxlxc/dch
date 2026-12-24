module

public import DCH.Unified.Merger.MergerReplace.Paint
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical

namespace Search
open MergerBands

def follow : Step 16 10 := .seq (.copy 0 4) (.read 0 2 0)
def seek : CertRefine.Program := repeatWhileNeq 0 8 8 (follow.toRoutine 8)
def save : Step 16 10 := .seqList [.copy 0 3,.clear 4,.clear 8]
def reset : Step 16 10 := .seqList [.copy 3 0,.clear 1,.const 0 2,.const 1 9]
def index : CertRefine.Program :=
  .seq 8 (save.toRoutine 8) (.seq 8 seek (.seq 8 (reset.toRoutine 8) loop))
def build : CertRefine.Program := .seq 8 Vertices.routine index

variable {h f : Rows 10} {s : Mem} {xs : List TaggedPoint} {ads : List ℕ}

theorem seek_runs (a : Spine 2 s.heap (s.reg 0) ads) (nil : s.reg 8 = .nil) :
    ∃ t, seek.Runs s t (5*ads.length+1) s.size ∧ t.heap = s.heap ∧
      t.reg 3 = s.reg 3 ∧ t.reg 8 = .nil ∧ t.reg 4 = Arena.front ads.reverse (s.reg 4) := by
  induction ads generalizing s with
  | nil => exact ⟨s,whileNeq_done (Eq.trans a nil.symm),rfl,rfl,nil,rfl⟩
  | cons i is ih =>
    obtain ⟨ptr,r,lk,tail⟩ := a
    let u := (s.put 4 (.ptr i)).put 0 (r 2)
    have go : (follow.toRoutine 8).Runs s u 3 s.size :=
      (Step.sound _ _ (by simp +decide [follow,Step.exec,u,Store.put,ptr,lk])).1
    obtain ⟨t,run,heap,first,null,last⟩ := ih (s:=u)
      (by simpa [u,Store.put] using tail) (by simp +decide [u,Store.put,nil])
    have ne : s.reg 0 ≠ s.reg 8 := by simp [ptr,nil]
    refine ⟨t,(whileNeq_step ne go run).mono (by rw [List.length_cons];omega)
      (by have := go.output_size;omega),heap,first.trans (by simp +decide [u,Store.put]),null,?_⟩
    rw [last,List.reverse_cons,show u.reg 4 = .ptr i by simp +decide [u,Store.put]]
    cases is.reverse <;> rfl

theorem index_runs (heap : s.heap = h ∪ f) (dis : h.Disjoint f) (keys : h.keys = ads.toFinset)
    (nd : ads.Nodup) (len : ads.length = xs.length) (src : Spine 2 h (s.reg 0) ads)
    (pts : SymbolicCreate.PtCells f h xs ads) :
    ∃ t g, index.Runs s t (44*xs.length+18) s.size ∧ t.heap = g ∪ f ∧
      g.Disjoint f ∧ Chain g xs ads ∧ t.reg 3 = front ads ∧ t.reg 4 = back ads := by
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
  let z := (((v.put 0 (v.reg 3)).put 1 .nil).put 2 (.scalar 0)).put 9 (.scalar 1)
  have set : (reset.toRoutine 8).Runs v z 7 v.size :=
    (Step.sound _ _ (by simp [reset,Step.seqList,Step.exec,z])).1
  have first' : v.reg 3 = front ads := first.trans
    ((show u.reg 3 = s.reg 0 by simp +decide [u,Store.put]).trans (Vertices.front src))
  have last' : v.reg 4 = back ads := by
    rw [last,show u.reg 4 = .nil by simp +decide [u,Store.put]];rfl
  obtain ⟨t,g,run,out,sep,key,rows,l,r,_⟩ := loop_runs (s:=z) (n:=0)
    (hv.trans heap) dis pts nd (by simp +decide [z,Store.put,first'])
    (by simp +decide [z,Store.put]) (by simp +decide [z,Store.put,nil]) (by simp [z,Store.put])
  have le := scan.output_size
  have sz : z.size = v.size := rfl
  have us : u.size = s.size := rfl
  refine ⟨t,g,(Routine.seq_runs 8 init (Routine.seq_runs 8 scan (Routine.seq_runs 8 set run))).mono
    (by omega) (by omega),out,sep,⟨key.trans keys,nd,len,?_⟩,?_,?_⟩
  · simpa +decide [z,Store.put,first',last'] using rows
  · simp +decide [l,z,Store.put,first']
  simp +decide [r,z,Store.put,last']

theorem build_runs (a : Renew.Cursor s.heap (s.reg 0) xs) :
    ∃ t g ads, build.Runs s t (70*xs.length+30) (s.size+xs.length) ∧
      t.heap = g ∪ s.heap ∧ g.Disjoint s.heap ∧ Chain g xs ads ∧
      t.reg 3 = front ads ∧ t.reg 4 = back ads := by
  obtain ⟨u,h,ads,copy,hu,dis,keys,nd,len,sp,_,pts⟩ := a.project (s:=s) (fun _ _ l => l)
  obtain ⟨t,g,run,rest⟩ := index_runs hu dis keys nd len sp pts
  exact ⟨t,g,ads,(Routine.seq_runs 8 copy run).mono (by omega) (max_le le_rfl copy.output_size),rest⟩

end Search

end DCH.Unified.Merger.MergerReplace
