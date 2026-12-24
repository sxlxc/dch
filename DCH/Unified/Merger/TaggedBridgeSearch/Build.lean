module

public import DCH.Unified.Merger.TaggedBridgeSearch.Populate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TaggedBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch PointerBridgeSearch
open HeapFrame DCH.Unified.JoinDelete
open scoped Classical

open MergerReplace.Search (front atAddr model)
open FingerTree24Mut (Step)

namespace Build

def loop : Routine 16 10 := repeatWhileNeq 0 8 8 (populate.toRoutine 8)

def beginLane : Step 16 10 := .seqList [.clear 8,.clear 2,
  .ifEq 0 8 (.clear 1) (.alloc 1),.copy 1 10]

variable {s : Machine} {h : Rows 10} {ls : List ℕ} {xs : List TaggedPoint}

theorem begin_runs (start : s.reg 0 = front ls) :
    ∃ t, (beginLane.toRoutine 8).Runs s t 8 (s.size+1) ∧
      Reserved s.heap ls (t.reg 1) t.heap ∧ t.reg 0 = front ls ∧
      t.reg 2 = .nil ∧ t.reg 8 = .nil ∧ t.reg 10 = t.reg 1 := by
  let a := s.heap.keys.sup Nat.succ
  let u := (s.put 8 .nil).put 2 .nil
  cases ls with
  | nil =>
    let t := (u.put 1 .nil).put 10 .nil
    change s.reg 0 = .nil at start
    have ev : beginLane.exec s = some t := by
      simp +decide [beginLane,Step.seqList,Step.exec,t,u,Store.put,start]
    refine ⟨t,(Step.sound _ _ ev).1,⟨by simp +decide [t,Store.put],rfl⟩,?_⟩
    change t.reg 0 = .nil ∧ _
    simp +decide [t,u,Store.put,start]
  | cons l ls =>
    let t : Machine := ⟨((u.put 1 (.ptr a)).put 10 (.ptr a)).reg,s.heap.insert a blank⟩
    change s.reg 0 = .ptr l at start
    have ev : beginLane.exec s = some t := by
      simp +decide [beginLane,Step.seqList,Step.exec,t,u,a,Store.put,start]
      rfl
    refine ⟨t,(Step.sound _ _ ev).1,⟨a,by simp +decide [t,Store.put],fresh_notMem_heap _,rfl⟩,?_⟩
    change t.reg 0 = .ptr l ∧ _
    simp +decide [t,u,Store.put,start]

theorem loop_runs (src : Source h ls xs) (pending : Reserved h ls (s.reg 1) s.heap)
    (cur : s.reg 0 = front ls) (nil : s.reg 8 = .nil) :
    ∃ t g ads, loop.Runs s t (32*xs.length+1) (s.size+xs.length) ∧
      t.heap = g ∪ h ∧ g.Disjoint h ∧ g.keys = ads.toFinset ∧ ads.Nodup ∧
      ads.length = xs.length ∧ ls.length = xs.length ∧ Path g (s.reg 2) ls xs ads ∧
      s.reg 1 = front ads ∧ t.reg 10 = s.reg 10 := by
  induction xs generalizing h s ls with
  | nil =>
    cases ls with
    | cons => contradiction
    | nil =>
      obtain ⟨head,heap⟩ := pending
      exact ⟨s,∅,[],whileNeq_done (cur.trans nil.symm),by rw [heap];ext; simp,
        fun _ m => (Finmap.notMem_empty m).elim,by simp, List.nodup_nil,rfl,rfl,trivial,head,rfl⟩
  | cons p ps ih =>
    cases ls with
    | nil => contradiction
    | cons l ls =>
      obtain ⟨⟨r,c,lk,nxt,cache,pt⟩,tail⟩ := src
      obtain ⟨i,dst,free,heap⟩ := pending
      change s.reg 0 = .ptr l at cur
      obtain ⟨u,go,ready,next,prev,null,save⟩ :=
        populate_runs heap free cur dst nil lk nxt cache pt
      let v := row p l (s.reg 2) (u.reg 1)
      obtain ⟨t,g,ads,run,out,dis,keys,nd,len,len',path,head,last⟩ :=
        ih (tail.insert free v) ready next null
      have away : i ∉ g := fun m => dis _ m (Finmap.mem_insert.mpr (.inl rfl))
      have dh : g.Disjoint h := fun _ m k => dis _ m (Finmap.mem_insert.mpr (.inr k))
      have ne : s.reg 0 ≠ s.reg 8 := by simp [cur,nil]
      have sz := go.output_size
      rw [prev] at path
      refine ⟨t,g.insert i v,i::ads,(whileNeq_step ne go run).mono
        (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega),
        ?_,rows_disjoint_insert_left dh free,?_,?_,by simp [len],by simp [len'],
        ⟨?_,path.insert away v⟩,dst,last.trans save⟩
      · rw [out,rows_union_comm dis,← Finmap.insert_union,← rows_union_comm dh,Finmap.insert_union]
      · rw [keys_insert_eq,keys,List.toFinset_cons]
      · exact List.nodup_cons.mpr ⟨fun m => away (Finmap.mem_keys.mp
          (keys.symm ▸ List.mem_toFinset.mpr m)),nd⟩
      · rw [Finmap.lookup_insert,← head]

end Build

def buildRoutine : Routine 16 10 := .seq 8 (Build.beginLane.toRoutine 8) Build.loop

/-- Input register 0 points to the first locator. Register 10 returns the
search head. All fresh rows belong to the output, with both shortcuts clear. -/
theorem ptrChainTagged_build_runs {s : Store 16 10} {ls : List ℕ} {xs : List TaggedPoint}
    (src : Build.Source s.heap ls xs) (start : s.reg 0 = front ls) :
    ∃ t g ads, buildRoutine.Runs s t (32*xs.length+10) (s.size+xs.length+1) ∧
      t.heap = g ∪ s.heap ∧ g.Disjoint s.heap ∧ g.keys = ads.toFinset ∧ ads.Nodup ∧
      ads.length = xs.length ∧ ls.length = xs.length ∧ t.reg 10 = front ads ∧
      PtrChainTagged g (atAddr ads) (fun i => .ptr (atAddr ls i)) ⟨model xs,fun _ _ => none⟩ ∧
      PtrChainTagged t.heap (atAddr ads) (fun i => .ptr (atAddr ls i)) ⟨model xs,fun _ _ => none⟩ := by
  obtain ⟨u,go,pending,cur,prev,nil,save⟩ := Build.begin_runs start
  obtain ⟨t,g,ads,run,out,dis,keys,nd,len,sz,path,head,last⟩ :=
    Build.loop_runs src pending cur nil
  rw [prev] at path
  have chain := path.stored len nd
  have le := go.output_size
  refine ⟨t,g,ads,(Routine.seq_runs 8 go run).mono (by omega) (by omega),out,dis,keys,
    nd,len,sz,last.trans (save.trans head),chain,chain.toLayout,?_⟩
  intro i hi
  have lk := chain.nodeRow i hi
  rw [out,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk]

end DCH.Unified.Merger.TaggedBridgeSearch
