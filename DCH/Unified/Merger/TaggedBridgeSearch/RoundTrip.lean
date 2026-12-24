module

public import DCH.Unified.Merger.TaggedBridgeSearch.Build
public import DCH.Unified.Merger.TaggedBridgeSearch.Release
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TaggedBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch PointerBridgeSearch
open HeapFrame DCH.Unified.JoinDelete
open scoped Classical

open MergerReplace.Search (atAddr front model)

theorem chainKeys_list (ads : List ℕ) :
    chainKeys (atAddr ads) ads.length = ads.toFinset := by
  ext x
  simp only [chainKeys,Finset.mem_image,Finset.mem_range,List.mem_toFinset]
  constructor
  · rintro ⟨i,hi,rfl⟩
    simp [atAddr,hi]
  · intro m
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    exact ⟨i,hi,by simp [atAddr,hi]⟩

theorem ptrChainTagged_reclaim_frame {s : Store 16 10} {a tag A} {g frame : Rows 10}
    (hc : PtrChainTagged s.heap a tag A) (heap : s.heap = g ∪ frame)
    (sep : g.Disjoint frame) (keys : g.keys = chainKeys a A.length)
    (start : s.reg 0 = cursor a A.length 0) :
    ∃ t, reclaimRoutine.Runs s t (7*A.length+3) s.size ∧ t.heap = frame ∧ t.reg 0 = .nil := by
  obtain ⟨t,run,nil,lk⟩ := ptrChainTagged_reclaim_runs hc start
  refine ⟨t,run,?_,nil⟩
  apply Finmap.ext_lookup
  intro x
  simp only [lk,← keys,Finmap.mem_keys,heap]
  split
  · rename_i m
    exact (Finmap.lookup_eq_none.mpr (sep _ m)).symm
  · rename_i m
    exact Finmap.lookup_union_right m

/-- Exercise the actual head returned by construction. No externally supplied
addresses or auxiliary rows are needed to restore the original heap. -/
theorem ptrChainTagged_build_reclaim_runs {s : Store 16 10} {ls : List ℕ} {xs : List TaggedPoint}
    (src : Build.Source s.heap ls xs) (start : s.reg 0 = front ls) :
    ∃ t, (buildRoutine.seq 8 (.seq 8 (rCopy 10 0) reclaimRoutine)).Runs
      s t (39*xs.length+16) (s.size+xs.length+1) ∧ t.heap = s.heap := by
  obtain ⟨u,g,ads,build,heap,sep,keys,_,len,_,head,_,hc⟩ := ptrChainTagged_build_runs src start
  let v := u.put 0 (u.reg 10)
  have cur : v.reg 0 = cursor (atAddr ads) (model xs).length 0 := by
    simp only [v,Store.put,Function.update_self,head,cursor,model,← len]
    cases ads <;> rfl
  have ks : g.keys = chainKeys (atAddr ads) (model xs).length := by
    rw [keys,model,← len,chainKeys_list]
  obtain ⟨t,run,out,_⟩ := ptrChainTagged_reclaim_frame (s:=v) hc heap sep ks cur
  have sz := build.output_size
  change reclaimRoutine.Runs v t (7*xs.length+3) u.size at run
  refine ⟨t,(Routine.seq_runs 8 build (Routine.seq_runs 8 (rCopy_runs u 10 0) run)).mono
    (by omega) (by omega),out⟩

end DCH.Unified.Merger.TaggedBridgeSearch
