module
public import DCH.Unified.Merger.DisjointCore.Relink
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open PerturbCmp TaggedBridgeSearch SymbolicApply
open MergerReplace.Search (atAddr model)
open TieBookWrapper (Mem Code)
open FingerTree24Mut (Step)

theorem cache_compatible {h : Heap} {v : Loc} (lk : h.lookup v.cache = some (cacheRow v)) :
    SymbolicApply.TaggedPointRow h v.cache v.point ∧
    SymbolicCreate.TaggedPointRow h v.cache v.point ∧
    SymbolicBridgeSearch.TaggedPointRow h v.cache v.point := by
  have rd : SymbolicCreate.TaggedPointRow h v.cache v.point := ⟨_,lk,rfl,rfl,rfl⟩
  exact ⟨rd,rd,rd⟩

def Prepared (h : Heap) : List Loc → Prop
  | [] => True
  | v::vs => h.lookup v.cache = some (cacheRow v) ∧
    (∃ r, h.lookup v.addr = some r ∧ r 1 = front (vs.map Loc.addr) ∧ r 2 = .ptr v.cache) ∧
    Prepared h vs

theorem Prepared.source {h : Heap} {vs : List Loc} (p : Prepared h vs) :
    Build.Source h (vs.map Loc.addr) (vs.map Loc.point) ∧
      ∀ i ∈ vs.map Loc.addr, i ∈ h := by
  induction vs with
  | nil => exact ⟨trivial,by simp⟩
  | cons v vs ih =>
    obtain ⟨rd,⟨r,lk,nxt,pt⟩,tail⟩ := p
    obtain ⟨src,live⟩ := ih tail
    have e : front (vs.map Loc.addr) = MergerReplace.Search.front (vs.map Loc.addr) := by
      cases vs <;> rfl
    refine ⟨⟨⟨_,_,lk,nxt.trans e,pt,(cache_compatible rd).2.2⟩,src⟩,?_⟩
    intro i m
    rcases List.mem_cons.mp m with rfl|m
    · exact Finmap.mem_of_lookup_eq_some lk
    exact live i m

def rewindSearch : TieBookWrapper.Micro := .seq (.copy 10 0) (.clear 8)
def buildSearch : Code := .seq 8 buildRoutine (.seq 8 (rewindSearch.toRoutine 8) Relink.loop)

/-- Allocate the search lane, then use its reverse tags to publish the
forward locator links. Every old field other than locator field 5 survives. -/
theorem buildSearch_runs {s : Mem} {vs : List Loc} (prep : Prepared s.heap vs)
    (nd : (vs.map Loc.addr).Nodup) (start : s.reg 0 = front (vs.map Loc.addr)) :
    ∃ t k g ads, buildSearch.Runs s t (39*vs.length+16) (s.size+vs.length+1) ∧
      t.heap = k ∪ g ∧ k.Disjoint g ∧ Relink.Installed s.heap k (vs.map Loc.addr) ads ∧
      t.reg 10 = front ads ∧ ads.Nodup ∧ ads.length = vs.length ∧
      search.owns (t.reg 10) g ∧
      PtrChainTagged t.heap (atAddr ads) (fun i => .ptr (atAddr (vs.map Loc.addr) i))
        ⟨model (vs.map Loc.point),fun _ _ => none⟩ := by
  obtain ⟨src,live⟩ := prep.source
  have eq (ls : List ℕ) : front ls = MergerReplace.Search.front ls := by cases ls <;> rfl
  obtain ⟨u,g,ads,run,heap,dis,keys,uniq,la,ll,head,tagged,_⟩ :=
    ptrChainTagged_build_runs (s:=s) src (start.trans (eq _))
  let v := (u.put 0 (u.reg 10)).put 8 .nil
  have setup : (rewindSearch.toRoutine 8).Runs u v 3 u.size := (Step.sound _ _ rfl).1
  obtain ⟨t,k,go,out,inst,save⟩ := Relink.run v (Relink.ofTagged tagged la ll) nd live
    (heap.trans (rows_union_comm dis)) (rows_disjoint_comm dis)
    (by simp +decide [v,Store.put,head,eq]) (by simp [v,Store.put])
  have sep := TieBookWrapper.sepKeys inst.1 (rows_disjoint_comm dis)
  have top : t.reg 10 = front ads := by simpa +decide [v,Store.put,head,eq] using save
  have size := run.output_size
  have vsz : v.size = u.size := rfl
  refine ⟨t,k,g,ads,(Routine.seq_runs 8 run (Routine.seq_runs 8 setup go)).mono
    (by simp;omega) (by simp only [List.length_map] at size ⊢; omega),out,sep,inst,top,uniq,
    by simpa using la,?_,⟨tagged.toLayout,?_⟩⟩
  · refine ⟨_,_,_,tagged,?_,?_⟩
    · rw [keys,SymChain.length,model,← la,chainKeys_list]
    rw [top,SymChain.length,model,← la]
    cases ads <;> rfl
  intro i hi
  rw [out]
  exact rightRead sep (tagged.nodeRow i hi)

end DCH.Unified.Merger.DisjointCore
