module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinCanonical
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPatchGraph
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open GraphRows SpineCore.Init
variable {x : Data} {h g placed : Heap} {w : SpineBack.Window} {i : ℕ} {ns : List ℕ}
  {r : ℕ} {tab : IncidentTable}

theorem GraphRows.canonical_congr (x : Data) (e : g.lookup i = h.lookup i) :
    (canonical x g).lookup i = (canonical x h).lookup i := by
  have iff : masked x g i ↔ masked x h i := by simp only [masked,scalarTag,e]
  cases lk : h.lookup i with
  | none =>
    have off := Finmap.lookup_eq_none.mp lk
    have none := Finmap.lookup_eq_none.mp (e.trans lk)
    have no : i ∉ canonical x h := by rw [←Finmap.mem_keys,canonical_keys,Finmap.mem_keys];exact off
    have ng : i ∉ canonical x g := by rw [←Finmap.mem_keys,canonical_keys,Finmap.mem_keys];exact none
    rw [Finmap.lookup_eq_none.mpr no,Finmap.lookup_eq_none.mpr ng]
  | some row =>
    rw [canonical_read _ lk,canonical_read _ (e.trans lk)]
    by_cases m : masked x h i
    · simp only [restoreTag,dite_eq_left m,dite_eq_left (iff.mpr m)]
    simp only [restoreTag,dite_eq_right m,dite_eq_right (mt iff.mp m)]

theorem GraphRows.PinsOnly.restore (a : PinsOnly x h g) (nd : x.bodyIds.Nodup) :
    PinsOnly x (canonical x h) (canonical x g) := by
  refine ⟨by rw [canonical_keys,canonical_keys,a.keys],?_,
    fun _ off => canonical_congr _ (a.off _ off)⟩
  intro i q lk
  by_cases m : i ∈ x.all.map Loc.cache
  · obtain ⟨_,prev,eq⟩ := a.same _ _ ((PinCourse.cache_canonical nd m).symm.trans lk)
    exact ⟨_,(PinCourse.cache_canonical nd m).trans prev,eq⟩
  exact ⟨_,(canonical_congr x (a.off i m).symm).trans lk,fun _ _ => rfl⟩

theorem OwnerPatch.Rewired.restore (a : Rewired x h g) (nd : x.bodyIds.Nodup) :
    Rewired x (canonical x h) (canonical x g) := by
  refine ⟨by rw [canonical_keys,canonical_keys,a.keys],fun _ off => canonical_congr _ (a.off _ off),?_⟩
  intro i q lk
  by_cases m : Cross.Owned x i
  · obtain ⟨o,mo,rfl⟩ := m
    obtain ⟨_,prev,eq⟩ := a.retain ((PinCourse.owner_canonical nd mo).symm.trans lk)
    exact ⟨_,(PinCourse.owner_canonical nd mo).trans prev,eq⟩
  exact ⟨_,(canonical_congr x (a.off i m)).trans lk,rfl⟩

theorem GraphRows.PinsOnly.loc (a : PinsOnly x h g) (nd : x.bodyIds.Nodup)
    (m : i ∈ x.all.map Loc.addr) : g.lookup i = h.lookup i := by
  apply a.off
  obtain ⟨_,mv,rfl⟩ := List.mem_map.mp m
  exact fun n => address_off nd mv (cache_port n).mem

theorem OwnerPatch.Rewired.loc (a : Rewired x h g) (nd : x.bodyIds.Nodup)
    (m : i ∈ x.all.map Loc.addr) : g.lookup i = h.lookup i := by
  apply a.off
  obtain ⟨_,mv,rfl⟩ := List.mem_map.mp m
  exact fun n => address_off nd mv (owner_port n true).mem

end DCH.Unified.Merger.PhysMergerFinal.Finish
