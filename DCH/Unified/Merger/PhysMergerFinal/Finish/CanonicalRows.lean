module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphProjection
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Compressed
import Mathlib.Tactic

/-! Restore the logical shortcut reference at each implicitly marked address.
The physical storage is recovered pointwise by reapplying the same mask. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.GraphRows
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate SpineCore
open TieBookWrapper (Heap Row)
open scoped Classical

variable {x : Data} {h : Heap} {i root : ℕ} {r : Row} {v : Loc} {tab : IncidentTable}

def masked (x : Data) (h : Heap) (i : ℕ) :=
  i ∈ x.all.map Loc.addr ∧ scalarTag h i

def restoreTag (x : Data) (h : Heap) (i : ℕ) (r : Row) : Row :=
  if e : masked x h i then
    Function.update r 7 (optPtr (List.mem_map.mp e.1).choose.shortcut)
  else r

def canonical (x : Data) (h : Heap) :=
  mapped h h.keys.toList (restoreTag x h)

theorem canonical_keys (x : Data) (h : Heap) : (canonical x h).keys = h.keys := by
  rw [canonical,mapped_keys]
  simp

theorem canonical_read (x : Data) (lk : h.lookup i = some r) :
    (canonical x h).lookup i = some (restoreTag x h i r) :=
  mapped_read _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk))) lk

theorem restoreTag.low (x : Data) (h : Heap) (i : ℕ) (r : Row)
    (j : Fin 10) (ne : j ≠ 7) : restoreTag x h i r j = r j := by
  unfold restoreTag
  split <;> simp [ne]

theorem packed (x : Data) (h : Heap) : Packed (masked x h) (canonical x h) h := by
  refine ⟨fun i => ?_⟩
  cases e : h.lookup i with
  | none =>
    have m := Finmap.lookup_eq_none.mp e
    have k : i ∉ canonical x h := by rw [←Finmap.mem_keys,canonical_keys,Finmap.mem_keys];exact m
    rw [Finmap.lookup_eq_none.mpr k];rfl
  | some r =>
    rw [canonical_read _ e,Option.map_some]
    apply congrArg some
    by_cases hit : masked x h i
    · obtain ⟨q,read,one⟩ := hit.2
      cases Option.some.inj (read.symm.trans e)
      funext j
      by_cases test : j = 7
      · subst j
        rw [compress_mark hit,one]
      rw [compress_other test,restoreTag.low _ _ _ _ _ test]
    simp [compress,restoreTag,hit]

theorem canonical_off (m : i ∉ x.all.map Loc.addr) :
    (canonical x h).lookup i = h.lookup i :=
  ((packed x h).keep fun n => m n.1).symm

theorem restoreTag.loc (nd : (x.all.map Loc.addr).Nodup) (m : v ∈ x.all)
    (lk : h.lookup v.addr = some r) (mark : r 7 = optPtr v.shortcut ∨ r 7 = .scalar 1) :
    restoreTag x h v.addr r 7 = optPtr v.shortcut := by
  rw [restoreTag]
  split
  next test =>
    have eq := (List.mem_map.mp test.1).choose_spec
    rw [Function.update_self,List.inj_on_of_nodup_map nd eq.1 m eq.2]
  next test =>
    exact mark.resolve_right fun one => test ⟨List.mem_map_of_mem m,_,lk,one⟩

theorem Raw.canonical (a : Raw x root tab h) : Raw x root tab (GraphRows.canonical x h) := by
  refine ⟨a.nd,(canonical_keys ..).trans a.cover,?_,?_,?_,?_⟩
  · exact (canonical_off (fun e => a.head_free (by simp [Data.bodyIds,Data.ids,e]))).trans a.header
  · intro v mv
    exact (canonical_off (fun e => a.table_off mv (by simp [Data.ids,e]))).trans (a.records _ mv)
  · intro v mv
    obtain ⟨_,lk,eq⟩ := a.pointer _ mv
    exact ⟨_,canonical_read x lk,(restoreTag.low _ _ _ _ _ (by decide)).trans eq⟩
  intro v mv
  obtain ⟨_,lk,eq⟩ := a.cache _ mv
  have nd := a.unique_body
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  exact ⟨_,(canonical_off (fun e => nd.1.1.1.2.2 _ e _ (List.mem_map_of_mem mv) rfl)).trans lk,eq⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.GraphRows
