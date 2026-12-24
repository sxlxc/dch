module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphProjection
import Mathlib.Tactic

/-! The incident-table pointers and rewritten cache rows realize placement before the overlay. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp
open TieBookWrapper (Heap Row Split emptySep)
open DisjointCoreCreate
open SymbolicCreate (HeapSub)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace GraphRows
variable {x : Data} {root : ℕ} {h g k : Heap} {i : ℕ} {b d : Bool}
  {z : SiteData} {s : List SiteData} {r : Row} {ns : List ℕ}

open SpineCore
variable {tab : IncidentTable} {j : Fin 10} {v : Loc}

namespace Raw
variable (a : Raw x root tab h)
include a

theorem placement : Placement (base x root h) (placed x root tab h) x.all.toFinset tab := by
  constructor
  · rw [placed,mapped_keys,base_keys,Data.liveIds,List.toFinset_append,incidentIds]
    ext i; simp [List.mem_map]
  · intro v m
    rw [← Finmap.mem_keys,base_keys,List.mem_toFinset]
    exact a.table_off (List.mem_toFinset.mp m)
  · intro v m w n e
    exact List.inj_on_of_nodup_map (List.nodup_append.mp a.nd).2.1
      (List.mem_toFinset.mp m) (List.mem_toFinset.mp n) e
  · intro v m
    have n := List.mem_toFinset.mp m
    have off : (tab v).addr ∉ Extract.area x :=
      fun l => a.table_off n (List.mem_cons_of_mem _ (area_body l))
    rw [a.read (a.records _ n),rewind_off off]
  · intro v m r lk
    have n := List.mem_toFinset.mp m
    obtain ⟨q,l,ptr⟩ := a.pointer _ n
    have loc : v.addr ∈ x.all.map Loc.addr := List.mem_map_of_mem n
    have mem : v.addr ∈ x.bodyIds := by
      simp only [Data.bodyIds,Data.ids,List.tail_cons,List.mem_append]; tauto
    have ne : v.addr ≠ root := fun e => a.head_free (e ▸ mem)
    have off := rewind_off (address_off a.unique_body n) q
    rw [base,body,Finmap.lookup_insert_of_ne _ ne,mapped_read _ mem l,stripped,ite_eq_left loc,off] at lk
    obtain rfl := (Option.some.inj lk).symm
    rw [a.read l,off,pinned]
    simp [←ptr]
  · intro v m
    obtain ⟨q,l,eq⟩ := a.cache _ (List.mem_toFinset.mp m)
    rw [a.read l,eq]
  · intro i m other
    rw [←Finmap.mem_keys,base_keys,List.mem_toFinset] at m
    rcases List.mem_cons.mp m with rfl|m
    · have neg : i ∉ Extract.area x := fun n => a.head_free (area_body n)
      rw [a.read a.header,rewind_off neg,base]
      simp
    have ne : i ≠ root := fun e => a.head_free (e ▸ m)
    rw [base,Finmap.lookup_insert_of_ne _ ne]
    exact a.off m fun v n => (other _ (List.mem_toFinset.mpr n)).1

end Raw
end GraphRows
end DCH.Unified.Merger.PhysMergerFinal.Finish
