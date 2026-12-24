module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphLane
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphChain
import Mathlib.Tactic

/-! Assemble a full graph from the two updated lanes, two resident archives and their exact key inventory. -/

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

structure Pieces (x : Data) (h : Heap) : Prop where
  lanes : ∀ b, Lane x h b
  resident : ∀ b, Resident x h b
  unique : x.bodyIds.Nodup
  cover : h.keys = x.bodyIds.toFinset
  hull : x.hull ⊆ x.all
  simple : (x.hull.map Loc.addr).Nodup
  free : ∀ v ∈ x.all, v.incident = none
  shortcut : ∀ v ∈ x.all, ∀ i ∈ v.shortcut, i ∈ (x.cuts v.side).map Cut.addr

variable {tab : IncidentTable} {a : ℕ} {j : Fin 10}

theorem Pieces.target (p : Pieces x h) (idx : x.SiteIndex) (hits : HitIndex x tab)
    (partners : ∀ z ∈ x.both, ∀ o ∈ z.owner, Bridge.OwnerAt x z o)
    (lk : h.lookup i = some r) (ptr : r j = .ptr a) :
    a ∈ h.keys ∨ ∃ v ∈ x.all, i = v.addr ∧ j = 0 ∧ v.base = some a := by
  have m := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  rw [p.cover,List.mem_toFinset] at m ⊢
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.mem_append] at m
  have side {v : Loc} (n : v ∈ x.all) : ∃ d, v ∈ x.lane d :=
    (List.mem_append.mp n).elim (fun l => ⟨false,l⟩) (fun r => ⟨true,r⟩)
  rcases m with (((m|m)|m)|m)|m
  · obtain ⟨v,n,rfl⟩ := List.mem_map.mp m
    obtain ⟨d,md⟩ := side n
    exact (loc (p.lanes d) md p.hull (p.free _ n) (p.shortcut _ n) lk ptr).imp_right
      (fun hit => ⟨v,n,rfl,hit⟩)
  · obtain ⟨v,n,rfl⟩ := List.mem_map.mp m
    obtain ⟨d,md⟩ := side n
    exact .inl (cache (p.lanes d) md lk ptr)
  · obtain ⟨v,n,rfl⟩ := List.mem_map.mp m
    obtain ⟨d,md⟩ := side n
    exact .inl (node_target (p.lanes d) md lk ptr)
  · obtain ⟨c,n,e⟩ := List.mem_flatMap.mp m
    exact .inl (cut_target p.lanes hits n e lk ptr)
  obtain ⟨z,n,e⟩ := List.mem_flatMap.mp m
  exact .inl (archive_refs p.resident idx partners p.hull n e lk ptr)

theorem Pieces.assemble (p : Pieces x h) (idx : x.SiteIndex) (hits : HitIndex x tab)
    (partners : ∀ z ∈ x.both, ∀ o ∈ z.owner, Bridge.OwnerAt x z o) :
    Assembled x h := by
  refine ⟨p.lanes,p.resident,p.unique,p.cover,
    Reown.partition (Inventory.from_keys p.cover p.unique) p.lanes (store p.resident),
    p.hull,p.simple,?_,p.shortcut,fun _ _ lk _ _ ptr => p.target idx hits partners lk ptr,?_⟩
  · intro v m i hit
    rw [p.free v m] at hit
    contradiction
  intro j a ptr
  rw [p.cover,List.mem_toFinset]
  exact heads p.hull j _ ptr

end GraphRows
end DCH.Unified.Merger.PhysMergerFinal.Finish
