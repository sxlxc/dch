module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphAssembly
import Mathlib.Tactic

/-! The resident storage invariant alone establishes closure of the owner pointers in a graph. -/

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

variable {a : ℕ} {j : Fin 10}
open Log (siteIds siteAddrs)

theorem owner_ref {o : OwnerRec} (m : z ∈ x.both)
    (live : o.left ∈ x.all ∧ o.right ∈ x.all ∧ o.leftSrc ∈ x.all ∧ o.rightSrc ∈ x.all)
    (i) : Ref x (ownerRow o z.addr false i) := by
  obtain ⟨l,r,p,q⟩ := live
  intro a ptr
  fin_cases i <;> simp [ownerRow,TieBookWrapper.bit] at ptr
  · exact ptr ▸ (refs l).2.2
  · exact ptr ▸ (refs r).2.2
  · exact ptr ▸ (refs p).2.2
  · exact ptr ▸ (refs q).2.2
  exact ptr ▸ Log.siteAddr m

theorem resident_refs (res : ∀ d, Resident x h d) (idx : x.SiteIndex)
    (m : z ∈ x.both) (n : i ∈ z.ids) (lk : h.lookup i = some r) (ptr : r j = .ptr a) :
    a ∈ x.bodyIds := by
  have via {q : Row} (rd : h.lookup i = some q) (p : Ref x (q j)) : a ∈ x.bodyIds :=
    p _ ((Option.some.inj (rd.symm.trans lk)).symm ▸ ptr)
  obtain ⟨d,mem⟩ := Log.group m
  have old := mem
  obtain ⟨num,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  let z := (x.archive d)[num]
  obtain ⟨hd,lo,right,_,owner⟩ := (res d).rows num hi
  simp [SiteData.ids] at n
  rcases n with rfl|rfl|rfl|⟨l,e,rfl⟩|⟨l,e,rfl⟩|⟨o,e,rfl⟩|n
  · exact via hd (header (res d) old (ref_prev (siteAddrs x d) _)
      (ref_next (siteAddrs x d) _) _)
  · exact via lo.2.1 (Log.boundPtr lo (fun l e =>
      siteIds m (by change z.lo.line = some l at e;unfold z at e;simp [SiteData.ids,e])) _)
  · exact via right.2.1 (Log.boundPtr right (fun l e =>
      siteIds m (by change z.hi.line = some l at e;unfold z at e;simp [SiteData.ids,e])) _)
  · obtain ⟨p,q,rd,u,w⟩ := lo.2.2 _ e
    exact via rd (Log.linePtr p q u w _)
  · obtain ⟨p,q,rd,u,w⟩ := right.2.2 _ e
    exact via rd (Log.linePtr p q u w _)
  · exact via (owner _ e).1 (owner_ref m (owner _ e).2 _)
  exact stored_ref idx (res d) old n lk ptr

variable {tab : IncidentTable} {a : ℕ} {j : Fin 10}

theorem Pieces.resident_target (p : Pieces x h) (idx : x.SiteIndex) (hits : HitIndex x tab)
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
  exact .inl (resident_refs p.resident idx n e lk ptr)

theorem Pieces.of_resident (p : Pieces x h) (idx : x.SiteIndex) (hits : HitIndex x tab) :
    Assembled x h := by
  refine ⟨p.lanes,p.resident,p.unique,p.cover,
    Reown.partition (Inventory.from_keys p.cover p.unique) p.lanes (store p.resident),
    p.hull,p.simple,?_,p.shortcut,fun _ _ lk _ _ ptr => p.resident_target idx hits lk ptr,?_⟩
  · intro v m i hit
    rw [p.free v m] at hit
    contradiction
  intro j a ptr
  rw [p.cover,List.mem_toFinset]
  exact heads p.hull j _ ptr

end GraphRows
end DCH.Unified.Merger.PhysMergerFinal.Finish
