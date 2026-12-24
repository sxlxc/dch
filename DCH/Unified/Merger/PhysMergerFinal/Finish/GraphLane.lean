module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphReferences
public import DCH.Unified.Merger.DisjointCore.HitIndex
import Mathlib.Tactic

/-! Reference closure of post-edit lane, shortcut, cut-hit, cache and header records. -/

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

variable {a : ℕ} {j : Fin 10} {v : Loc} {tab : IncidentTable}

theorem cut_ids (x : Data) (b : Bool) : (x.cuts b).map Cut.addr ⊆ x.bodyIds := by
  intro i m
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
  have both : c ∈ x.cuts false ++ x.cuts true := by cases b <;> simp [mc]
  exact Log.cutRef both List.mem_cons_self

theorem heads (inc : x.hull ⊆ x.all) (j : Fin 10) : Ref x (headerRow x j) := by
  have l (b : Bool) := ref_head (addresses (x:=x) (out:=x.lane b) (fun _ m => inAll m))
  fin_cases j
  · exact l false
  · exact l true
  · exact ref_head (nodes x false)
  · exact ref_head (nodes x true)
  · exact ref_head (Log.siteAddrs x false)
  · exact ref_head (Log.siteAddrs x true)
  · exact ref_head (cut_ids x false)
  · exact ref_head (cut_ids x true)
  · exact ref_head (addresses inc)
  exact fun _ h => Word.noConfusion h

theorem loc (lane : Lane x h b) (m : v ∈ x.lane b)
    (inc : x.hull ⊆ x.all) (free : v.incident = none)
    (cut : ∀ i ∈ v.shortcut, i ∈ (x.cuts v.side).map Cut.addr)
    (lk : h.lookup v.addr = some r) (ptr : r j = .ptr a) :
    a ∈ x.bodyIds ∨ j = 0 ∧ v.base = some a := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨_,_,_,p,q,links,rd⟩ := lane.cells i hi
  have hv := inAll m
  have both : Ref x p ∧ Ref x q := by
    dsimp only [Data.hullLinks] at links
    split at links <;> obtain ⟨rfl,rfl⟩ := links
    · exact ⟨ref_prev (addresses inc) _,ref_next (addresses inc) _⟩
    simp [Ref]
  have sub := addresses (x:=x) (out:=x.lane b) (fun _ m => inAll m)
  obtain rfl := Option.some.inj (lk.symm.trans rd)
  fin_cases j <;> simp [locRow,free,optPtr,TieBookWrapper.bit] at ptr
  · exact .inr ⟨rfl,opt_eq ptr⟩
  · exact .inl (ref_next sub _ _ ptr)
  · exact .inl (ptr ▸ (refs hv).2.1)
  · exact .inl (ref_prev sub _ _ ptr)
  · exact .inl (ptr ▸ (refs hv).2.2)
  · exact .inl (cut_ids x _ (cut _ (opt_eq ptr)))
  · exact .inl (both.1 _ ptr)
  exact .inl (both.2 _ ptr)

theorem cache (lane : Lane x h b) (m : v ∈ x.lane b)
    (lk : h.lookup v.cache = some r) (ptr : r j = .ptr a) : a ∈ x.bodyIds := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain rfl := Option.some.inj (lk.symm.trans (lane.cells i hi).2.2.1)
  fin_cases j <;> simp [cacheRow,TieBookWrapper.bit] at ptr
  exact ptr ▸ (refs (inAll m)).1

theorem cut_hit (hits : HitIndex x tab) {c : Cut} (m : c ∈ x.cuts b)
    (k : Fin 4) (p : optPtr (c.hitSites k) = .ptr a) : a ∈ x.bodyIds := by
  have read : a ∈ c.hitSites.read := List.mem_filterMap.mpr
    ⟨_,List.mem_ofFn.mpr ⟨_,rfl⟩,opt_eq p⟩
  obtain ⟨z,mz,rfl,_⟩ := mem_hitList.mp ((hits.shortcut _ _ m).mem_iff.mp read)
  exact Log.siteAddr (Log.both mz)

theorem cut_target (lanes : ∀ b, Lane x h b) (hits : HitIndex x tab)
    {c : Cut} (m : c ∈ x.cuts false ++ x.cuts true)
    (n : i ∈ c.ids) (lk : h.lookup i = some r) (ptr : r j = .ptr a) : a ∈ x.bodyIds := by
  obtain ⟨d,mc⟩ : ∃ d, c ∈ x.cuts d := (List.mem_append.mp m).elim
    (fun m => ⟨false,m⟩) (fun m => ⟨true,m⟩)
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp mc
  obtain ⟨l,r',cell⟩ := (lanes d).cut k hk
  simp only [Cut.ids,List.mem_cons,List.not_mem_nil,or_false] at n
  rcases n with rfl|rfl|rfl
  · obtain rfl := Option.some.inj (lk.symm.trans cell)
    fin_cases j <;> simp [cutRow] at ptr
    · exact ptr ▸ Log.cutRef m (by simp [Cut.ids])
    · exact ptr ▸ Log.cutRef m (by simp [Cut.ids])
    · exact ref_next (cut_ids _ d) _ _ ptr
    · exact cut_hit hits mc 0 ptr
    · exact cut_hit hits mc 1 ptr
    · exact cut_hit hits mc 2 ptr
    · exact cut_hit hits mc 3 ptr
    exact ref_prev (cut_ids _ d) _ _ ptr
  · cases Option.some.inj (lk.symm.trans l)
    exact (Cut.no_ptr ptr).elim
  cases Option.some.inj (lk.symm.trans r')
  exact (Cut.no_ptr ptr).elim

end GraphRows
end DCH.Unified.Merger.PhysMergerFinal.Finish
