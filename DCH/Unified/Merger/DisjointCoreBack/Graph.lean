module
public import DCH.Unified.Merger.DisjointCoreBack.Layout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreCreate

variable {x : Data} {h : Heap} {z : Hull.Window} {v : TieBookWrapper.Data} {ps : List Point}
  {b : Bool} {i u : ℕ} {r : Row} {j : Fin 10}

theorem cutRefs (x : Data) (b : Bool) : (x.cuts b).map Cut.addr ⊆ x.bodyIds := by
  intro i m
  apply List.mem_append_left
  apply List.mem_append_right
  apply (Cut.addr_sub _).subset
  rw [List.map_append]
  cases b
  · exact List.mem_append_left _ m
  exact List.mem_append_right _ m

theorem Layout.heads (a : Layout x z v ps h) (k : Fin 10) : Ref x (headerRow x k) := by
  have l (b : Bool) := ref_head (addresses (x:=x) (out:=x.lane b) (fun _ m => inAll m))
  fin_cases k
  · exact l false
  · exact l true
  · exact ref_head (nodes x false)
  · exact ref_head (nodes x true)
  · exact ref_head (Log.siteAddrs x false)
  · exact ref_head (Log.siteAddrs x true)
  · exact ref_head (cutRefs x false)
  · exact ref_head (cutRefs x true)
  · exact ref_head (addresses a.hull)
  simp [Ref,DisjointCore.headerRow]

theorem Layout.target (a : Layout x z v ps h) {g : Heap} (lane : Lane x g b)
    {w : Loc} (m : w ∈ x.lane b) (lk : g.lookup w.addr = some r) (ptr : r j = .ptr u) :
    u ∈ x.bodyIds ∨ j = 0 ∧ w.base = some u := by
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨_,_,_,p,q,links,rd⟩ := lane.cells k hk
  have both : Ref x p ∧ Ref x q := by
    dsimp only [Data.hullLinks] at links
    split at links <;> obtain ⟨rfl,rfl⟩ := links
    · exact ⟨ref_prev (addresses a.hull) _,ref_next (addresses a.hull) _⟩
    simp [Ref]
  have sub := addresses (x:=x) (out:=x.lane b) (fun _ m => inAll m)
  obtain rfl := Option.some.inj (lk.symm.trans rd)
  have hv := inAll m
  fin_cases j <;> simp [locRow,TieBookWrapper.bit] at ptr
  · exact .inr ⟨rfl,opt_eq ptr⟩
  · exact .inl (ref_next sub _ _ ptr)
  · exact .inl (ptr ▸ (refs hv).2.1)
  · exact .inl (ref_prev sub _ _ ptr)
  · exact .inl (ptr ▸ (refs hv).2.2)
  · obtain ⟨_,n,rfl,_⟩ := a.incident _ hv _ (opt_eq ptr)
    exact .inl (Log.siteAddr n)
  · exact .inl (cutRefs x _ (a.shortcut _ hv _ (opt_eq ptr)))
  · exact .inl (both.1 _ ptr)
  exact .inl (both.2 _ ptr)

theorem Layout.cut_target (a : Layout x z v ps h) {g : Heap} (lane : Lane x g b) (m : i ∈ (x.cuts b).flatMap Cut.ids)
    (lk : g.lookup i = some r) (ptr : r j = .ptr u) : u ∈ x.bodyIds := by
  obtain ⟨c,n,e⟩ := List.mem_flatMap.mp m
  have owned : ∀ i ∈ c.ids, i ∈ x.bodyIds := fun _ p =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,Cut.both n,p⟩))
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp n
  obtain ⟨l,q,rd⟩ := lane.cut k hk
  simp only [Cut.ids,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl
  case inr.inl => cases lk.symm.trans l;exact (Cut.no_ptr ptr).elim
  case inr.inr => cases lk.symm.trans q;exact (Cut.no_ptr ptr).elim
  obtain rfl := Option.some.inj (lk.symm.trans rd)
  fin_cases j <;> simp [cutRow] at ptr
  · exact ptr ▸ owned _ (by simp [Cut.ids])
  · exact ptr ▸ owned _ (by simp [Cut.ids])
  · exact ref_next (cutRefs x b) _ _ ptr
  all_goals try exact ref_prev (cutRefs x b) _ _ ptr
  all_goals
    obtain ⟨s,ms,rfl⟩ := a.cutSites b _ n _ u (opt_eq ptr)
    exact Log.siteAddr (Log.both ms)

theorem Layout.assemble (a : Layout x z v ps h) (ok : Hull.Ready z v ps h) :
    Assembled x (z.body v ps h) := by
  have inv := a.inv.same (g:=z.body v ps h) (by
    rw [Hull.Window.body,Finmap.keys_erase,Hull.Window.heap,updField_keys,Hull.domain,Finmap.keys_erase])
  have mem {i} (m : i ∈ x.bodyIds) := inv.keys.symm ▸ List.mem_toFinset.mpr m
  have l := a.lanes ok
  refine ⟨l,a.files.resident a.hull,inv.simple,inv.keys,Reown.partition inv l a.files.sites,
    a.hull,a.simple,a.incident,a.shortcut,?_,fun j _ p => mem (a.heads j _ p)⟩
  intro i r lk j u ptr
  have hit := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  rw [inv.keys,List.mem_toFinset] at hit
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.mem_append,List.flatMap_append] at hit
  have side (w : Loc) (m : w ∈ x.all) : ∃ b, w ∈ x.lane b :=
    (List.mem_append.mp m).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  rcases hit with (((m|m)|m)|(m|m))|m
  · obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
    obtain ⟨d,n⟩ := side w mw
    exact (a.target (l d) n lk ptr).imp mem (fun e => ⟨w,mw,rfl,e⟩)
  · obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
    obtain ⟨d,n⟩ := side w mw
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp n
    obtain rfl := Option.some.inj (lk.symm.trans ((l d).cells k hk).2.2.1)
    fin_cases j <;> simp [cacheRow,TieBookWrapper.bit] at ptr
    exact .inl (mem (ptr ▸ (refs (inAll n)).1))
  · obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
    obtain ⟨d,n⟩ := side w mw
    exact .inl (mem (node_target (l d) n lk ptr))
  · exact .inl (mem (a.cut_target (l false) m lk ptr))
  · exact .inl (mem (a.cut_target (l true) m lk ptr))
  obtain ⟨s,n,k⟩ := List.mem_flatMap.mp m
  exact .inl (mem (Log.targets a.files a.hull n k lk ptr))

theorem Layout.graph (a : Layout x z v ps h) (ok : Hull.Ready z v ps h) :
    Graph x z.root (z.heap v ps h) := by
  rw [Hull.mount ok a.head a.header a.separate]
  exact (a.assemble ok).mount (by simp [Hull.Window.body])

end DCH.Unified.Merger.DisjointCoreBack
