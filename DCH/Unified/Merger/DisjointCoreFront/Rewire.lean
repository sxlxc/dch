module
public import DCH.Unified.Merger.DisjointCoreFront.Domains
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open TaggedBridgeSearch PointerBridgeSearch
open MergerReplace.Search (atAddr model)
open TieBookWrapper (Split sepKeys)

variable {x : Data} {b : Bool} {r : ℕ} {h z : Heap} {j : Links}

abbrev Index (x : Data) (b : Bool) (j : Links) (h : Heap) :=
  PtrChainTagged h (addr x b) (tags x b) ⟨path x b,j⟩

private theorem cuts_keep (keep : ∀ i q, h.lookup i = some q →
    ∃ u, z.lookup i = some u ∧ u 0 = q 0 ∧ u 1 = q 1 ∧ u 2 = q 2)
    {cs ids} (old : SymbolicCreate.ShortcutCells h h cs ids) :
    SymbolicCreate.ShortcutCells z z cs ids := by
  induction cs generalizing ids with
  | nil => cases ids <;> exact old
  | cons c cs ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨⟨q,l,u,rd,lo,hi,n,⟨a,al,ax,ay,at_⟩,⟨v,vl,vx,vy,vt⟩⟩,tail⟩ := old
      obtain ⟨_,lk,f,g,k⟩ := keep _ _ rd
      obtain ⟨_,la,x₁,y₁,t₁⟩ := keep _ _ al
      obtain ⟨_,lv,x₂,y₂,t₂⟩ := keep _ _ vl
      exact ⟨⟨_,_,_,lk,f.trans lo,g.trans hi,k.trans n,⟨_,la,x₁.trans ax,y₁.trans ay,t₁.trans at_⟩,
        ⟨_,lv,x₂.trans vx,y₂.trans vy,t₂.trans vt⟩⟩,ih tail⟩

private theorem first_three (g : Graph x r h) (live : Index x b j z)
    (same : ∀ i ∉ nodes x b, z.lookup i = h.lookup i) :
    ∀ i q, h.lookup i = some q →
    ∃ u, z.lookup i = some u ∧ u 0 = q 0 ∧ u 1 = q 1 ∧ u 2 = q 2 := by
  intro i q rd
  by_cases m : i ∈ nodes x b
  · obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp m
    have e : addr x b k = (nodes x b)[k] := by simp [addr,atAddr,hk]
    have lt : k < (path x b).length := by rwa [path_length]
    rw [← e] at rd
    obtain rfl := Option.some.inj (rd.symm.trans ((g.lanes b).tagged.nodeRow k lt))
    rw [← e]
    refine ⟨_,live.nodeRow k lt,?_⟩
    simp +decide [taggedRow,ptrRow,addr,nodes,tags,path]
  exact ⟨_,(same i m).trans rd,rfl,rfl,rfl⟩

private theorem move_lane (g : Graph x r h) (live : Index x b j z)
    (same : ∀ i ∉ nodes x b, z.lookup i = h.lookup i)
    (keep : Preserved x b r h z) (d : Bool) : Lane (rewire x b j) z d := by
  have old := g.lanes d
  refine ⟨?_,?_,?_,old.chain.1,cuts_keep (first_three g live same) old.chain.2⟩
  · intro i hi
    obtain ⟨side,base,lk,p,q,hull,rd⟩ := old.cells i hi
    obtain ⟨one,two⟩ := keep.loc _ (inAll (List.getElem_mem (l:=x.lane d) hi))
    exact ⟨side,base,two.trans lk,p,q,hull,one.trans rd⟩
  · change Index x d (Function.update x.jump b j d) z
    by_cases eq : d = b
    · subst d
      rw [Function.update_self]
      exact live
    rw [Function.update_of_ne eq]
    exact ⟨old.tagged.toLayout,fun i hi =>
      (keep.other d eq _ (node_mem hi)).trans (old.tagged.nodeRow i hi)⟩
  · intro i hi
    obtain ⟨a,c,rd⟩ := old.cut i hi
    have same_ := keep.cut d _ (List.getElem_mem hi)
    exact ⟨(same_ _ (by simp [Cut.ids])).trans a,(same_ _ (by simp [Cut.ids])).trans c,
      (same_ _ List.mem_cons_self).trans rd⟩

/-- Any directed bypass map is compatible with the same archive, locators,
owners, header, external frame and destructor partition. -/
theorem rewire_graph (g : Graph x r h) (ok : Layout (addr x b) (path x b) j) :
    ∃ z : Heap, z.keys = h.keys ∧ Graph (rewire x b j) r z ∧
      ∀ i ∉ nodes x b, z.lookup i = h.lookup i := by
  have head : front (nodes x b) = cursor (addr x b) (path x b).length 0 := by
    rw [path_length,addr]
    cases nodes x b <;> rfl
  have focus := focus_search g b
  unfold nodes at head
  rw [head] at focus
  have old : Index x b (x.jump b) h := (g.lanes b).tagged
  obtain ⟨z,keys,part,live,same⟩ := replace_search focus old ok
  change ∀ i ∉ chainKeys (addr x b) (path x b).length, z.lookup i = h.lookup i at same
  rw [path_length,addr,chainKeys_list] at same
  simp only [List.mem_toFinset] at same
  have keep := preserved g same
  refine ⟨z,keys,⟨keep.root.trans g.header,move_lane g live same keep,
    fun d => keep.resident j (g.resident d),g.unique,keys.trans g.cover,part,g.hull,
    g.simple,g.incident,g.shortcut,?_⟩,same⟩
  intro i q lk f a ptr
  rw [keys]
  by_cases m : i ∈ nodes x b
  · obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp m
    have e : addr x b k = (nodes x b)[k] := by simp [addr,atAddr,hk]
    have lt : k < (path x b).length := by rwa [path_length]
    rw [← e] at lk
    have tag (l) (hl : l < (path x b).length) :
        tags x b l = .nil ∨ ∃ i ∈ h.keys, tags x b l = .ptr i := by
      have len : l < (x.lane b).length := by simpa [path,model] using hl
      obtain ⟨_,_,_,_,_,_,rd⟩ := (g.lanes b).cells l len
      exact .inr ⟨_,Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd),
        by simp [tags,atAddr,len]⟩
    apply Or.inl
    rcases Finset.mem_union.mp (live.closed_ptrs tag lt lk f a ptr) with hit|hit
    · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hit
      exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some
        (old.nodeRow l (Finset.mem_range.mp hl)))
    exact hit
  exact g.targets i q ((same i m).symm.trans lk) f a ptr

end DCH.Unified.Merger.DisjointCoreFront
