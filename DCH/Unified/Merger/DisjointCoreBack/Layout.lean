module
public import DCH.Unified.Merger.DisjointCoreBack.Patch
public import DCH.Unified.Merger.DisjointCoreBack.Labels
public import DCH.Unified.Merger.DisjointCore.UnlinkCut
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

open DisjointCoreCreate DisjointCoreFront
open SymbolicCreate (HeapSub)

def internals (x : Data) := x.all.map Loc.cache ++ x.all.map Loc.node ++
  (x.cuts false ++ x.cuts true).flatMap Cut.ids ++ x.both.flatMap SiteData.ids

structure Skeleton (x : Data) (z : Hull.Window) (v : TieBookWrapper.Data) (ps : List Point)
    (h : Heap) : Prop where
  inv : Inventory (h.erase z.root) x.bodyIds
  separate : z.root ∉ (z.edges v ps).map Prod.fst
  range : ∀ e ∈ z.edges v ps, e.1 ∈ x.all.map Loc.addr ∧ e.2 ∈ x.all.map Loc.addr
  head : z.head = headerRow x 8
  header : ∀ j, j ≠ 8 → Hull.Field h z.root j (headerRow x j)
  cells : ∀ b i (hi : i < (x.lane b).length),
    let a := (x.lane b)[i]
    let ids := (x.lane b).map Loc.addr
    a.side = b ∧ (a.base = none ↔ a.virtual = true) ∧ h.lookup a.cache = some (cacheRow a) ∧
    ∃ l r, x.hullLinks a l r ∧ Hull.Draft z v ps h a.addr (locRow a (prev ids i) (next ids i) l r)
  cuts : ∀ b, Cuts.linked h (x.cuts b) ∧ Cuts.Definitions h (x.cuts b)
  cutSites : ∀ b, ∀ c ∈ x.cuts b, ∀ k, ∀ i ∈ c.hitSites k, ∃ s ∈ x.archive (!b), i = s.addr
  sites : Log.Files x h
  hull : x.hull ⊆ x.all
  simple : (x.hull.map Loc.addr).Nodup
  stamps : Stamps x
  marks : Marks x

structure Layout (x : Data) (z : Hull.Window) (v : TieBookWrapper.Data) (ps : List Point)
    (h : Heap) : Prop extends Skeleton x z v ps h where
  tracks : Tracks x x.jump h

variable {x : Data} {h : Heap} {z : Hull.Window} {v : TieBookWrapper.Data} {ps : List Point}

theorem Layout.unique (a : Layout x z v ps h) : (x.all.map Loc.addr).Nodup := by
  have nd := a.inv.simple
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  exact nd.1.1.1.1

theorem Layout.incident (a : Layout x z v ps h) (w) (m : w ∈ x.all) (i) (n : i ∈ w.incident) :
    IncidentAt x w i := a.stamps.incident a.sites a.unique m n

theorem Layout.shortcut (a : Layout x z v ps h) (w) (m : w ∈ x.all) (i) (n : i ∈ w.shortcut) :
    i ∈ (x.cuts w.side).map Cut.addr := by
  apply a.marks.shortcut_of_all _ m n
  intro b t k
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp k
  exact (a.cells b j hj).1

theorem Layout.keep (a : Layout x z v ps h) (i : ℕ) (m : i ∈ internals x) :
    (z.body v ps h).lookup i = h.lookup i := by
  have eq : x.bodyIds = x.all.map Loc.addr ++ internals x := by
    simp [Data.bodyIds,Data.ids,internals]
  have fresh : z.root ∉ x.bodyIds := by
    rw [← List.mem_toFinset,← a.inv.keys,Finmap.keys_erase];simp
  have nd := a.inv.simple
  rw [eq,List.nodup_append] at nd
  have n : i ∉ x.all.map Loc.addr := fun k => nd.2.2 _ k _ m rfl
  apply Hull.unaffected
  refine ⟨fun e => fresh (by rw [eq,← e];exact List.mem_append_right _ m),?_⟩
  intro e k
  exact ⟨fun u => n (u.symm ▸ (a.range e k).1),fun u => n (u.symm ▸ (a.range e k).2)⟩

theorem Layout.files (a : Layout x z v ps h) : Log.Files x (z.body v ps h) := by
  have e (i) (m : i ∈ x.both.flatMap SiteData.ids) := a.keep i (List.mem_append_right _ m)
  constructor
  · intro d
    obtain ⟨k,st,sub⟩ := a.sites.stack d
    refine ⟨_,st,?_⟩
    intro i r lk
    have m := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
    rw [st.inv.keys,List.mem_toFinset] at m
    obtain ⟨s,n,u⟩ := List.mem_flatMap.mp m
    rw [e i (List.mem_flatMap.mpr ⟨_,Log.both n,u⟩)]
    exact sub _ _ lk
  exact fun _ _ m => (a.sites.facts _ _ m).move (fun i s => e i (Log.member (Log.both m) s))

theorem Layout.lanes (a : Layout x z v ps h) (ok : Hull.Ready z v ps h) (b : Bool) :
    Lane x (z.body v ps h) b := by
  have cache (w) (m : w ∈ x.lane b) : (z.body v ps h).lookup w.cache = some (cacheRow w) := by
    rw [a.keep _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem (inAll m)))))]
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    exact (a.cells b i hi).2.2.1
  have t := a.tracks.move (g:=z.body v ps h) (by
    intro d i m
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
    exact a.keep _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (inAll mw))))))
  have keep (c) (m : c ∈ x.cuts b) (i) (n : i ∈ c.ids) := a.keep i
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,Cut.both m,n⟩)))
  have pts : Cuts.Definitions (z.body v ps h) (x.cuts b) := by
    intro c m
    obtain ⟨l,r⟩ := (a.cuts b).2 c m
    exact ⟨(keep c m _ (by simp [Cut.ids])).trans l,(keep c m _ (by simp [Cut.ids])).trans r⟩
  have l := (a.cuts b).1.move (f:=z.body v ps h) (fun c m => keep c m _ List.mem_cons_self)
  refine ⟨?_,t.lane b,?_,l.chain (fun _ _ => id) ?_⟩
  · intro i hi
    obtain ⟨side,base,_,u,w,links,rd⟩ := a.cells b i hi
    exact ⟨side,base,cache _ (List.getElem_mem hi),u,w,links,rd.get ok⟩
  · intro i hi
    obtain ⟨p,q⟩ := pts _ (List.getElem_mem hi)
    exact ⟨p,q,l.atIndex i hi⟩
  intro c m
  exact ⟨Cut.tagged (pts c m).1,Cut.tagged (pts c m).2⟩

end DCH.Unified.Merger.DisjointCoreBack
