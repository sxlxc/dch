module

public import DCH.Unified.Merger.MergerReplace.Prefix
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical


namespace Splice

variable {d : Directory} {dir phi : ℕ} {I : Inputs} {loc : LocatorTable}
    {h f g : Rows 10} {side : Bool} {p : Point} {c : Cut} {L : List Point}
    {xs : List Cell} {t : Mem}

/-- Retrieve the tagged cache of the actual occurrence used as a public
locator. The point may have another occurrence on the opposite chain. -/
theorem cache_row (rep : MergerRep d dir I loc phi h) (m : p ∈ I.visible)
    (atp : c.victim = loc.locate p) (data : c.Stored h) :
    ∃ r, h.lookup c.cache = some r ∧ r 0 = .scalar p.1 := by
  obtain ⟨index,x,l,r,ls,rs,idx,_,_,dr,dl,n,rfl⟩ := rep.parts
  obtain ⟨_,_,_,_,_,bands,tr,_⟩ := idx.parts
  obtain ⟨root,core,_,_,_,base,sub⟩ := bands.core
  have inc : Seed.Contains core ((r ∪ (l ∪ x)).insert dir
      (header index ls rs)) := by
    intro i v lk
    have more := under dr (under dl (tr.contains _ _ (sub _ _ lk)))
    have ne : i ≠ dir := fun e => n (e ▸ Finmap.mem_iff.mpr ⟨_,more⟩)
    exact (Finmap.lookup_insert_of_ne _ ne).trans more
  obtain ⟨A,B,out,a,b,load,chg,contained,vis,rfl,free,rfl,_⟩ := base.graph
  rw [← vis] at m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  rw [← table_named vis z mz] at atp
  have pair : ∃ j w tag, a.lookup z.addr = some (locatorRow z.base j w) ∧
      a.lookup j = some (pointRow z.point tag) := by
    obtain ⟨l,r,rfl,dis,x,y⟩ := load.parts
    rcases List.mem_append.mp (contained mz) with m|m
    · obtain ⟨j,w,lk,rd⟩ := x.rows _ m
      exact ⟨j,w,_,under dis lk,under dis rd⟩
    obtain ⟨j,w,lk,rd⟩ := y.rows _ m
    exact ⟨j,w,_,(Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk)).trans lk,
      (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)).trans rd⟩
  obtain ⟨j,w,tag,lk,rd⟩ := pair
  obtain ⟨v,av,eq,_⟩ := chg.2 _ _ lk
  obtain ⟨u,au,same,_⟩ := chg.2 _ _ rd
  have small : Seed.Contains b (b.insert root (CertRefine.directoryRow (head A) (head B) (head out))) :=
    fun i _ m => (Finmap.lookup_insert_of_ne _ (fun (e : i = root) =>
      free (e ▸ Finmap.mem_iff.mpr ⟨_,m⟩))).trans m
  have old := data.victim
  rw [atp,inc _ _ (small _ _ av)] at old
  obtain rfl := Option.some.inj old
  have ptr := data.data
  rw [eq 2 (by decide) (by decide)] at ptr
  have addr : j = c.cache := by simpa [locatorRow] using ptr
  exact ⟨u,addr ▸ inc _ _ (small _ _ au),by rw [same 0 (by decide) (by decide)];simp [pointRow]⟩

theorem Result.stable (rep : MergerRep d dir I loc phi h) (m : p ∈ I.visible)
    (atp : c.victim = loc.locate p) (data : c.Stored h) (a : Result d side L c h f g xs t)
    {q : Point} (mq : q ∈ I.visible) (ne : q ≠ p) :
    ∃ r, (g ∪ c.after h xs).lookup (loc.locate q) = some r ∧ r 0 = .ptr (d.base q) := by
  obtain ⟨v,l,b⟩ := rep.locator_base q mq
  obtain ⟨u,rd,x⟩ := cache_row rep m atp data
  have diff : loc.locate q ≠ c.victim := by
    rw [atp]
    exact fun eq => ne (LocatorTable.injOn rep.valid_loc mq m eq)
  have away : loc.locate q ≠ c.cache := by
    intro e
    rw [e,rd] at l
    obtain rfl := Option.some.inj l
    rw [x] at b
    contradiction
  have skip : loc.locate q ∉ g := fun k => a.fresh _ k (Finmap.mem_of_lookup_eq_some l)
  rw [Finmap.lookup_union_right skip,Cut.after]
  by_cases e : loc.locate q = c.parent
  · rw [e,data.parent] at l
    obtain rfl := Option.some.inj l
    have no : c.field ≠ 0 := by
      intro z
      have hit := data.target
      rw [z,b] at hit
      exact rep.base_disjoint.1 _ (Tie.visible_point mq)
        ((Word.ptr.inj hit).symm ▸ Finmap.mem_of_lookup_eq_some data.victim)
    rw [e]
    exact ⟨_,Finmap.lookup_insert _,(Function.update_of_ne (Ne.symm no) ..).trans b⟩
  rw [Finmap.lookup_insert_of_ne _ e,Finmap.lookup_erase_ne diff,Finmap.lookup_erase_ne away]
  exact ⟨v,l,b⟩

theorem Result.size (data : c.Stored h) (a : Result d side L c h f g xs t) :
    (g ∪ c.after h xs).keys.card + 2 = h.keys.card + 2*L.length := by
  obtain ⟨raw,chain,eq,_⟩ := a.allocation
  have dis : g.Disjoint (c.after h xs) := fun _ m k =>
    a.fresh _ m (Finmap.mem_keys.mp (data.sub _ (Finmap.mem_keys.mpr k)))
  have live : c.victim ∈ h.keys.erase c.cache := Finset.mem_erase.mpr
    ⟨data.distinct,Finmap.mem_of_lookup_eq_some data.victim⟩
  have x := Finset.card_erase_add_one live
  have y := Finset.card_erase_add_one (Finmap.mem_keys.mpr data.live)
  rw [rows_union_card dis,eq,chain.size,data.after_keys]
  omega

end Splice

end DCH.Unified.Merger.MergerReplace
