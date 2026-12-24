module
public import DCH.Unified.Merger.SpineFront.Decision
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)

open ArchivePath

def cutKeys (x : Data) := (x.cuts false ++ x.cuts true).flatMap Cut.ids

include post
theorem PostSlab.keep (i : ℕ) (m : i ∈ laneIds x ++ cutKeys x) :
    ext.lookup i = h.lookup i := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨_,log,div⟩ := post.detached
  obtain ⟨off,nd⟩ := List.nodup_cons.mp live.graph.unique
  have dis := (List.nodup_append.mp nd).2.2
  refine (div.away _ ?_).trans (log.same _ (fun e => off (List.mem_append_left _ (e ▸ m))) ?_)
  · intro hit
    obtain ⟨z,mz,n⟩ := List.mem_flatMap.mp hit
    exact dis _ m _ (List.mem_flatMap.mpr ⟨z,(post.plain z mz).1,n⟩) rfl
  rw [both_eq]
  intro hit
  obtain ⟨z,mz,e⟩ := List.mem_map.mp hit
  exact dis _ m _ (List.mem_flatMap.mpr ⟨z,mz,by simp [SiteData.ids]⟩) e.symm

theorem PostSlab.cache {v : Loc} (mv : v ∈ x.all) :
    (∃ row, ext.lookup v.addr = some row ∧ row 2 = .ptr v.cache) ∧
    ∃ row, ext.lookup v.cache = some row ∧ row 6 = .ptr v.addr := by
  obtain ⟨_,_,_,live,ov⟩ := post.input
  obtain ⟨_,lk,e,_⟩ := (viewed live ov mv).1
  obtain ⟨_,rd,eq⟩ := ov.rows _ _ (live.placed.cache _ (List.mem_toFinset.mpr mv))
  refine ⟨⟨_,(post.keep _ (List.mem_append_left _ (TaggedLane.loc_key mv))).trans lk,e⟩,
    _,(post.exterior.cache v mv).trans rd,?_⟩
  exact (eq 6).resolve_right (by rintro ⟨_,bad,_⟩;contradiction)

theorem PostSlab.definitions {d : Bool} {c : Cut} (mc : c ∈ x.cuts d) :
    Definitions ext c ∧ ∃ row, ext.lookup c.addr = some row ∧
      row 0 = .ptr c.left.cache ∧ row 1 = .ptr c.right.cache := by
  obtain ⟨base,g,tab,live,ov⟩ := post.input
  have key (i) (m : i ∈ c.ids) : i ∈ cutKeys x :=
    List.mem_flatMap.mpr ⟨_,Cut.both mc,m⟩
  have point {v : Loc} (m : v.cache ∈ c.ids) (rd : g.lookup v.cache = some (cutPointRow v.point)) :
      ext.lookup v.cache = some (cutPointRow v.point) := by
    obtain ⟨_,lk,fields⟩ := ov.rows _ _ rd
    rw [post.keep _ (List.mem_append_right _ (key _ m)),lk]
    apply congrArg some
    funext j
    rcases fields j with e|⟨_,_,_,q,n,addr,_⟩
    · exact e
    have conflict (b : Bool) (mode : SpineCore.Phase)
        (hit : q ∈ (jobs x b mode).map mode.patch) : False := by
      obtain ⟨e,y,rfl⟩ := List.mem_map.mp hit
      cases mode with
      | lane =>
        obtain ⟨w,mw,rfl⟩ := List.mem_map.mp y
        change w.cache = v.cache at addr
        exact live.graph.cut_disjoint mc (inAll mw) (addr.symm ▸ m)
      | site =>
        obtain ⟨z,mz,rfl⟩ := List.mem_map.mp y
        have mb : z ∈ x.both := by cases b <;> simp [Data.both,mz]
        exact (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).2.2 _
          (List.mem_append_right _ (key _ m)) _ (List.mem_flatMap.mpr ⟨z,mb,by
            cases e : z.owner <;> simp [Phase.patch,siteEntry,SiteData.ids,e]⟩) addr.symm
      | cut =>
        obtain ⟨z,mz,rfl⟩ := List.mem_map.mp y
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mz
        have rr := live.cut_keep (List.mem_flatMap.mpr ⟨_,Cut.both (List.getElem_mem hi),List.mem_cons_self⟩)
          ((live.graph.lanes b).cut _ hi).2.2
        change (x.cuts b)[i].addr = v.cache at addr
        rw [addr] at rr
        exact Cut.no_ptr (j:=0) (a:=(x.cuts b)[i].left.cache)
          (congrFun (Option.some.inj (rd.symm.trans rr)) 0)
    simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at n
    rcases n with n|n|n|n|n|n <;> exact (conflict _ _ n).elim
  obtain ⟨left,right⟩ := live.cut_points mc
  refine ⟨⟨point (by simp [Cut.ids]) left,point (by simp [Cut.ids]) right⟩,?_⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mc
  obtain ⟨row,lk,eq⟩ := ov.read (live.cut_keep (key _ List.mem_cons_self)
    ((live.graph.lanes d).cut _ hi).2.2)
  exact ⟨_,(post.keep _ (List.mem_append_right _ (key _ List.mem_cons_self))).trans lk,
    eq 0 (by decide),eq 1 (by decide)⟩

end DCH.Unified.Merger.SpineFront
