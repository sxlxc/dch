module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Redemption
public import DCH.Unified.Merger.SpineFront.PublishedLanes
import Mathlib.Tactic

/-! Occupancy of cache field seven is determined by the physical header
and the two lane chains. The spine overlay uses a different field. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow SpineCore SpineFront
open ArchivePath
open TieBookWrapper (Heap Row Name)
open scoped Classical

variable {root : ℕ} {x y : Data} {base g h : Heap} {tab : IncidentTable}
  {v : Loc} {I J : Inputs} {K G : Finset Point} {u : Name} {d b flip : Bool}
  {p : Point} {xs : List Point} {f : Heap} {s out : Start.Memory}
  {job : Start.Work root I J K G u b flip p xs h f s out}

namespace Vacant

def At (h : Heap) (v : Loc) := ∃ row, h.lookup v.cache = some row ∧ row 7 = .nil

private theorem siteOnly {p : Patch} (m : p ∈ (schedule x))
    (hit : (7 : Fin 10) = p.a ∨ (7 : Fin 10) = p.b) :
    p.addr ∈ x.both.flatMap SiteData.ids := by
  have site (b : Bool) (n : p ∈ (jobs x b .site).map Phase.site.patch) :
      p.addr ∈ x.both.flatMap SiteData.ids := by
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp n
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp me
    have mem : z ∈ x.both := by cases b <;> simp [Data.both,mz]
    refine List.mem_flatMap.mpr ⟨z,mem,?_⟩
    cases eq : z.owner <;> simp [siteEntry,Phase.patch,SiteData.ids,eq]
  simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at m
  rcases m with m|m|m|m|m|m
  · obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp m
    exact False.elim ((by decide : ¬ ((7 : Fin 10) = 8 ∨ (7 : Fin 10) = 8)) hit)
  · obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp m
    exact False.elim ((by decide : ¬ ((7 : Fin 10) = 8 ∨ (7 : Fin 10) = 8)) hit)
  · exact site false m
  · exact site true m
  · obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp m
    exact False.elim ((by decide : ¬ ((7 : Fin 10) = 8 ∨ (7 : Fin 10) = 9)) hit)
  obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp m
  exact False.elim ((by decide : ¬ ((7 : Fin 10) = 8 ∨ (7 : Fin 10) = 9)) hit)

theorem cache (live : ViewGraph x root base g tab) (ov : Mask g h (schedule x))
    (mv : v ∈ x.all) : At h v ↔ v.incident = none := by
  obtain ⟨r,lk,fields⟩ := ov.rows _ _ (live.placed.cache _ (List.mem_toFinset.mpr mv))
  have read : r 7 = optPtr v.incident := by
    rcases fields 7 with same|⟨_,_,_,p,m,addr,hit⟩
    · exact same
    have nd := live.graph.unique
    simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
    exact False.elim (nd.2.2.2 _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem mv)))) _ (siteOnly m hit) addr.symm)
  simp only [At,lk,Option.some.injEq]
  cases eq : v.incident <;> simp [read,eq,optPtr]

private theorem chain {us : List Loc} (ov : Mask g h (schedule x))
    (path : SpineCore.Path g .lane (us.map laneEntry)) :
    Walk h 1 (us.map Loc.addr) := by
  induction us with
  | nil => constructor
  | cons v vs ih =>
    obtain ⟨⟨⟨r,lk,tail,_⟩,_⟩,more⟩ := path
    obtain ⟨q,rd,eq⟩ := ov.read lk
    refine ⟨⟨q,rd,(eq 1 (by decide)).trans ?_⟩,ih more⟩
    simpa [Phase.link,SpineCore.head,laneEntry,Function.comp_def] using tail

private theorem same {l r : List ℕ} (a : Walk h 1 l) (b : Walk h 1 r)
    (eq : front l = front r) : l = r := by
  induction l generalizing r with
  | nil => cases r <;> first | rfl | contradiction
  | cons i l ih =>
    cases r with
    | nil => contradiction
    | cons j r =>
      obtain rfl := Word.ptr.inj (show Word.ptr i = .ptr j from eq)
      obtain ⟨q,m,v⟩ := a.1
      obtain ⟨z,n,w⟩ := b.1
      obtain rfl := Option.some.inj (m.symm.trans n)
      exact congrArg (i :: ·) (ih a.2 b.2 (v.symm.trans w))

theorem transfer (a : HistoricalLayout x root I K u h)
    (b : HistoricalLayout y root I K u h) (free : x.Unanchored) :
    y.Unanchored := by
  obtain ⟨_,_,_,l,o⟩ := a.physical
  obtain ⟨_,_,_,l',o'⟩ := b.physical
  have eq (d) : (x.lane d).map Loc.addr = (y.lane d).map Loc.addr := by
    apply same (chain o.toMask (paths l d .lane)) (chain o'.toMask (paths l' d .lane))
    have head := Option.some.inj (a.header.symm.trans b.header)
    cases d
    · exact congrFun head 0
    exact congrFun head 1
  intro v mv
  have all : x.all.map Loc.addr = y.all.map Loc.addr := by simp [Data.all,eq]
  obtain ⟨w,mw,addr⟩ := List.mem_map.mp
    (show v.addr ∈ x.all.map Loc.addr by rw [all];exact List.mem_map_of_mem mv)
  obtain ⟨_,lw,cw,_⟩ := (Extract.vertex l o mw).loc
  obtain ⟨_,lv,cv,_⟩ := (Extract.vertex l' o' mv).loc
  rw [addr] at lw
  cases Option.some.inj (lw.symm.trans lv)
  have sameCache := Word.ptr.inj (cv.symm.trans cw)
  apply (cache l'.view o'.toMask mv).mp
  unfold At
  rw [sameCache]
  exact (cache l.view o.toMask mw).mpr (free w mw)

theorem current {α β k} {D : DCH.JoinDelete.Physical.Directory}
    (ready : StrongReady (Traversal.indexed α β) D root I K u k h)
    (job : Start.Work root I J K G u b flip p xs h f s out) : job.x.Unanchored := by
  obtain ⟨x,lay,_,_,free,_⟩ := ready.layout
  exact transfer lay (before_input job ready.rep) free

end Vacant

end DCH.Unified.Merger.PhysMergerFinal.Finish
