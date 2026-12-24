module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationPinned
import Mathlib.Tactic

/-! The cut schedule writes fields eight and nine. Cut rows also survive both shortening calls, since their left cache is a pointer and an overwritten cut endpoint starts with a scalar. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)


variable {placed : Heap} {u' : Name} {w : SpineBack.Window} {k : ℕ}
open IndexedHull (before_poke)
open DisjointCoreCreate.Incident (Read)
open SpineCore.Init.Ends

private def IsCut (z : Cut) (g : Heap) := ∀ j : Fin 10, j = 0 ∨ (3 ≤ j.val ∧ j.val ≤ 6) →
  Hull.Field g z.addr j (cutRow z .nil .nil j)

private theorem undo_tip {d : Bool} {g : Heap} {st : Tip.Scratch}
    (run : Stationary.Tried job d g st) {z : Cut} (read : IsCut z st.heap) : IsCut z g := by
  rcases run.changes with e|⟨cut,_,v,_,e⟩
  · rwa [e] at read
  rw [e] at read
  have mid : IsCut z (g.insert (tip d cut).cache (cutPointRow v.point)) := by
    intro j ok
    exact before_poke (before_poke (read j ok) (by omega)) (by cases d <;> simp [Shorten.nearField] <;> omega)
  have ne : z.addr ≠ (tip d cut).cache := by
    intro eq
    obtain ⟨_,lk,val⟩ := mid 0 (.inl rfl)
    rw [eq,Finmap.lookup_insert] at lk
    cases lk
    cases val
  intro j ok
  obtain ⟨_,lk,val⟩ := mid j ok
  rw [Finmap.lookup_insert_of_ne _ ne] at lk
  exact ⟨_,lk,val⟩

private theorem undo_wipe {g : Heap} {ls : List Loc} {z : Cut} (read : IsCut z (Wipe.wipe g ls)) :
    IsCut z g := by
  induction ls generalizing g with
  | nil => exact read
  | cons v vs ih =>
    intro j ok
    exact before_poke ((ih read) j ok) (by omega)

private theorem undo_sew {g : Heap} {es : List Hull.Edge} {z : Cut} (read : IsCut z (Hull.sew g es)) :
    IsCut z g := by
  induction es generalizing g with
  | nil => exact read
  | cons e es ih =>
    intro j ok
    exact before_poke (before_poke ((ih (g:=Hull.stitch g e) read) j ok) (by omega)) (by omega)

private theorem six {patch : SpineCore.Patch} (m : patch ∈ SpineCore.schedule x)
    (change : (6 : Fin 10) = patch.a ∨ 6 = patch.b) :
    patch.addr ∈ x.both.flatMap SiteData.ids := by
  have site (d : Bool) (e : patch ∈ (SpineCore.jobs x d .site).map Phase.site.patch) :
      patch.addr ∈ x.both.flatMap SiteData.ids := by
    obtain ⟨k,mk,rfl⟩ := List.mem_map.mp e
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mk
    apply List.mem_flatMap.mpr
    refine ⟨z,by cases d <;> simp [Data.both,mz],?_⟩
    cases h : z.owner <;> simp [siteEntry,Phase.patch,SiteData.ids,h]
  simp only [SpineCore.schedule,List.mem_append,List.not_mem_nil,or_false] at m
  rcases m with m|m|m|m|m|m
  · obtain ⟨⟨i,o⟩,_,rfl⟩ := List.mem_map.mp m
    simp [Phase.patch] at change
  · obtain ⟨⟨i,o⟩,_,rfl⟩ := List.mem_map.mp m
    simp [Phase.patch] at change
  · exact site _ m
  · exact site _ m
  · obtain ⟨⟨i,o⟩,_,rfl⟩ := List.mem_map.mp m
    simp [Phase.patch] at change
  obtain ⟨⟨i,o⟩,_,rfl⟩ := List.mem_map.mp m
  simp [Phase.patch] at change

private theorem mid_fields (z : Cut) (l r : Word) (k : Fin 10)
    (good : k = 0 ∨ 3 ≤ k.val ∧ k.val ≤ 6) :
    cutRow z l r k = cutRow z .nil .nil k := by
  have eq : k = 0 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases eq with rfl|rfl|rfl|rfl|rfl <;> simp [cutRow]

private theorem placed_cut {g : Heap} (graph : FrameRows x root base)
    (layout : Placement base placed x.all.toFinset tab)
    (mask : Mask placed g (SpineCore.schedule x)) (d) (z : Cut) (mz : z ∈ x.cuts d) :
    IsCut z g := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mz
  let z := (x.cuts d)[i]
  have one := (graph.lanes d).cut i hi |>.2.2
  have nd := graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have hit : z.addr ∈ (x.cuts false ++ x.cuts true).flatMap Cut.ids :=
    List.mem_flatMap.mpr ⟨z,Cut.both (List.getElem_mem hi),List.mem_cons_self⟩
  have no : z.addr ∉ x.both.flatMap SiteData.ids :=
    fun n => nd.2.2.2 _ (List.mem_append_right _ hit) _ n rfl
  have keep := layout.keep _ (Finmap.mem_of_lookup_eq_some one) (by
    intro v mv
    have n := List.mem_toFinset.mp mv
    constructor
    · intro e
      exact nd.2.1.2.2 _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem n))) _ hit e.symm
    intro e
    exact nd.2.1.2.2 _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem n))) _ hit e.symm)
  obtain ⟨row,lk,f⟩ := mask.rows _ _ (keep.trans one)
  intro k good
  have same := (f k).resolve_right (by
    rintro ⟨ge,_,_,p,mem,eq,change⟩
    have ke : k = 6 := by omega
    subst k
    exact no (eq ▸ six mem change))
  refine ⟨_,lk,?_⟩
  exact same.trans (mid_fields _ _ _ _ good)

theorem cut_hits_frame (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (graph : FrameRows x c.plan.hull.root base)
    (layout : Placement base placed x.all.toFinset tab)
    (ready : Restored x placed
      (c.plan.hull.heap (values D J G u') (delivered I J p) a'.core)) (d) (z : Cut) (mz : z ∈ x.cuts d) :
    ∃ r, a'.join.t.heap.lookup z.addr = some r ∧
      ∀ j : Fin 10, 3 ≤ j.val → j.val ≤ 6 → r j = cutRow z .nil .nil j := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mz
  let z := (x.cuts d)[i]
  have one := (graph.lanes d).cut i hi |>.2.2
  have nd := graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have hit : z.addr ∈ (x.cuts false ++ x.cuts true).flatMap Cut.ids :=
    List.mem_flatMap.mpr ⟨z,Cut.both (List.getElem_mem hi),List.mem_cons_self⟩
  have no : z.addr ∉ x.both.flatMap SiteData.ids :=
    fun n => nd.2.2.2 _ (List.mem_append_right _ hit) _ n rfl
  have keep := layout.keep _ (Finmap.mem_of_lookup_eq_some one) (by
    intro v mv
    have n := List.mem_toFinset.mp mv
    constructor
    · intro e
      exact nd.2.1.2.2 _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem n))) _ hit e.symm
    intro e
    exact nd.2.1.2.2 _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem n))) _ hit e.symm)
  obtain ⟨_,mask,_,off⟩ := ready
  have free : z.addr ∉ x.all.map Loc.cache := fun m =>
    nd.2.1.2.2 _ (List.mem_append_left _ (List.mem_append_right _ m)) _ hit rfl
  have dst : IsCut z a'.dst := by
    intro j ok
    have clean := placed_cut graph layout mask d z (List.getElem_mem hi)
    have before : IsCut z (c.plan.hull.heap (values D J G u') (delivered I J p) a'.core) := by
      intro j condition
      obtain ⟨r,lk,eq⟩ := clean j condition
      exact ⟨r,(off _ free (fun m => nd.2.1.2.2 _
        (List.mem_append_left _ (List.mem_append_left _ m)) _ hit rfl)).symm.trans lk,eq⟩

    have next : IsCut z a'.core := by
      apply undo_sew (es:=c.plan.hull.edges (values D J G u') (delivered I J p))
      intro k h
      exact before_poke (before k h) (by omega)
    obtain ⟨_,rd,ptr⟩ := next j ok
    obtain ⟨_,sp,_⟩ := a'.tape
    exact ⟨_,sp.read rd,ptr⟩
  obtain ⟨l,r,lo,hi,eq⟩ := a'.shorten actual edit old
  rw [eq,detached] at dst
  have ended : IsCut z a'.join.t.heap := by
    refine undo_tip lo (undo_tip hi ?_)
    split at dst
    · intro j h
      exact before_poke (before_poke (dst j h) (by omega)) (by omega)
    exact dst
  obtain ⟨_,lk,_⟩ := ended 0 (.inl rfl)
  refine ⟨_,lk,fun j l h => ?_⟩
  obtain ⟨_,rd,val⟩ := ended j (.inr ⟨l,h⟩)
  cases Option.some.inj (lk.symm.trans rd)
  exact val

theorem cut_hits (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) (graph : Graph x c.plan.hull.root base)
    (layout : Placement base placed x.all.toFinset tab)
    (ready : Restored x placed
      (c.plan.hull.heap (values D J G u') (delivered I J p) a'.core)) (d) (z : Cut) (mz : z ∈ x.cuts d) :
    ∃ r, a'.join.t.heap.lookup z.addr = some r ∧
      ∀ j : Fin 10, 3 ≤ j.val → j.val ≤ 6 → r j = cutRow z .nil .nil j :=
  a'.cut_hits_frame actual edit old (.of_graph graph) layout ready d z mz

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
