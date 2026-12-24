module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.DeckInitial
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookCutRows
import Mathlib.Tactic

/-! The reindexing pass does not write the two stored copies of a shortcut's geometric endpoints. -/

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



open GraphRows (Raw)
variable {v : Loc} {word : Word} {g : Heap} {d : Bool} {w : SpineBack.Window}
  {name : Name} {row : TieBookWrapper.Row} {a'}

open PinCourse (Interval)
open Overlay Historical Set SpineCore.Init


open GraphRows
open DisjointCoreCreate.Relabel (loc)
variable {i : ℕ}


open Retiring
variable {z t : Cut}

abbrev cutsOf (q : Block.Routed r y events div initial final s a elapsed work) (d : Bool) :=
  selectedCuts q.selected.low q.selected.high d

theorem base_cut (a' : Body q c)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mc : z ∈ (cutsOf q d).fresh)
    (no : Word.ptr z.addr ≠ q.selected.ls 5) (no' : Word.ptr z.addr ≠ q.selected.rs 5) :
    CutRead a'.run.base ((cutsOf q d).fresh.map Cut.addr) z := by
  obtain ⟨lo,hi,lane,pair,w,e,wl,er,dis,win,read⟩ := c
  have l : lo = _ := a'.left
  have r : hi = _ := a'.right
  subst lo hi
  exact ctx.batch.survived actual edit wl er q.selected.choice.west_ q.selected.choice.east_
    a'.run.rebuilt a'.run.scrubbed mc no no'

theorem cut_key_mem (mc : z ∈ x.cuts d) (mi : i ∈ z.ids) :
    i ∈ (x.cuts false ++ x.cuts true).flatMap Cut.ids :=
  List.mem_flatMap.mpr ⟨z,Cut.both mc,mi⟩

theorem cut_ne_lane (nd : x.bodyIds.Nodup) (mc : z ∈ x.cuts d) (mi : i ∈ z.ids) :
    i ∉ x.all.map Loc.addr ∧ i ∉ x.all.map Loc.cache ∧
      i ∉ x.both.flatMap SiteData.ids ∧ i ∈ x.bodyIds := by
  have mem := cut_key_mem mc mi
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  exact ⟨fun n => nd.1.2.2 _ (List.mem_append_left _ (List.mem_append_left _ n)) _ mem rfl,
    fun n => nd.1.2.2 _ (List.mem_append_left _ (List.mem_append_right _ n)) _ mem rfl,
    fun n => nd.2.2 _ (List.mem_append_right _ mem) _ n rfl,
    List.mem_append_left _ (List.mem_append_right _ mem)⟩

theorem Replayed.copy_still (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mc : z ∈ x.cuts d) (mt : t ∈ surviving job d)
    (mi : i ∈ z.ids) (ni : i ∈ t.ids) (other : i ≠ t.addr) :
    a'.join.t.heap.lookup i = a'.run.base.lookup i := by
  obtain ⟨us,vs,done,eq⟩ := replay.written
  have nd := replay.unique.body
  have off := (cut_ne_lane nd mc mi).2.2.1
  have safe : ¬ (Indexing.layout x (a'.newTab tags)).mutable i := by
    rintro (n|n)
    · obtain ⟨c',m,e⟩ := List.mem_map.mp n
      obtain ⟨sd,q,mq,key⟩ := replay.data.projection.cut_mem m
      have same := (cut_pair mt mq ni ((key.trans e) ▸ List.mem_cons_self)).1
      exact other ((key.trans e).symm.trans (congrArg Cut.addr same.symm))
    obtain ⟨v,m,e⟩ := List.mem_map.mp n
    rw [replay.data.projection.all] at m
    obtain ⟨u,mv,rfl⟩ := List.mem_map.mp m
    rw [newTab,replay.data.projection.mapped_eq _ mv] at e
    exact table_away actual edit a'.loc (limb_cut mt ni) _ mv e
  have side (d : Bool) : ¬ Side (if d then a'.hi tags else a'.lo tags) i := by
    have ext : root ≠ i := fun e => (cut_distinct actual edit mt).2 (e.symm ▸ ni)
    have nil : ((ctx.bg.stock d).map SiteData.addr).head? ≠ some i := by
      intro h
      have hit := List.mem_of_head? h
      rw [←Indexing.refresh_addr tags] at hit
      obtain ⟨v,m,rfl⟩ := List.mem_map.mp hit
      have ov : v ∈ x.archive d := by rw [replay.requests.archive];exact List.mem_append_right _ m
      apply off
      exact List.mem_flatMap.mpr ⟨v,by cases d <;> simp [Data.both,ov],by simp [SiteData.ids]⟩
    cases d
    · exact fun h => h.elim (fun eq => ext eq.symm) (fun k => k.elim nofun nil)
    exact fun h => h.elim (fun eq => ext eq.symm) (fun k => k.elim nofun nil)
  have sites (d : Bool) : ¬ Part (if d then a'.hi tags else a'.lo tags) i := by
    intro hit
    obtain ⟨v,m,k⟩ := List.mem_flatMap.mp hit
    have ov : v ∈ x.archive d := by rw [replay.requests.archive];cases d <;> exact List.mem_append_left _ m
    exact off (List.mem_flatMap.mpr ⟨v,by cases d <;> simp [Data.both,ov],k⟩)
  have west := Indexing.untouched (side false) (sites false)
  have east := Indexing.untouched (side true) (sites true)
  rw [eq]
  refine Eq.trans ?_ (replay.steady.2 _ safe)
  exact ((east.keep _ 5).trans ((done.east.only.keeps _).2 _ safe)).trans
    ((west.keep _ 4).trans ((done.west.only.keeps _).2 _ safe))

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
