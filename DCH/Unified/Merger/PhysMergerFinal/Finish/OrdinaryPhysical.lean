module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OrdinaryOrigins
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SweepCertificates
import Mathlib.Tactic

/-! Ordinary references in the published archive, including both retained exterior lists. -/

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



open DisjointCoreCreate Relabel
open ArchiveNames
namespace Assemble
variable {ctx : Context q} (c : Records q ctx) (ids : List ℕ) (g : Heap)
  (pre post : Bool → List SiteData) (rim : List Loc)
  {z : SiteData} {o : OwnerRec} {d : Bool} {k : Heap} {j : Job}


open Refine PhysMergerStep
theorem no_owner (alloc : Alloc q c k ids)
    (m : z ∈ (result q c ids g pre post rim).archive d) (own : z.owner = none) :
    ∃ y, y.owner = none ∧ z = Incident.site (relabel q) y ∧
      (y ∈ freshAt q ctx d ∨ y ∈ job.data.archive d) := by
  change z ∈ archiveRows q c ids d at m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    rcases List.mem_append.mp my with plain|hit
    · exact ⟨y,fresh_freeAt q ctx d y plain,rfl,.inl plain⟩
    obtain ⟨j,mj,i,rfl⟩ := placed_owner q c ids alloc hit
    contradiction
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
  refine ⟨y,?_,rfl,.inr ((ctx.bg.keep d).subset my)⟩
  simpa [Incident.site] using own

theorem ordinary (alloc : Alloc q c k ids) (clean : Boundaries job.x)
    (names : References job.data (!b) (sta q) ∧ References job.data b ctx.rows)
    (edit : PerturbedEdit I K b p xs J G flip)
    (shift : CarriesCuts job.data (result q c ids g pre post rim) (relabel q))
    (tiles : ∀ᶠ t in levels, ArchiveBound.Tilings (result q c ids g pre post rim) (painted t J G) t) :
    ArchiveNames.Ordinary (result q c ids g pre post rim) := by
  intro d z mz own
  obtain ⟨y,plain,rfl,freshOrOld⟩ := no_owner q c ids g pre post rim alloc mz own
  apply map_site (fun _ => rfl) shift
  rcases freshOrOld with fresh'|old
  · obtain ⟨sta,adjust⟩ := names
    by_cases eq : d = b
    · subst d
      exact adjust y (by simpa [freshAt,plainSide] using fresh')
    have other : d = !b := by cases d <;> cases b <;> first | contradiction | rfl
    have mem : y ∈ Block.sta q := by simpa [freshAt,plainSide,eq] using fresh'
    exact other.symm ▸ sta y mem
  obtain ⟨_,_,slab⟩ := job.post.slab
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  obtain ⟨before,off⟩ := old_site old
  obtain ⟨west,east,inside⟩ := job.post.clean _ _ before plain ((Extract.exterior ..).mpr
    ⟨List.mem_map_of_mem before,off⟩)
  have src := ArchiveNames.old live.graph slab.logical clean before plain
  obtain ⟨t,⟨ctx,_⟩,key,pad,til⟩ := (job.ordered.and ((job.pivot_key edit).and
    ((TieBookWrapper.padded edit.pivot.2.2.2 G).and tiles))).exists
  obtain ⟨_,_,span,_⟩ := job.post.model.span
  have away : job.a.pivot.eval t ∉ Launch.edited job t := by
    have same := (key job.a.pivot (by simp [span])).mp rfl
    rw [same,←ctx.old]
    exact CutList.removed_absent ctx.fr.edit
  have mb : Incident.site (relabel q) y ∈ History.plain (result q c ids g pre post rim) d :=
    List.mem_filter.mpr ⟨Data.mem_serial.mpr mz,by simp [own]⟩
  obtain ⟨_,_,rows⟩ := History.realize (til d) (pad.legal.side_canonical (!d))
  obtain ⟨_,_,row⟩ := SpineCore.Seek.row_of rows mb
  exact ⟨src.polarity,retained_span src.span inside,
    retained_end q edit away old plain false west src.lo (tags:=relabel q) row.low,
    retained_end q edit away old plain true east src.hi (tags:=relabel q) row.high,src.keys⟩

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
