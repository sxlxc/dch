module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OrdinaryCuts
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardArchive
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MixedPhysical
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossPartners
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceDisplay
import Mathlib.Tactic

/-! Physical and logical archive facts for the graph interface, given the geometric tilings and spacing. -/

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


theorem polarity (ordinary : ArchiveNames.Ordinary (result q c ids g pre post rim)) :
    ∀ d, ∀ z ∈ (result q c ids g pre post rim).archive d, z.polarity = d := by
  obtain ⟨_,_,slab⟩ := job.post.slab
  obtain ⟨_,cert⟩ := slab.logical.cert.exists
  intro d z m
  by_cases own : z.owner = none
  · exact (ordinary d z m own).polarity
  change z ∈ archiveRows q c ids d at m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    rcases List.mem_append.mp my with plain|hit
    · exact (own (by simp [Incident.site,fresh_freeAt q ctx d y plain])).elim
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp hit
    obtain ⟨it,mit,rfl⟩ := List.mem_map.mp mz
    have side : it.site.polarity = d := beq_iff_eq.mp (List.mem_filter.mp mit).2
    unfold Indexing.allocated
    split <;> exact side
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
  exact (cert.directions d).polarity y (ArchiveNames.old_site ((ctx.bg.keep d).subset my)).1

theorem displayAt (valid : Context.Valid q ctx) (alloc : Alloc q c k ids) (old : Boundaries job.x)
    (edit : PerturbedEdit I K b p xs J G flip)
    (search : Start.Bridge.Searches job events div)
    (guards : Stamp.GuardedArchive job.x I K)
    (sub : rim ⊆ (result q c ids g pre post rim).all)
    (visible : ∀ᶠ τ in levels, rim.map (Loc.eval τ) = (painted τ J G).visible)
    (tiles : ∀ᶠ t in levels, ArchiveBound.Tilings (result q c ids g pre post rim) (painted t J G) t) :
    Display (result q c ids g pre post rim) J G := by
  have plain := ordinary_of_tiles q c ids g pre post rim alloc old ⟨valid.extra.initial,valid.extra.changed⟩ edit tiles
  exact ⟨partners q c ids g pre post rim alloc old edit search sub visible,
    polarity q c ids g pre post rim plain,edges q c ids g pre post rim alloc old edit search sub visible,
    plain,crossings q c ids g pre post rim alloc old,tiles,
    guardAt q c ids g pre post rim alloc valid.extra guards⟩

theorem display (c : Records q) (ids : List ℕ) (g : Heap)
    (pre post : Bool → List SiteData) (rim : List Loc) (alloc : Alloc q c k ids) (old : Boundaries job.x)
    (edit : PerturbedEdit I K b p xs J G flip)
    (search : Start.Bridge.Searches job events div)
    (guards : Stamp.GuardedArchive job.x I K)
    (sub : rim ⊆ (result q c ids g pre post rim).all)
    (visible : ∀ᶠ τ in levels, rim.map (Loc.eval τ) = (painted τ J G).visible)
    (tiles : ∀ᶠ t in levels, ArchiveBound.Tilings (result q c ids g pre post rim) (painted t J G) t) :
    Display (result q c ids g pre post rim) J G :=
  displayAt q c ids g pre post rim (Context.valid_original q old edit search) alloc old edit
    search guards sub visible tiles

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
