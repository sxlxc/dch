module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenOutside
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveDisplay
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseBoth
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseOpen
import Mathlib.Tactic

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
set_option maxHeartbeats 180000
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
open DisjointCoreCreate Relabel Assemble
open EnclosedSpan

variable {r₀ : Frame (3+N)} {q : Routed r₀ y events div initial final s a elapsed work}
  {ctx : Context q} {c : Records q ctx} {ids : List ℕ} {rim : List Loc} {g k : Heap}
  {us vs left right : List SiteData} {l r : Bool}

/-- The surviving stock and the two replacement streams, with one repaired tiling
at each sufficiently small perturbation. -/
structure Expanded (q : Routed r₀ y events div initial final s a elapsed work)
    (ctx : Context q) (us left right vs : List SiteData) (l r : Bool) : Prop where
  valid : Context.Valid q ctx
  outside : Outlook.Expanded job ctx.bg.stock us left right vs l r
  built : ∀ᶠ t in levels, ∃ first : First a (middle r₀) elapsed t,
    EnclosedSpan.Rebuilt (s:=s) (y:=y) (events:=events) (div:=div) (initial:=initial) (final:=final)
      (work:=work) first (us ++ left) (right ++ vs) l r (sta q) ctx.rows

namespace Expanded

variable (exp : Expanded q ctx us left right vs l r)
local notation "current" => result q c ids g (Outlook.side us) (Outlook.side vs) rim

theorem of_filled (valid : Context.Valid q ctx)
    (cut : Outlook.Expanded job ctx.bg.stock us left right vs l r)
    (old : Boundaries job.x) (edit : PerturbedEdit I K b p xs J G flip)
    (search : Start.Bridge.Searches job events div)
    (fill : Fuse.Filled q (us ++ left) (right ++ vs) l r ctx.rows) :
    Expanded q ctx us left right vs l r :=
  ⟨valid,cut,Fuse.rebuilt_open q old edit search cut.cut fill⟩

include exp

theorem streams (alloc : Alloc q c k ids) :
    History.plain current (!b) = Indexing.refresh (relabel q)
      (Outlook.side (us ++ left) (!b) ++ (sta q ++ Outlook.side (right ++ vs) (!b))) ∧
    History.plain current b = Indexing.refresh (relabel q)
      (EnclosedSpan.previous l (Outlook.side (us ++ left) b) ++
        (ctx.rows ++ following r (Outlook.side (right ++ vs) b))) := by
  rw [plainAt q c _ _ _ _ _ alloc (!b) (exp.outside.outside (!b)),
    plainAt q c _ _ _ _ _ alloc b (exp.outside.outside b),
    exp.outside.low_side.1,exp.outside.low_side.2,exp.outside.high_side.1,exp.outside.high_side.2]
  simp only [streamAt,freshAt,plainSide,Bool.not_eq_self,ite_true,ite_false,and_self]

theorem tiles (alloc : Alloc q c k ids) (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ t in levels, ArchiveBound.Tilings current (painted t J G) t := by
  obtain ⟨w,e⟩ := exp.streams (rim:=rim) (g:=g) alloc
  exact EnclosedSpan.tiles_open job edit current (family q c ids g _ _ rim) w e exp.built

theorem plan (alloc : Alloc q c k ids) (edit : PerturbedEdit I K b p xs J G flip)
    {base full : Heap} (ov : SpineOverlay current base full)
    {ps ms qs : List SiteData} (order : spine current = ps ++ ms ++ qs)
    (staRows : Outlook.side ms (!b) = Indexing.refresh (relabel q) (sta q))
    (editRows : Outlook.side ms b = Indexing.refresh (relabel q) ctx.rows)
    (cross : ArchiveNames.Crossings current) :
    ∀ᶠ t in levels, Fuse.Planned t (painted t J G) job.x current (Fuse.jobs ms) := by
  obtain ⟨w,e⟩ := exp.streams (rim:=rim) (g:=g) alloc
  exact Fuse.planned job edit exp.outside.cut _ ov order cross (family q c ids g _ _ rim)
    staRows editRows w e exp.built

theorem display (alloc : Alloc q c k ids) (old : Boundaries job.x)
    (edit : PerturbedEdit I K b p xs J G flip) (search : Start.Bridge.Searches job events div)
    (guards : Guarded job.x I K)
    (sub : rim ⊆ (current).all)
    (visible : ∀ᶠ t in levels, rim.map (Loc.eval t) = (painted t J G).visible) :
    Display current J G :=
  displayAt q c ids g _ _ rim exp.valid alloc old edit search guards sub visible (exp.tiles alloc edit)

theorem predictable (D : Directory) (c : Records q ctx)
    (actual : Built job) (old : Boundaries job.x)
    (hist : ∀ d, SpineFront.HistoricalTips job.x I K d)
    (tags : TaggedCuts job.x) (guards : Guarded job.x I K)
    (edit : PerturbedEdit I K b p xs J G flip) (search : Start.Bridge.Searches job events div) :
    Predictable q c := by
  intro g ids alloc
  obtain ⟨rim,u',_,updated,visible⟩ := hull q c ids g (Outlook.side us) (Outlook.side vs) edit D
  have view := exp.display (g:=g) (rim:=rim) alloc old edit search guards updated.1 visible
  exact ⟨_,_,(predictAt actual edit hist tags exp.valid.image alloc view updated.1 visible).2.1⟩

end Expanded
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
