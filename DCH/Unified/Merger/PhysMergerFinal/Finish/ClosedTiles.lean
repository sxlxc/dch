module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClosedArchive
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookRenewal
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationVolume
import Mathlib.Tactic

/-! A retired shortcut that no longer clips the new lane preserves every ray exit of either projected archive. -/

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


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384

namespace EnclosedSpan
variable {x x' : Data} {A B : Inputs} {d : Bool}

theorem protected_by_region (rows : List SiteData) (geo : CutList.Geometry τ A B x x' d) :
    ProtectedEnds τ (B.side (!d)).toFinset (B.side d).toFinset
      (x.family τ d) (x'.family τ d) rows := by
  refine ⟨geo.active,geo.apart,?_⟩
  intro c _
  rw [geo.region]
  exact ⟨c.leftExit,c.rightExit⟩

theorem tiles (x : Data)
    (pair : ∀ᶠ t in levels, Nonempty (History.Pair t (oldInner job t) (edited job t)
      (job.x.family t b) (job.x.family t (!b))
      (History.plain x (!b)) (History.plain x b)))
    (fam : ∀ t e, x.family t e = job.data.family t e)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ t in levels, ArchiveBound.Tilings x (painted t J G) t := by
  filter_upwards [pair,job.post.model.exact,TieBookWrapper.padded edit.pivot.2.2.2 G]
    with t joined model pad e
  obtain ⟨pair⟩ := joined
  have one := protected_by_region (History.plain x (!b)) (model b).1
  have two := protected_by_region (History.plain x b) (model (!b)).1
  rw [Bool.not_not] at two
  have ends := retiled (pad.legal.side_canonical (!b)) (pad.legal.side_canonical b) pair one two
  rw [fam]
  by_cases eq : e = b
  · subst e
    exact ends.2
  have eq' : e = !b := by cases e <;> cases b <;> first | contradiction | rfl
  rw [eq',Bool.not_not]
  exact ends.1

end EnclosedSpan

namespace Block.Assemble
variable {r₀ : Block.Frame (3+N)}
  (q : Routed r₀ y events div initial final s a elapsed work)
  (c : Records q) (ids : List ℕ) (g : Heap) (us vs : List SiteData) (rim : List Loc)
  {k : Heap}

local notation "current" => result q c ids g (Outlook.side us) (Outlook.side vs) rim


theorem tiles_closed (alloc : Alloc q c k ids) (old : Boundaries job.x)
    (edit : PerturbedEdit I K b p xs J G flip) (search : Bridge.Searches job events div)
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs)) (closed : ClosedFaces job) :
    ∀ᶠ t in levels, ArchiveBound.Tilings current (painted t J G) t :=
  EnclosedSpan.tiles _ (pair_closed q c ids g us vs rim alloc old edit search cut closed)
    (family q c ids g _ _ rim) edit

end Block.Assemble

end DCH.Unified.Merger.PhysMergerFinal.Finish
