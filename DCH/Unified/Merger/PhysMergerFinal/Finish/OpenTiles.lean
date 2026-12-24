module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenReplay
import Mathlib.Tactic

/-! The published left and right archive projections are certified after either combination of boundary replacements. -/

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
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}

open GuardIndex Reestablish
variable {read : GuardAccess}
  {m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read}
  (plan : Plan d us vs m)

open Block

theorem Plan.publishPair {ys zs sta : List SiteData} (piece : plan.Batch)
    (replacement : piece.Accepts d.result.edit ys)
    (tags : Links) (l r : Bool) (left : l = Boundary.west first.pass.ctx.w)
    (right : r = Boundary.east first.pass.ctx.w)
    (one : List.Forall₂ GuardLift.Same d.result.sta sta)
    (two : List.Forall₂ GuardLift.Same ys zs) :
    Nonempty (History.Pair τ (oldInner job τ) (edited job τ)
      (job.x.family τ b) (job.x.family τ (!b))
      (Indexing.refresh tags (Outlook.side us (!b) ++ (sta ++ Outlook.side vs (!b))))
      (Indexing.refresh tags (previous l (Outlook.side us b) ++
        (zs ++ following r (Outlook.side vs b))))) := by
  subst l r
  obtain ⟨_,_,⟨pair⟩⟩ := plan.replay piece replacement
  exact relinked pair one two tags

def Rebuilt (first : First a target elapsed τ) (us vs : List SiteData) (l r : Bool)
    (sta body : List SiteData) :=
  ∃ (d : Passage first s y events div initial final work) (read : GuardAccess)
    (m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read)
    (plan : Plan d us vs m) (piece : plan.Batch) (rows : List SiteData),
      piece.Accepts d.result.edit rows ∧
      l = Boundary.west first.pass.ctx.w ∧ r = Boundary.east first.pass.ctx.w ∧
      List.Forall₂ GuardLift.Same d.result.sta sta ∧ List.Forall₂ GuardLift.Same rows body

theorem tiles_open (job : Work root I J K G u b flip p xs h f src out)
    {a : Start.Enclosed job mid}
    (edit : PerturbedEdit I K b p xs J G flip) (x : Data)
    (fam : ∀ t e, x.family t e = job.data.family t e)
    {tags : Links} {l r : Bool} {sta body : List SiteData}
    (west : History.plain x (!b) =
      Indexing.refresh tags (Outlook.side us (!b) ++ (sta ++ Outlook.side vs (!b))))
    (east : History.plain x b = Indexing.refresh tags
      (previous l (Outlook.side us b) ++ (body ++ following r (Outlook.side vs b))))
    (next : ∀ᶠ t in levels, ∃ first : First a target elapsed t,
      Rebuilt (s:=s) (y:=y) (events:=events) (div:=div) (initial:=initial) (final:=final) (work:=work)
        first us vs l r sta body) :
    ∀ᶠ t in levels, ArchiveBound.Tilings x (painted t J G) t := by
  apply tiles x _ fam edit
  filter_upwards [next] with t occurred
  obtain ⟨_,_,_,_,plan,piece,_,replacement,ll,rr,one,two⟩ := occurred
  rw [west,east]
  exact plan.publishPair piece replacement tags l r ll rr one two

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
