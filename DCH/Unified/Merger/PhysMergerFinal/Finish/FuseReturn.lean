module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseFaces
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseExecute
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
namespace Fuse
open EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}


open GuardIndex Reestablish
open Launch (oldOuter)
variable {read : GuardAccess}
  {m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read}
  (plan : Plan d us vs m) {body sta ms : List SiteData}

local notation "pw" => Boundary.west first.pass.ctx.w
local notation "pe" => Boundary.east first.pass.ctx.w

theorem previous_rows (piece : plan.Batch)
    (model : Cross.Model τ (painted τ I K) I job.x (Axis.columns τ (painted τ I K) job.x))
    (fixed : (painted τ I K).side (!b) = (painted τ J G).side (!b))
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (tags : Relabel.Links)
    (old : History.Pair τ (oldOuter job τ) (oldInner job τ) (job.x.family τ (!b)) (job.x.family τ b)
      (History.plain job.x b) (History.plain job.x (!b))) :
    ∀ z ∈ Indexing.refresh tags (EnclosedSpan.previous pw (Outlook.side us b)) ++
            Indexing.refresh tags (EnclosedSpan.following pe (Outlook.side vs b)),
       Inherited τ (edited job τ) old.archive.markerGaps z := by
  obtain ⟨strip⟩ := model.strip false
  have all_ := forget (model.tiles strip)
  have mid := Block.old_interval first.pass.ctx.toSlab first.pass.frontRows model fixed
  have ne : job.rows.map Prod.snd ≠ [] := by
    rw [←first.pass.frontRows]
    simp [List.ne_nil_of_length_pos first.pass.ctx.nonempty]
  have ord := model.shape.order
  obtain ⟨left,right⟩ := flank_bounds (e:=b) cut all_ mid ne ord
  have path := (Sequence.path model).2 b
  have west := prior_side ord (show us.Sublist (spine job.x) by
    rw [cut];exact List.sublist_append_left ..) path
  have east := prior_side ord (show vs.Sublist (spine job.x) by
    rw [cut];exact (List.sublist_append_right ..).trans (List.sublist_append_right ..)) path
  have ref := model.shape.bounds (!b)
  rw [Bool.not_not,fixed] at ref
  have fr := first.pass.ctx.fr
  rw [plan.left] at west left
  rw [plan.right] at east right
  have l := left_kept (w:=first.pass.ctx.w) fr (left_cell piece) ref west left
  have r := right_kept (w:=first.pass.ctx.w) fr (right_cell piece) ref east right
  rw [plan.left,plan.right]
  intro z mz
  rcases List.mem_append.mp mz with mz|mz
  · obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mz
    obtain ⟨mem,lo,hi⟩ := l _ mv
    exact received (d:=false) old mem ref ⟨fr.edit,fr.left,fr.right⟩ lo hi tags
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mz
  obtain ⟨mem,lo,hi⟩ := r _ mv
  exact received (d:=true) old mem ref ⟨fr.edit,fr.left,fr.right⟩ lo hi tags

theorem reverse_rows (piece : plan.Batch)
    (model : Cross.Model τ (painted τ I K) I job.x (Axis.columns τ (painted τ I K) job.x))
    (fixed : (painted τ I K).side (!b) = (painted τ J G).side (!b))
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (x : Data) (tags : Relabel.Links)
    (east : History.plain x b = Indexing.refresh tags
      (EnclosedSpan.previous pw (Outlook.side us b) ++
        (ms ++ EnclosedSpan.following pe (Outlook.side vs b))))
    (cross : ArchiveNames.Crossings x)
    (region : clippedRegion (upperClosure (oldInner job τ)) (x.family τ (!b)) =
       clippedRegion (upperClosure (oldInner job τ)) (job.x.family τ (!b)))
    (apart : Apart (oldInner job τ) (x.family τ (!b)))
    (fresh : History.Pair τ (edited job τ) (oldInner job τ) (job.x.family τ (!b)) (job.x.family τ b)
      (History.plain x b) (History.plain x (!b))) :
    Schedule τ x (!b) (edited job τ) (oldInner job τ) (job.x.family τ (!b))
      (x.family τ (!b)) (jobs (Indexing.refresh tags ms)) := by
  obtain ⟨old,_⟩ := Border.rotated first.pass.ctx.w.pair
  have full : DisjointCore.Direction τ (painted τ I K) job.x b := first.pass.ctx.cert.directions b
  have space := full.spaced
  unfold ArchiveSpacing at space
  rw [←History.plain_origins,fixed] at space
  have fit : History.plain x b = Indexing.refresh tags (EnclosedSpan.previous pw (Outlook.side us b)) ++
      Indexing.refresh tags ms ++ Indexing.refresh tags (EnclosedSpan.following pe (Outlook.side vs b)) := by
    rw [east]
    simp only [Indexing.refresh,List.map_append,List.append_assoc]
  rw [fit] at fresh
  exact reverse_plan old space fresh (by rw [Bool.not_not];exact fit)
    (previous_rows plan piece model fixed cut tags old) cross region apart

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
