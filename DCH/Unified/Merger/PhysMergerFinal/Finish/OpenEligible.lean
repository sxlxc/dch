module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPending
import Mathlib.Tactic

/-! Both members of each opened end are distinct retained sites of the old archive. -/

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

open Launch (oldOuter)
local notation "priorCols" => Axis.columns τ (painted τ I K) job.x
local notation "slabLeft" => first.pass.ctx.w.faces.p.point
local notation "slabRight" => first.pass.ctx.w.faces.q.point
local notation "chain" => UpperChain (discretize (oldInner job τ) (job.x.family τ (!b)))
local notation "count" => DCH.Merger.closedColumns
local notation "lowCell" => LowSlot τ (oldInner job τ) (job.x.family τ (!b))
  (storedRows (UpperChain (oldOuter job τ)) rfl) (Reverse.table job τ) slabLeft plan.wing.pre
local notation "highCell" => HighSlot τ (oldInner job τ) (job.x.family τ (!b))
  (storedRows (UpperChain (oldOuter job τ)) rfl) (Reverse.table job τ) slabRight plan.wing.post

variable (model : Cross.Model τ (painted τ I K) I job.x (Axis.columns τ (painted τ I K) job.x))
  (fixed : (painted τ I K).side (!b) = (painted τ J G).side (!b))

local notation "endpoint" => Second.endpoints first.pass.ctx.toSlab (Reverse.bands first)
local notation "bands" => SiteBand.fuse (Reverse.bands first)

open MergerCharges Set
variable {l' r' c' e' : ℝ} {v : Point}

local notation "oldTip" => SiteEnd (oldOuter job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newTip" => SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newEq" => EdgeEquality (edited job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newTable" => Reverse.table job τ

local notation "loX" => Prod.fst (job.lo.eval τ)
local notation "hiX" => Prod.fst (job.hi.eval τ)
local notation "newVertex" => PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b))


open WingChain

theorem strong_exterior (job : Work root I J K G u b flip p xs h f src out) :
    (job.l ++ job.right).Nodup := by
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  have nd := SpineBack.unique live.origin.choose_spec.1
  rw [job.post.interval] at nd
  exact nd.sublist ((List.Sublist.refl _).append (List.sublist_append_right ..))

theorem supply {gs ys : List SiteData} {pre post : List ℕ}
    (left : job.l = pre ++ gs.map SiteData.addr)
    (right : job.right = ys.map SiteData.addr ++ post)
    (members : gs ++ ys ⊆ spine job.x) (sites : gs ++ ys ⊆ History.plain job.x b) :
    WingChain.Input job (gs ++ ys) := by
  have nd := strong_exterior job
  have eq : job.l ++ job.right = pre ++ ((gs ++ ys).map SiteData.addr ++ post) := by
    simp [left,right]
  rw [eq] at nd
  refine ⟨fun z m => Boundary.on_side job ?_ (members m),?_,?_⟩
  · rw [eq]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem m))
  · exact List.Nodup.of_map _ (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
  intro z m
  exact Option.isNone_iff_eq_none.mp (List.mem_filter.mp (sites m)).2

include model fixed

theorem low_supply (low : lowCell) :
    WingChain.Input job [low.data.second,low.data.first] := by
  obtain ⟨⟨pre,l⟩,a,b⟩ := plan.left_source model fixed low
  apply WingChain.Input.perm (old:=[low.data.first,low.data.second]) _ (List.Perm.swap _ _ _)
  refine supply (gs:=[low.data.first,low.data.second]) (ys:=[]) (pre:=pre)
    l (post:=job.right) rfl ?_ ?_
  · simp [a,b]
  intro z m
  apply plan.inside.1
  rw [low.data.source]
  exact List.mem_append_right _ (by simpa using m)

theorem high_supply (high : highCell) :
    WingChain.Input job [high.data.first,high.data.second] := by
  obtain ⟨⟨post,r⟩,a,b⟩ := plan.right_source model fixed high
  refine supply (gs:=[]) (ys:=[high.data.first,high.data.second]) (post:=post)
    (pre:=job.l) (by simp) r ?_ ?_
  · simp [a,b]
  intro z m
  apply plan.inside.2
  rw [high.data.source]
  exact List.mem_append_left _ m

theorem full_supply (low : lowCell) (high : highCell) :
    WingChain.Input job [low.data.second,low.data.first,high.data.first,high.data.second] := by
  obtain ⟨⟨pre,l⟩,a,b⟩ := plan.left_source model fixed low
  obtain ⟨⟨post,r⟩,c,d⟩ := plan.right_source model fixed high
  apply WingChain.Input.perm (old:=[low.data.first,low.data.second,high.data.first,high.data.second])
    _ (List.Perm.swap _ _ _)
  refine supply (gs:=[low.data.first,low.data.second]) (ys:=[high.data.first,high.data.second])
    (pre:=pre) (post:=post) l r ?_ ?_
  · simp [a,b,c,d]

  intro z m
  rcases List.mem_append.mp m with left|right
  · apply plan.inside.1
    rw [low.data.source]
    exact List.mem_append_right _ left
  apply plan.inside.2
  rw [high.data.source]
  exact List.mem_append_left _ right

end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
