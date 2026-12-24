module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorPortion
public import DCH.Unified.Merger.TwoPhaseEngine.StampTransfer
import Mathlib.Tactic

/-! Shrinking the edited side preserves both splitter guards at each outer cell. -/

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



open OracleArray
open SplitterFast (fastSplitter)
open CertRefine

variable {z : SiteData} {x₁ x₂ : BoundRec}
  {jp jq : SiteEnd T V H} {jp' jq' : SiteEnd S V H}
  {board : CandidateTable T} {y : Data} {sd : Bool}

theorem anchor_input (cell : HeldCell board jp jq)
    (pts : z.inner.map (Loc.eval τ) =
      closedPart (UpperChain T) jp.point.1 jq.point.1) :
    ∃ old : List (SiteInput T), old.map SiteInput.p = z.inner.map (Loc.eval τ) := by
  rw [pts]
  cases cell with
  | payload arc => exact ⟨arc.saved.rows.items,arc.valid.1.points⟩
  | joined _ _ _ _ _ full rows _ _ => exact ⟨full.items,rows.points⟩

def reface (sd : Bool) (z : SiteData) (l r : BoundRec) : SiteData :=
  Candidate.header sd 0 l r z.inner z.handle z.splitterPhi z.storage

theorem anchor_guards (shrink : upperClosure S ⊆ upperClosure T)
    (cell : HeldCell board jp jq)
    (pts : z.inner.map (Loc.eval τ) =
      closedPart (UpperChain T) jp.point.1 jq.point.1)
    (prev : Stamp.Guards τ T V H z) (lo : z.lo.matches τ false jp)
    (hi : z.hi.matches τ true jq)
    (l : SameSourceEnd jp jp') (r : SameSourceEnd jq jq')
    (seg : Border.Interval y sd τ z.inner jp' jq')
    (newLo : x₁.matches τ false jp') (newHi : x₂.matches τ true jq')
    (eq : z.keys = Candidate.keys z.inner) :
    Stamp.Guards τ S V H (reface sd z x₁ x₂) := by
  obtain ⟨old,ys⟩ := anchor_input cell pts
  have ent : (reface sd z x₁ x₂).entries = z.entries := by
    simp [SiteData.entries,reface,Candidate.header,eq]
  intro retained
  have prior : Opening.Retained z := by
    unfold Opening.Retained PacketSite.Suspended at retained ⊢
    rw [ent] at retained
    exact retained
  obtain ⟨c,tree,guard⟩ := prev prior
  rw [ent]
  refine ⟨c,tree,?_⟩
  intro a d left right rows now
  have west : jp'.redExit = a.redExit := Stamp.same_exit newLo left
  have east : jq'.blueExit = d.blueExit := Stamp.same_exit newHi right
  rw [←west,←east]
  have test := guard _ _ lo hi old ys
  change rows.map SiteInput.p = z.inner.map (Loc.eval τ) at now
  have line := ys.trans now.symm
  have len : old.length = rows.length := by simpa using congrArg List.length line
  have previous (i : ℕ) (n : i < rows.length) : i < old.length := by omega
  have same (i : ℕ) (n : i < rows.length) :
      (old[i]'(previous i n)).p = (rows[i]'n).p := by
    have at_i := congrArg (fun a => a[i]?) line
    simpa [List.getElem?_map,List.getElem?_eq_getElem (previous i n),List.getElem?_eq_getElem n] using at_i
  have inside (i : ℕ) (n : i < rows.length) :
      (old[i]'(previous i n)).p ∈ interior (clippedRegion (upperClosure V) H) := by
    apply inner_points seg
    rw [←ys]
    exact List.mem_map_of_mem (List.getElem_mem _)
  constructor
  · intro i n pos hit
    exact test.1 i (previous i n) pos
      ((l.test_shrinks r shrink _ _ (same i n) (inside i n)).1 hit)
  intro i n pos hit
  exact test.2 i (previous i n) pos
    ((l.test_shrinks r shrink _ _ (same i n) (inside i n)).2 hit)

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
