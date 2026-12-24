module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRecipe
import Mathlib.Tactic

/-! The one-sided and two-sided arcs are ready for the guarded splitter join. -/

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


namespace Arc
open Border PacketSite SplitterFast Splitter
variable {x w z : SiteData} {rows : List Loc} {l₁ l₂ : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))}
  {base g : Heap} {left right : Bool} {e : EdgeEquality (edited job τ) (oldInner job τ) (job.x.family τ (!b))}

include model

theorem left_recipe (low : lowCell) (active : Boundary.west first.pass.ctx.w = true)
    (current : e.point.1 ∈ Ioo loX hiX)
    (wide : Span job τ low.data.start (.equality e) slabLeft.1 e.point.1)
    (live : Available job τ) (closed : CutList.ClosedSite job.x g low.data.second)
    {bound : BoundRec} (hit : bound.matches τ true (.equality e)) :
    ∃ c : newVertex, c.origin = low.shield.origin ∧ c.right = low.shield.right ∧
      Recipe job τ true false low.data.second (dummy bound) (packetL job τ e.point.1)
        (.selected c) (.equality e) := by
  obtain ⟨c,same,exit,mark⟩ := shield_west plan low active
  refine ⟨c,same,exit,available_west plan low live closed,no_edge _,(west_preserved plan model low active).2,
    remains _ _,?_,mark,hit,?_,?_⟩
  · rw [show (dummy bound).inner = [] by rfl,List.append_nil]
    exact portion_west plan model low active e current wide same
  · intro z joined items l h
    exact joined.extendLeft (l.symm ▸ mark)
      (h.symm ▸ (show (dummy bound).hi.matches τ true (.equality e) from hit)) closed.length rfl items
  exact List.length_filter_le _ _ |>.trans_eq (packet_source first).2.2

theorem right_recipe (high : highCell) (active : Boundary.east first.pass.ctx.w = true)
    (current : e.point.1 ∈ Ioo loX hiX)
    (wide : Span job τ (.equality e) high.data.stop e.point.1 slabRight.1)
    (live : Available job τ) (closed : CutList.ClosedSite job.x g high.data.first)
    {bound : BoundRec} (hit : bound.matches τ false (.equality e)) :
    ∃ c : newVertex, c.origin = high.shield.origin ∧ c.left = high.shield.left ∧
      Recipe job τ false true (dummy bound) high.data.first (packetR job τ e.point.1)
        (.equality e) (.selected c) := by
  obtain ⟨c,same,exit,mark⟩ := shield_east plan high active
  refine ⟨c,same,exit,no_edge _,available_east plan high live closed,remains _ _,
    (east_preserved plan model high active).1,?_,hit,mark,?_,?_⟩
  · exact portion_east plan model high active e current wide same
  · intro z joined items l h
    exact joined.extendRight (l.symm ▸ (show (dummy bound).lo.matches τ false (.equality e) from hit))
      (h.symm ▸ mark) rfl rfl items
  exact List.length_filter_le _ _ |>.trans_eq (packet_source first).2.2

theorem together (low : lowCell) (west : Boundary.west first.pass.ctx.w = true)
    (high : highCell) (east : Boundary.east first.pass.ctx.w = true)
    (wide : Span job τ low.data.start high.data.stop slabLeft.1 slabRight.1)
    (live : Available job τ) (closed : CutList.ClosedSite job.x g low.data.second)
    (other : CutList.ClosedSite job.x g high.data.first) :
    ∃ c t : newVertex, c.origin = low.shield.origin ∧ t.origin = high.shield.origin ∧
      c.right = low.shield.right ∧ t.left = high.shield.left ∧
      Recipe job τ true true low.data.second high.data.first (frontSource job.post).patch.fresh
        (.selected c) (.selected t) := by
  obtain ⟨c,l,ex,mark⟩ := shield_west plan low west
  obtain ⟨t,r,ey,mark'⟩ := shield_east plan high east
  have seg := portion_joined plan model low west high east wide l r ex ey
  refine ⟨c,t,l,r,ex,ey,available_west plan low live closed,available_east plan high live other,
    (west_preserved plan model low west).2,(east_preserved plan model high east).1,
    seg,mark,mark',?_,(packet_source first).2.2.le⟩
  intro z joined items a b
  refine joined.shield (a.symm ▸ mark) (b.symm ▸ mark') closed.length items
    first.pass.ctx.fr.shrink l.symm r.symm low.data.arc.valid.2.1.1
    ((left_inputs plan low west).1.2.trans (right_inputs plan high east).1.1)
    high.data.arc.valid.2.1.1
    (old_left low.data.arc (low.data.arc.valid.1.points.trans low.data.two.points.symm))
    (old_right high.data.arc (high.data.arc.valid.1.points.trans high.data.one.points.symm)) ?_ ?_
  · intro v mem
    exact inner_points seg (by simp [List.map_append,mem])
  intro v mem
  exact inner_points seg (by simp [List.map_append,mem])

end Arc
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
