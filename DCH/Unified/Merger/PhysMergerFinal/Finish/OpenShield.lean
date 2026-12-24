module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPull
public import DCH.Unified.Merger.PhysMergerFinal.Border.Side
import Mathlib.Tactic

/-! Preserve the inward ray on the surviving side of a selected shield. -/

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

variable {view : SpliceView} {left right : Point} {old : PointCertificate V S H} {bound : BoundRec}

theorem predecessor (edit : view.Valid V T) (edge : view.leftEnd = some left)
    (x : old.origin.1 ≤ left.1) (ok : bound.matches τ false (.selected old)) :
    ∃ c : PointCertificate T S H, c.origin = old.origin ∧ c.right = old.right ∧
      bound.matches τ false (.selected c) := by
  obtain ⟨kind,at_,line,mem,adj,orig,exit⟩ := ok
  change line.b.eval τ = old.origin at orig
  rw [orig] at adj
  have keep (z : Point) (hz : z ∈ upperVertices V) (le : z.1 ≤ left.1) :=
    retained_vertex edit hz (fun eq =>
      (le.trans_lt (edit.old_left_link edge).2.2.1).ne (congrArg Prod.fst eq))
  have next : Adjacent (upperVertices T) (line.a.eval τ) old.origin := by
    refine ⟨keep _ adj.1 (adj.2.2.1.le.trans x),keep _ adj.2.1 x,adj.2.2.1,?_⟩
    intro z hz lt
    apply le_of_not_gt
    intro bad
    obtain ⟨n,eq,prev,_⟩ := edit.before_left_target edge (upperVertices_subset _ hz) (bad.trans_le x)
    exact bad.not_ge (adj.2.2.2 z (eq ▸ prev.vertex) lt)
  obtain ⟨⟨z,r,i,L,R,hL,hR,lex,rex⟩,e⟩ := PointCertificate.exists_at next.2.1 old.inside
  change z = old.origin at e
  subst z
  have dir := (old.rays.left_of_adjacent adj).trans (r.left_of_adjacent next).symm
  let c : PointCertificate T S H := ⟨old.origin,r,i,L,old.rightTime,hL,old.rightPos,lex,
    by simpa only [VertexRays.rightPoint,←dir] using old.rightExit⟩
  have same : c.right = old.right :=
    congrArg (fun m => match m with | none => (old.origin.1,old.origin.2+old.rightTime) | some t => (old.origin.1+old.rightTime,old.origin.2+old.rightTime*t)) dir.symm
  exact ⟨c,rfl,same,kind,at_,line,mem,by rw [orig];exact next,orig,by
    change line.exitAt τ c.right;rw [same];exact exit⟩

theorem successor (edit : view.Valid V T) (edge : view.rightEnd = some right)
    (x : right.1 ≤ old.origin.1) (ok : bound.matches τ true (.selected old)) :
    ∃ c : PointCertificate T S H, c.origin = old.origin ∧ c.left = old.left ∧
      bound.matches τ true (.selected c) := by
  obtain ⟨kind,at_,line,mem,adj,orig,exit⟩ := ok
  change line.a.eval τ = old.origin at orig
  rw [orig] at adj
  have keep (z : Point) (hz : z ∈ upperVertices V) (le : right.1 ≤ z.1) :=
    retained_vertex edit hz (fun eq =>
      ((edit.old_right_link edge).2.2.1.trans_le le).ne (congrArg Prod.fst eq.symm))
  have next : Adjacent (upperVertices T) old.origin (line.b.eval τ) := by
    refine ⟨keep _ adj.1 x,keep _ adj.2.1 (x.trans adj.2.2.1.le),adj.2.2.1,?_⟩
    intro z hz lt
    obtain ⟨n,eq,prev,_⟩ := edit.after_right_target edge (upperVertices_subset _ hz) (x.trans_lt lt)
    exact adj.2.2.2 z (eq ▸ prev.vertex) lt
  obtain ⟨⟨z,r,i,L,R,hL,hR,lex,rex⟩,e⟩ := PointCertificate.exists_at next.1 old.inside
  change z = old.origin at e
  subst z
  have dir := (old.rays.right_of_adjacent adj).trans (r.right_of_adjacent next).symm
  let c : PointCertificate T S H := ⟨old.origin,r,i,old.leftTime,R,old.leftPos,hR,
    by simpa only [VertexRays.leftPoint,←dir] using old.leftExit,rex⟩
  have same : c.left = old.left :=
    congrArg (fun m => match m with | none => (old.origin.1,old.origin.2+old.leftTime) | some t => (old.origin.1-old.leftTime,old.origin.2-old.leftTime*t)) dir.symm
  exact ⟨c,rfl,same,kind,at_,line,mem,by rw [orig];exact next,orig,by
    change line.exitAt τ c.left;rw [same];exact exit⟩

theorem shield_west (low : lowCell) (active : Boundary.west first.pass.ctx.w = true) :
    ∃ c : PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b)),
      c.origin = low.shield.origin ∧ c.right = low.shield.right ∧
        low.data.second.lo.matches τ false (.selected c) :=
  predecessor first.pass.ctx.fr.edit first.pass.ctx.fr.left
    (shield_left active low.key low.data.arc) low.data.two.low

theorem shield_east (high : highCell) (active : Boundary.east first.pass.ctx.w = true) :
    ∃ c : PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b)),
      c.origin = high.shield.origin ∧ c.left = high.shield.left ∧
        high.data.first.hi.matches τ true (.selected c) :=
  successor first.pass.ctx.fr.edit first.pass.ctx.fr.right
    (shield_right active high.key high.data.arc) high.data.one.high

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
