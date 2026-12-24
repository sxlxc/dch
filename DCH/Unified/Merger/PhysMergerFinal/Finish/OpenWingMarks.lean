module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseOpen
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenShield
public import DCH.Unified.Merger.PhysMergerFinal.Border.Untouched
import Mathlib.Tactic

/-! Each renewed anchor records both of the old selected endpoints of its exterior wing. -/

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



variable {tt : CandidateTable T} {α β : SiteEnd T S R} {rs zs : List SiteData}

private theorem segment_ends (cells : HeldSites tt α β)
    (cor : List.Forall₂ (History.Corresponds τ) (stored cells) rs)
    (keep : List.Forall₂ GuardLift.Same rs zs) :
    α = β ∨ ((∃ z ∈ zs, z.lo.matches τ false α) ∧ ∃ z ∈ zs, z.hi.matches τ true β) := by
  induction cells generalizing rs zs with
  | done => exact .inl rfl
  | step cell tail ih =>
    rw [stored] at cor
    cases cor with
    | cons match_ rest =>
      cases keep with
      | cons same next =>
        have row := same.transport match_
        refine .inr ⟨⟨_,List.mem_cons_self,row.low⟩,?_⟩
        rcases ih rest next with eq|⟨_,v,m,h⟩
        · exact ⟨_,List.mem_cons_self,eq ▸ row.high⟩
        exact ⟨v,.tail _ m,h⟩

private theorem selected_bound {u z : BoundRec} {side : Bool}
    (one : u.matches τ side α) (two : z.matches τ side α) (kind : u.kind = .established) :
    z.kind = .established ∧ z.vertex.eval τ = u.vertex.eval τ := by
  cases α with
  | equality => exact Kind.noConfusion (kind.symm.trans one.1)
  | selected => exact ⟨two.1,two.2.1.trans one.2.1.symm⟩

private theorem returnedBounds (rows : Fuse.Replacement τ α β tt zs)
    (neq : α.point.1 < β.point.1) :
    (∃ z ∈ zs, z.lo.matches τ false α) ∧ ∃ z ∈ zs, z.hi.matches τ true β := by
  obtain ⟨_,⟨cells,cor⟩,keep⟩ := rows
  exact (segment_ends cells cor keep).resolve_left (fun e => neq.ne (congrArg (fun x => x.point.1) e))

private theorem extends_marks (m : Second.marked τ rs ⊆ Second.marked τ zs)
    (p : List SiteData) : Second.marked τ rs ⊆ Second.marked τ (zs ++ p) := by
  rw [Selection.appended]
  exact m.trans Finset.subset_union_left

variable {c d' : PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b))} {xs' ys' : List SiteData}

private theorem west_kept (low : lowCell) (flag : Boundary.west first.pass.ctx.w = true)
    (same : c.origin = low.shield.origin)
    (ready : Fuse.Replacement τ low.data.start (.selected c) (Reverse.table job τ) xs') :
    Second.marked τ [low.data.second,low.data.first] ⊆ Second.marked τ xs' := by
  have fr := first.pass.ctx.fr
  let wing : ReverseWing _ (oldOuter job τ) (edited job τ)
      (job.lo.eval τ) (job.hi.eval τ) false := ⟨fr.edit,fr.left,fr.right⟩
  have strict : low.data.prior.point.1 < loX :=
    low.data.anchor.order.1.trans_le (shield_left flag low.key low.data.arc)
  have read := Border.wing_bound wing strict low.data.fixed low.data.one.low
  have lt : low.data.start.point.1 < c.origin.1 := by
    rw [same,low.data.fixed]
    exact low.data.anchor.order.1
  obtain ⟨⟨l,ml,left⟩,r,mr,right⟩ := returnedBounds
    (τ:=τ) (α:=low.data.start) (β:=.selected c) (tt:=Reverse.table job τ) (zs:=xs') ready lt
  have shield : low.shield.origin ∈ Second.marked τ xs' :=
    Selection.marked_iff.mpr ⟨r,mr,r.hi,by simp,right.1,right.2.1.trans same⟩
  intro p m
  obtain ⟨z,mz,e,me,k,rfl⟩ := Selection.marked_iff.mp m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mz me
  rcases mz with rfl|rfl <;> rcases me with rfl|rfl
  · rw [low.data.two.low.2.1]; exact shield
  · exact Kind.noConfusion (k.symm.trans low.data.two.high.1)
  · exact Selection.marked_iff.mpr ⟨l,ml,_,List.mem_cons_self,selected_bound read left k⟩
  rw [low.data.one.high.2.1]; exact shield

private theorem east_kept (high : highCell) (flag : Boundary.east first.pass.ctx.w = true)
    (same : c.origin = high.shield.origin)
    (ready : Fuse.Replacement τ (.selected c) high.data.stop (Reverse.table job τ) xs') :
    Second.marked τ [high.data.first,high.data.second] ⊆ Second.marked τ xs' := by
  have fr := first.pass.ctx.fr
  let wing : ReverseWing _ (oldOuter job τ) (edited job τ)
      (job.lo.eval τ) (job.hi.eval τ) true := ⟨fr.edit,fr.left,fr.right⟩
  have strict : hiX < high.data.prior.point.1 :=
    (shield_right flag high.key high.data.arc).trans_lt high.data.anchor.order.1
  have read := Border.wing_bound wing strict high.data.fixed high.data.two.high
  have lt : c.origin.1 < high.data.stop.point.1 := by
    rw [same,high.data.fixed]
    exact high.data.anchor.order.1
  obtain ⟨⟨l,ml,left⟩,r,mr,right⟩ := returnedBounds
    (τ:=τ) (α:=.selected c) (β:=high.data.stop) (tt:=Reverse.table job τ) (zs:=xs') ready lt
  have shield : high.shield.origin ∈ Second.marked τ xs' :=
    Selection.marked_iff.mpr ⟨l,ml,l.lo,List.mem_cons_self,left.1,left.2.1.trans same⟩
  intro p m
  obtain ⟨z,mz,e,me,k,rfl⟩ := Selection.marked_iff.mp m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mz me
  rcases mz with rfl|rfl <;> rcases me with rfl|rfl
  · exact Kind.noConfusion (k.symm.trans high.data.one.low.1)
  · rw [high.data.one.high.2.1]; exact shield
  · rw [high.data.two.low.2.1]; exact shield
  exact Selection.marked_iff.mpr ⟨r,mr,r.hi,by simp,selected_bound read right k⟩

theorem west_marks (low : lowCell) (flag : Boundary.west first.pass.ctx.w = true)
    (same : c.origin = low.shield.origin)
    (ready : Fuse.Replacement τ low.data.start (.selected c) (Reverse.table job τ) xs')
    (rows : List SiteData) :
    Second.marked τ [low.data.second,low.data.first] ⊆ Second.marked τ (xs' ++ rows) :=
  extends_marks (west_kept plan low flag same ready) rows

theorem east_marks (high : highCell) (flag : Boundary.east first.pass.ctx.w = true)
    (same : c.origin = high.shield.origin)
    (ready : Fuse.Replacement τ (.selected c) high.data.stop (Reverse.table job τ) xs')
    (rows : List SiteData) :
    Second.marked τ [high.data.first,high.data.second] ⊆ Second.marked τ (rows ++ xs') := by
  rw [Selection.appended]
  exact (east_kept plan high flag same ready).trans Finset.subset_union_right

theorem both_marks (low : lowCell) (west : Boundary.west first.pass.ctx.w = true)
    (high : highCell) (east : Boundary.east first.pass.ctx.w = true)
    (same : c.origin = low.shield.origin) (other : d'.origin = high.shield.origin)
    (one : Fuse.Replacement τ low.data.start (.selected c) (Reverse.table job τ) xs')
    (two : Fuse.Replacement τ (.selected d') high.data.stop (Reverse.table job τ) ys')
    (rows : List SiteData) :
    Second.marked τ [low.data.second,high.data.first,low.data.first,high.data.second] ⊆
      Second.marked τ (xs' ++ rows ++ ys') := by
  rw [Selection.appended]
  intro p mp
  obtain ⟨z,mz,e,me,hit⟩ := Selection.marked_iff.mp mp
  have alt : z ∈ [low.data.second,low.data.first] ∨ z ∈ [high.data.first,high.data.second] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mz ⊢
    tauto
  rcases alt with l|r
  · exact Finset.mem_union_left _ (west_marks plan low west same one rows
      (Selection.marked_iff.mpr ⟨z,l,e,me,hit⟩))
  exact Finset.mem_union_right _ (east_kept plan high east other two
    (Selection.marked_iff.mpr ⟨z,r,e,me,hit⟩))

end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
