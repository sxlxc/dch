module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenEnds
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenOutside
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenDuct
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenIntervals
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PortTested
import Mathlib.Tactic

/-! Identify both old cells through the old spine address sequences in the saved register bank. -/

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
  {left right : List SiteData} {stock : Bool → List SiteData} {ll rr : Bool}
  (cut : Outlook.Expanded job stock us left right vs ll rr)
  (plan : Plan d (us ++ left) (right ++ vs) m)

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


include cut model fixed

open Block Assemble
variable {r₀ : Block.Frame (3+N)}
  (q : Routed r₀ y events div initial final s a elapsed work)
  {leading trailing : List SiteData}
  {x : Data} {v : Columns}

theorem Plan.exchange {first : First a (Finish.middle r₀) elapsed τ}
    {d : Passage first s y events div initial final work}
    {m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read}
    (plan : Plan d (us ++ left) (right ++ vs) m) (piece : plan.Batch)
    (legal : PerturbedEdit I K b p xs J G flip)
    (search : Start.Bridge.Searches job events div) (old : Boundaries job.x)
    (wv : ll = Boundary.west first.pass.ctx.w) (ev : rr = Boundary.east first.pass.ctx.w)
    (al : Fuse.AlignedPieces leading trailing piece)
    (now : Cross.Model τ (painted τ J G) J x v)
    (lo : ∀ z ∈ sta q, Incident.site (relabel q) z ∈ History.plain x (!b))
    (hi : ∀ z ∈ leading ++ revised q ++ trailing, Incident.site (relabel q) z ∈ History.plain x b) :
    ∃ low high, SpineCore.Interval priorCols low high (left ++ job.rows.map Prod.snd ++ right) ∧
      SpineCore.Interval v low high ((leading ++ q.pass.result.fresh.map Prod.snd ++ trailing).map
        (Incident.site (relabel q))) := by
  let h := (Reverse.history first).repaired
  have clean := SiteBand.fuse_correct h.tiling h.geometry.roofSite
  have fr := first.pass.ctx.fr
  rw [List.map_append,List.map_append]
  apply Fuse.intervals piece al
  · intro no
    have le := le_of_not_gt (mt Boundary.west_eq.mpr (by rw [no];decide))
    refine ⟨List.length_eq_zero_iff.mp (by rw [cut.low,wv,no];rfl),?_⟩
    exact guard_head (p:=first.pass.ctx.w.faces.p.point) clean
      ((site_height first.pass.ctx.w.faces.p).symm.le.trans (closure_iff_roof.mp
        (wing_zero fr.edit fr.left fr.right first.pass.ctx.w.faces.p (.inl le)).1).2)
  · intro no
    have le := le_of_not_gt (mt Boundary.east_eq.mpr (by rw [no];decide))
    refine ⟨List.length_eq_zero_iff.mp (by rw [cut.high,ev,no];rfl),?_⟩
    exact guard_last (p:=first.pass.ctx.w.faces.q.point) clean
      ((site_height first.pass.ctx.w.faces.q).symm.le.trans (closure_iff_roof.mp
        (wing_zero fr.edit fr.left fr.right first.pass.ctx.w.faces.q (.inr le)).1).2)
  · exact Block.old_interval first.pass.ctx.toSlab first.pass.frontRows model fixed
  · exact fun a e => plan.old_left cut model fixed a (wv.trans e)
  · exact fun a e => plan.old_right cut model fixed a (ev.trans e)
  · intro p q' low high
    rcases interior first.pass.ctx.w.faces.p.point first.pass.ctx.w.faces.q.point clean with
      h|⟨p',q'',a,b',tile⟩
    · cases low.symm.trans h.1
    cases Option.some.inj (low.symm.trans a)
    cases Option.some.inj (high.symm.trans b')
    exact interior_tiling q d legal search old now lo
      (fun _ m => hi _ (List.mem_append_left _ (List.mem_append_right _ m))) tile
  · intro e
    rw [(joined_empty q d legal search old e).1];rfl
  intro i j ys sub accepted
  refine replacement_placed accepted (reflects_prior now ?_)
  intro z mz
  apply hi
  specialize sub mz
  simp only [List.mem_append] at sub ⊢
  tauto

end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
