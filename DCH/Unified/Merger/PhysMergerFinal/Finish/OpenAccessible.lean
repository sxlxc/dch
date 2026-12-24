module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenLed
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAdapt
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardServed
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



open Block SweepEdges SweepEdges.SideRun
variable {r₀ : Block.Frame (3+N)}
  {q : Routed r₀ y events div initial final s a elapsed work}
  {leading trailing : List SiteData} {time : ℕ}
  {device : Fin Board.DeviceWidth → Word} {sc : Margin.Scope job} {handle : Word}

def Chosen (left : List SiteData) (ll : Bool) (handle : Word) :=
  ll = true → ∀ z x, left = [z,x] → ∀ line ∈ x.hi.line, handle = .ptr line.b.addr

theorem from_served (served : Board.Served q first ll rr sc device leading trailing time) :
    Chosen sc.us ll (device (Board.tabs ll rr 2)) := by
  intro onL u v eq l ml
  obtain ⟨z,x,ln,match_,mem,_,_,lb,_⟩ := served.savedLeft onL
  cases (List.cons.inj (List.cons.inj (eq.symm.trans match_)).2).1
  cases Option.some.inj ((show v.hi.line = some l from ml).symm.trans (show v.hi.line = some ln from mem))
  exact lb

include cut in
theorem accessible
    (built : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (fill : Fuse.AlignedFill q (us ++ left) (right ++ vs) ll rr leading trailing)
    (pick : Chosen left ll handle) :
    Excursion.Accessible job ll handle := by
  intro active
  obtain ⟨_,_,prior⟩ := job.post.slab
  obtain ⟨t,⟨first,d,sp⟩,oldM,fixed,data,drv⟩ :=
    (q.selected.passages.and ((SpineBack.models prior.logical).and
      ((CutList.edit_stationary_iff edit).and (fill.and job.post.model.exact)))).exists
  obtain ⟨_,⟨m⟩⟩ := Boundary.traced d
  have same := (fixed (!b)).mpr rfl
  obtain ⟨plan⟩ := EnclosedSpan.Plan.exists first d oldM same cut.cut m
  obtain ⟨piece⟩ := plan.choices
  obtain ⟨west,_,al⟩ := data first d sp _ m plan piece
  obtain ⟨low,_⟩ := al.west.2 (west.symm.trans active)
  obtain ⟨line,read⟩ := plan.pull_left oldM same q low built edit
  obtain ⟨geo,_,owners⟩ := drv (!b)
  have model : Cursor.Model job.data (!b) t (oldInner job t) (job.x.family t (!b)) :=
    ⟨first.pass.ctx.chains _,owners,geo.apart,geo.region⟩
  refine ⟨line.b,read.last,pick active _ _ (plan.old_low cut low active) _ read.stroke,?_⟩
  obtain ⟨_,_,l,ml,adj,seg⟩ := low.data.two.high
  have eq : low.data.second.hi.line = some line := read.stroke
  cases Option.some.inj (eq.symm.trans ml)
  exact (SweepEdges.readable (e₀:=low.guard_) (physical (floor_support job) _)
    model read.first read.last adj seg).2
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
