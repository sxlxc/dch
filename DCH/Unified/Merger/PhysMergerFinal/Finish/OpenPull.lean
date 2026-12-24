module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRetrieve
import Mathlib.Tactic

/-! Assemble the old arc, neighboring guard and stationary bracketing locators from the routed state. -/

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

open Block ArchivePath CutList
variable {r₀ : Block.Frame (3+N)}
  (q : Routed r₀ y events div initial final s a elapsed work)
  {arc guard : SiteData} {east : Bool}


namespace Pull

def baseIn (q : Routed r₀ y events div initial final s a elapsed work) (east : Bool) : Mem :=
  ⟨Function.update (fun _ => .nil) 0 ((flagInput q east).reg 0),q.output.heap⟩

theorem active {v : Loc} {d : Bool} (m : v ∈ job.data.lane d) :
    backlink q.output.heap v := by
  obtain ⟨_,lk,eq⟩ := (job.post.live d v m).1
  exact ⟨_,q.included _ _ ((q.selected.batch.scrub.batch.lane _ _ m).2.trans lk),eq⟩

include model fixed in
theorem stationary {v : Loc} (hv : v ∈ job.x.all) (mv : v.eval τ ∈ upperVertices (oldInner job τ)) :
    v ∈ job.data.lane (!b) := by
  rw [job.post.model.other]
  have src := (model.cert.directions (!b)).source
  rw [fixed] at src
  have m : v.eval τ ∈ (job.x.lane (!b)).map (Loc.eval τ) := by
    rw [src]
    exact List.mem_toFinset.mp (upperVertices_subset _ mv)
  obtain ⟨z,mz,eq⟩ := List.mem_map.mp m
  exact (SpineCore.Init.Compare.eval_inj model.cert model.pad (inAll mz) hv eq) ▸ mz

structure Retrieved (q : Routed r₀ y events div initial final s a elapsed work) (east : Bool)
    (arc guard : SiteData) (τ : Params) (cut : ℝ) (line : Line) : Prop where
  stock : Stock job.x q.output.heap east arc guard
  stroke : line ∈ (Boundary.face east arc).line
  first : line.a ∈ job.data.lane (!b)
  last : line.b ∈ job.data.lane (!b)
  bracket : Bracket τ (oldInner job τ) line.a line.b cut
  run : (load east).Runs (baseIn q east) (loaded (baseIn q east) east arc guard line) 33 q.output.size

include model fixed in
theorem retrieve (head : (flagInput q east).reg 0 = .ptr arc.addr)
    (old : Stock job.x q.output.heap east arc guard)
    {cut : ℝ} {line : Line} (at_ : line ∈ (Boundary.face east arc).line)
    (pos : Bracket τ (oldInner job τ) line.a line.b cut) :
    Retrieved q east arc guard τ cut line := by
  have read : (Boundary.face east arc).stored job.x q.output.heap := by
    cases east
    · exact old.edge.hi
    exact old.edge.lo
  obtain ⟨l,r,_⟩ := read.2.2 _ at_
  have a₁ := stationary model fixed l pos.edge.1
  have a₂ := stationary model fixed r pos.edge.2.1
  exact ⟨old,at_,a₁,a₂,pos,load_runs (st:=baseIn q east) old
    (show (baseIn q east).reg 0 = .ptr arc.addr by simp [baseIn,head])
    at_ (active q a₁) (active q a₂)⟩

end Pull

include model fixed

theorem Plan.pull_left (low : lowCell)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ line, Pull.Retrieved q false low.data.second low.data.first τ slabLeft.1 line := by
  obtain ⟨head,old⟩ := plan.left_stock model fixed q low actual edit
  obtain ⟨line,at_,br⟩ := left_bracket plan low
  exact ⟨line,Pull.retrieve model fixed q head old at_ br⟩

theorem Plan.pull_right (high : highCell)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ line, Pull.Retrieved q true high.data.first high.data.second τ slabRight.1 line := by
  obtain ⟨head,old⟩ := plan.right_stock model fixed q high actual edit
  obtain ⟨line,at_,br⟩ := right_bracket plan high
  exact ⟨line,Pull.retrieve model fixed q head old at_ br⟩

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
