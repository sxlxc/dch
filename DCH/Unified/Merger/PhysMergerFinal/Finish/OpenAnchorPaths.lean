module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorBound
import Mathlib.Tactic

/-! Charge each walk to its two old cells, in either orientation. -/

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


namespace SweepEdges
open ColumnRay Fusion SymbolicApply
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false repeatWhileNeq whileNeq_done whileNeq_step)
variable {st : Tape} {g : Heap} {lo hi : Loc} {slotId : ℕ} {ev : Event}
  {pt : Point} {l₀ r₀ : Word} {query : Exact.Query}

open Block
variable {r₀ : Block.Frame (3+N)}
  (q : Routed r₀ y events div initial final s a elapsed work)
  {es : List Event} {ms : List (Ticket.Mark job τ)} {is : List ℕ}
local notation "emarks" => Ticket.Mark job τ


open ArchivePath (laneIds)
open Retiring (surviving)
open CrossingWire (restrictRows restrictRows_lookup)
open Indexing (retainedIds retained_simple ext_members)

variable {g' base : Heap} {x w : SiteData} {is₀ : List ℕ}
open Arc (dummy)


variable {bound : BoundRec} {l₀' r₀' : BoundRec} {middle : Heap}
  {gs : Heap} {east : Bool}

open ArchiveWindow Second CutList
open DisjointCoreBack DCH.Merger.Physical BridgeCode
open Start.Decode Refine
variable {u₁ u₂ : Loc} {v₀ : DisjointCoreTwoPhase.State}
  {k limit : ℕ}
local notation "newJob" => Refine.Job (edited job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newData" => ScanData job.data b τ (floorHeap job) (edited job τ)
   (oldInner job τ) (job.x.family τ (!b))
local notation "static" => job.data.lane (!b)

open OracleArray
open SplitterFast (fastSplitter)

open CertRefine
variable {u₃ u₄ : Loc} {p₁ p₂ : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))} {vs₀ : List Loc} {handle : Word} {phi : ℕ}

variable {ln rn : Line} {test : Exact.Query} {addr : Word}
  {e : EdgeEquality (edited job τ) (oldInner job τ) (job.x.family τ (!b))}
  {c d' : PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b))}

open TieBookWrapper (Row)
variable {metal : TieBookWrapper.Row} {start finish : Word}
  {legalLeft legalRight : Bool}

namespace Anchor

theorem exit_position (p : SiteEnd S T H) :
    p.toLeft.1 ≤ p.point.1 ∧ p.point.1 ≤ p.toRight.1 := by
  cases p with
  | equality _ => exact ⟨le_rfl,le_rfl⟩
  | selected c => exact c.origin_mem

include model fixed

theorem path_west (drv : Dispatch job τ) (low : lowCell)
    (side : Pull.Retrieved q false low.data.second low.data.first τ slabLeft.1 ln)
    (same : c.origin = low.shield.origin)
    (order : low.data.start.Ordered (.selected c)) :
    Path job τ false ln.b c := by
  obtain ⟨_,_,l,ml,adj,seg⟩ := low.data.two.high
  have eq : low.data.second.hi.line = some ln := side.stroke
  cases Option.some.inj (eq.symm.trans ml)
  have e := (endpoints (eq:=low.guard_) drv side.first side.last adj seg).2
  have inside := (congrArg Prod.fst same).trans_lt low.data.arc.valid.2.1.1
  have col : low.guard_.point.1 ∈ Icc (ln.a.eval τ).1 (ln.b.eval τ).1 := by
    rw [low.key]; exact side.bracket.col
  have steps : count chain c.origin.1 low.guard_.point.1 ≤ 16 := by
    rw [same]
    exact (shell_cell model fixed first
      (plan.inside.1 (by simp only [low.data.source];simp)) low.data.two).2
  have limit : count chain low.data.start.point.1 c.origin.1 ≤ 16 := by
    rw [low.data.fixed,same]
    exact (shell_cell model fixed first
      (plan.inside.1 (by simp only [low.data.source];simp)) low.data.one).2
  refine ⟨side.last,e,inside.trans_le col.2,bound (surface drv) steps ?_,beam limit ?_⟩
  · intro p mp m
    change p.1 ∈ Icc c.origin.1 (ln.b.eval τ).1 at m
    rcases m.2.eq_or_lt with eq|lt
    · exact .inl (upperVertex_x_injective mp adj.2.1 eq)
    exact .inr ⟨m.1,(le_of_not_gt (fun hn => lt.not_ge
      (adj.2.2.2 p mp hn))).trans col.1⟩
  intro p hp lt
  have left : low.data.start.toRight.1 ≤ c.left.1 := low.data.start.exits_ordered _ order
  exact ⟨((exit_position _).2.trans left).trans hp.1.le,(neg_lt_neg_iff.mp lt).le⟩


theorem path_east (drv : Dispatch job τ) (high : highCell)
    (side : Pull.Retrieved q true high.data.first high.data.second τ slabRight.1 rn)
    (same : c.origin = high.shield.origin)
    (order : (SiteEnd.selected c).Ordered high.data.stop) :
    Path job τ true rn.a c := by
  obtain ⟨_,_,l,ml,adj,seg⟩ := high.data.one.low
  have eq : high.data.first.lo.line = some rn := side.stroke
  cases Option.some.inj (eq.symm.trans ml)
  have e := (endpoints (eq:=high.guard_) drv side.first side.last adj seg).1
  have inside : high.guard_.point.1 < c.origin.1 := by
    rw [same]
    exact high.data.arc.valid.2.1.1
  have col : high.guard_.point.1 ∈ Icc (rn.a.eval τ).1 (rn.b.eval τ).1 := by
    rw [high.key];exact side.bracket.col
  have steps : count chain high.guard_.point.1 c.origin.1 ≤ 16 := by
    rw [same]
    exact (shell_cell model fixed first
      (plan.inside.2 (by simp only [high.data.source];simp)) high.data.one).2
  have limit : count chain c.origin.1 high.data.stop.point.1 ≤ 16 := by
    rw [high.data.fixed,same]
    exact (shell_cell model fixed first
      (plan.inside.2 (by simp only [high.data.source];simp)) high.data.two).2
  refine ⟨side.first,e,col.1.trans inside.le,bound (surface drv) steps ?_,beam limit ?_⟩
  · intro p mp m
    change p.1 ∈ Icc (rn.a.eval τ).1 c.origin.1 at m
    rcases m.1.eq_or_lt with eq|lt
    · exact .inl (upperVertex_x_injective mp adj.1 eq.symm)
    exact .inr ⟨col.2.trans (adj.2.2.2 _ mp lt),m.2⟩
  intro p hp lt
  have right : c.right.1 ≤ high.data.stop.toLeft.1 := (SiteEnd.selected c).exits_ordered _ order
  exact ⟨le_of_lt lt,hp.2.le.trans (right.trans (exit_position _).1)⟩

end Anchor
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
