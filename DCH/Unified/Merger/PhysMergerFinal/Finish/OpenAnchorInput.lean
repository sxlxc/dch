module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorRuns
import Mathlib.Tactic

/-! Use the same cursors for the outer anchor and its adjacent opening. -/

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

include model fixed

theorem prepared_left (pre : Preconditions job τ) (low : lowCell) (active : Boundary.west first.pass.ctx.w = true)
    (side : Pull.Retrieved q false low.data.second low.data.first τ slabLeft.1 ln)
    (ctx : MachineArc.Scope q g low.data.first)
    (rim : Rim job τ g' addr e test) (same : c.origin = low.shield.origin)
    (wide : Span job τ low.data.start (.equality e) slabLeft.1 e.point.1) :
    Prepared job τ g low.data.first false ln.b c low.data.start (.selected c) ln.a test.b := by
  have reach : c.origin.1 ≤ e.point.1 := by
    rw [same];exact (shield_left active low.key low.data.arc).trans rim.current.1.le
  exact prepared_west plan model fixed q pre low active side ctx same wide reach
    ⟨side.first,rim.first.2,(left_starts plan q pre.dispatch low side).1,(rim.accessible pre.dispatch).2,
    ln.b,test.a,_,_,side.bracket,rim.bracket,
      wide.covered.restrict le_rfl reach⟩

theorem prepared_right (pre : Preconditions job τ) (high : highCell) (active : Boundary.east first.pass.ctx.w = true)
    (side : Pull.Retrieved q true high.data.first high.data.second τ slabRight.1 rn)
    (ctx : MachineArc.Scope q g high.data.second)
    (rim : Rim job τ g' addr e test) (same : c.origin = high.shield.origin)
    (wide : Span job τ (.equality e) high.data.stop e.point.1 slabRight.1) :
    Prepared job τ g high.data.second true rn.a c (.selected c) high.data.stop test.a rn.b := by
  have reach : e.point.1 ≤ c.origin.1 := by
    rw [same];exact rim.current.2.le.trans (shield_right active high.key high.data.arc)
  exact prepared_east plan model fixed q pre high active side ctx same wide reach
    ⟨rim.first.1,side.last,(rim.accessible pre.dispatch).1,(right_starts plan q pre.dispatch high side).2,
    test.b,rn.a,_,_,rim.bracket,side.bracket,
      wide.covered.restrict reach le_rfl⟩


theorem prepared_both (pre : Preconditions job τ)
    (low : lowCell) (west : Boundary.west first.pass.ctx.w = true)
    (high : highCell) (east : Boundary.east first.pass.ctx.w = true)
    (L : Pull.Retrieved q false low.data.second low.data.first τ slabLeft.1 ln)
    (R : Pull.Retrieved q true high.data.first high.data.second τ slabRight.1 rn)
    (one : c.origin = low.shield.origin) (two : d'.origin = high.shield.origin)
    (wide : Span job τ low.data.start high.data.stop slabLeft.1 slabRight.1) :
    (∀ {g}, MachineArc.Scope q g low.data.first →
      Prepared job τ g low.data.first false ln.b c low.data.start (.selected c) ln.a rn.b) ∧
    (∀ {g}, MachineArc.Scope q g high.data.second →
      Prepared job τ g high.data.second true rn.a d' (.selected d') high.data.stop ln.a rn.b) := by
  have le : c.origin.1 ≤ d'.origin.1 := by
    rw [one,two]
    obtain ⟨u,v⟩ := (left_inputs plan low west).1
    obtain ⟨w,t⟩ := (right_inputs plan high east).1
    exact (shield_left west low.key low.data.arc).trans
      ((u.trans (v.trans (w.trans t))).le.trans (shield_right east high.key high.data.arc))

  have lo := (low_column plan low one).trans le
  have hi := le.trans (high_column plan high two)
  have span := stand_both plan q pre.dispatch low high L R one two wide
  constructor
  · intro g ctx
    exact prepared_west plan model fixed q pre low west L ctx one wide hi
      ⟨L.first,R.last,span.readable,span.reverse,ln.b,rn.a,_,_,L.bracket,R.bracket,
       wide.covered.restrict le_rfl hi⟩
  intro g ctx
  exact prepared_east plan model fixed q pre high east R ctx two wide lo
    ⟨L.first,R.last,span.readable,span.reverse,ln.b,rn.a,_,_,L.bracket,R.bracket,
      wide.covered.restrict lo le_rfl⟩
end Anchor
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
