module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenFulfill
import Mathlib.Tactic

/-! Both bracket locators are visible and paid for by the previously charged span. -/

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

theorem crossed {u v : Loc} {eq : EdgeEquality S (oldInner job τ) (job.x.family τ (!b))}
    (drv : Dispatch job τ) (mu : u ∈ static) (mv : v ∈ static)
    (adj : Adjacent (upperVertices (oldInner job τ)) (u.eval τ) (v.eval τ))
    (seg : eq.point ∈ _root_.segment ℝ (u.eval τ) (v.eval τ)) :
    ¬scalarTag (floorHeap job) u.addr ∧ ¬scalarTag (floorHeap job) v.addr :=
  readable (e₀:=eq) (physical (floor_support job) _) drv.geometry mu mv adj seg

theorem Rim.accessible (now : Rim job τ g addr e test) (drv : Dispatch job τ) :
    ¬scalarTag (floorHeap job) test.a.addr ∧ ¬scalarTag (floorHeap job) test.b.addr :=
  crossed (eq:=e) drv now.first.1 now.first.2 now.bracket.edge now.along

theorem left_starts (drv : Dispatch job τ) (low : lowCell)
    (side : Pull.Retrieved q false low.data.second low.data.first τ slabLeft.1 ln) :
    ¬scalarTag (floorHeap job) ln.a.addr ∧ ¬scalarTag (floorHeap job) ln.b.addr := by
  obtain ⟨_,_,l,ml,adj,seg⟩ := low.data.two.high
  have eq : low.data.second.hi.line = some ln := side.stroke
  cases Option.some.inj (eq.symm.trans ml)
  exact crossed (eq:=low.guard_) drv side.first side.last adj seg

theorem right_starts (drv : Dispatch job τ) (high : highCell)
    (side : Pull.Retrieved q true high.data.first high.data.second τ slabRight.1 rn) :
    ¬scalarTag (floorHeap job) rn.a.addr ∧ ¬scalarTag (floorHeap job) rn.b.addr := by
  obtain ⟨_,_,l,ml,adj,seg⟩ := high.data.one.low
  have eq : high.data.first.lo.line = some rn := side.stroke
  cases Option.some.inj (eq.symm.trans ml)
  exact crossed (eq:=high.guard_) drv side.first side.last adj seg

theorem low_column (low : lowCell) (same : c.origin = low.shield.origin) :
    low.data.start.point.1 ≤ c.origin.1 := by
  rw [same,low.data.fixed]
  exact low.data.anchor.order.1.le

theorem high_column (high : highCell) (same : d'.origin = high.shield.origin) :
    d'.origin.1 ≤ high.data.stop.point.1 := by
  rw [same,high.data.fixed]
  exact high.data.anchor.order.1.le

theorem stand_west (drv : Dispatch job τ) (low : lowCell)
    (side : Pull.Retrieved q false low.data.second low.data.first τ slabLeft.1 ln)
    (rim : Rim job τ g addr e test) (same : c.origin = low.shield.origin)
    (wide : Span job τ low.data.start (.equality e) slabLeft.1 e.point.1) :
    GuardsAt job τ ln.a test.b c.origin.1 e.point.1 :=
  ⟨side.first,rim.first.2,(left_starts plan q drv low side).1,(rim.accessible drv).2,
    ln.b,test.a,_,_,side.bracket,rim.bracket,
      wide.covered.restrict (low_column plan low same) le_rfl⟩

theorem stand_east (drv : Dispatch job τ) (high : highCell)
    (side : Pull.Retrieved q true high.data.first high.data.second τ slabRight.1 rn)
    (rim : Rim job τ g addr e test) (same : c.origin = high.shield.origin)
    (wide : Span job τ (.equality e) high.data.stop e.point.1 slabRight.1) :
    GuardsAt job τ test.a rn.b e.point.1 c.origin.1 :=
  ⟨rim.first.1,side.last,(rim.accessible drv).1,(right_starts plan q drv high side).2,
    test.b,rn.a,_,_,rim.bracket,side.bracket,
      wide.covered.restrict le_rfl (high_column plan high same)⟩

theorem stand_both (drv : Dispatch job τ) (low : lowCell) (high : highCell)
    (left : Pull.Retrieved q false low.data.second low.data.first τ slabLeft.1 ln)
    (right : Pull.Retrieved q true high.data.first high.data.second τ slabRight.1 rn)
    (same : c.origin = low.shield.origin) (other : d'.origin = high.shield.origin)
    (wide : Span job τ low.data.start high.data.stop slabLeft.1 slabRight.1) :
    GuardsAt job τ ln.a rn.b c.origin.1 d'.origin.1 :=
  ⟨left.first,right.last,(left_starts plan q drv low left).1,(right_starts plan q drv high right).2,
    ln.b,rn.a,_,_,left.bracket,right.bracket,
      wide.covered.restrict (low_column plan low same) (high_column plan high other)⟩

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
