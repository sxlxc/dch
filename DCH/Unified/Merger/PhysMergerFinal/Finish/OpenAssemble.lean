module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPrepare
import Mathlib.Tactic

/-! The east and joined arcs use the live predecessor of the packet's right endpoint. -/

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

include model fixed

theorem east_arc (pre : Preconditions job τ)
    (high : highCell) (active : Boundary.east first.pass.ctx.w = true)
    (side : Pull.Retrieved q true high.data.first high.data.second τ slabRight.1 rn)
    (rim : Rim job τ g addr e test)
    (wide : Span job τ (.equality e) high.data.stop e.point.1 slabRight.1)
    (last : q.output.heap.lookup job.hi.addr = some metal) :
    ∃ c : newVertex, c.origin = high.shield.origin ∧ c.left = high.shield.left ∧
      PreparedArc job τ false true (revise q.output.heap true high.data.first rn test)
        (dummy (edge true high.data.first rn test)) high.data.first
        (packetR job τ e.point.1) (.equality e) (.selected c)
        test.a rn.b (.ptr test.c.addr) (metal 3) := by
  have old := side.stock.edge
  have row := source_rows side.stock side.stroke
  have m := right_present plan model fixed high
  have present : high.data.first ∈ History.plain job.x b :=
    plan.inside.2 (by simp only [high.data.source];simp)
  have nd := (List.nodup_append.mp (simple_ids pre.actual pre.edit m)).2.1
  have hit := edge_matches rim true high.data.first rn
  obtain ⟨c,same,ray,task⟩ := Arc.right_recipe plan model high active rim.current wide pre.live old hit
  refine ⟨c,same,ray,task,single q pre.actual pre.edit m old row,legible_edge rim row,
    legible_selected pre.origin (origin pre.clear present).hi task.hi (desc_stored row nd old.hi),
    stand_east plan q pre.dispatch high side rim same wide,?_⟩
  intro base ok
  obtain ⟨r,rd,seg⟩ := (paths first rim ok pre.legal).2
  have mv := (endpoints job).2
  have same := (ok _ _ mv).1.trans ((intact q _ _ mv).1.symm.trans last)
  cases Option.some.inj (rd.symm.trans same)
  exact seg

theorem joined_arc (pre : Preconditions job τ)
    (low : lowCell) (west : Boundary.west first.pass.ctx.w = true)
    (high : highCell) (east : Boundary.east first.pass.ctx.w = true)
    (left : Pull.Retrieved q false low.data.second low.data.first τ slabLeft.1 ln)
    (right : Pull.Retrieved q true high.data.first high.data.second τ slabRight.1 rn)
    (wide : Span job τ low.data.start high.data.stop slabLeft.1 slabRight.1)
    (last : q.output.heap.lookup job.hi.addr = some metal) :
    ∃ c d : newVertex, c.origin = low.shield.origin ∧ d.origin = high.shield.origin ∧
      c.right = low.shield.right ∧ d.left = high.shield.left ∧
      PreparedArc job τ true true q.output.heap low.data.second high.data.first
        (frontSource job.post).patch.fresh (.selected c) (.selected d)
        ln.a rn.b (.ptr job.lo.addr) (metal 3) := by
  have one := left.stock.edge
  have two := right.stock.edge
  have m := left_present plan model fixed low
  have n := right_present plan model fixed high
  have present : low.data.second ∈ History.plain job.x b :=
    plan.inside.1 (by simp only [low.data.source];simp)
  have after : high.data.first ∈ History.plain job.x b :=
    plan.inside.2 (by simp only [high.data.source];simp)
  obtain ⟨c,d,same,other,ray,ray',task⟩ :=
    Arc.together plan model low west high east wide pre.live one two
  refine ⟨c,d,same,other,ray,ray',task,
    reserve_join q pre.actual pre.edit m n (wing_distinct plan low high) one two,
    legible_selected pre.origin (origin pre.clear present).lo task.lo one.lo,
    legible_selected pre.origin (origin pre.clear after).hi task.hi two.hi,
    stand_both plan q pre.dispatch low high left right same other wide,?_⟩
  intro base ok
  obtain ⟨r,rd,seg⟩ := whole ok pre.legal
  have mv := (endpoints job).2
  have same := (ok _ _ mv).1.trans ((intact q _ _ mv).1.symm.trans last)
  cases Option.some.inj (rd.symm.trans same)
  exact seg

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
