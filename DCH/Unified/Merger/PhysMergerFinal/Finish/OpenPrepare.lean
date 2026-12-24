module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenStations
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenCombined
import Mathlib.Tactic

/-! The west arc from the surviving archive and the located contact forms a complete sweep input. -/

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

structure PreparedArc (job : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (left right : Bool) (g : Heap) (x w : SiteData) (rows : List Loc)
    (p q : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b)))
    (lo hi : Loc) (start finish : Word) : Prop where
  recipe : Arc.Recipe job τ left right x w rows p q
  cells : Reserved job g x w
  west : Legible job g x.lo
  east : Legible job g w.hi
  guards : GuardsAt job τ lo hi p.point.1 q.point.1
  segment : ∀ {base}, Intact job base → Candidate.Segment base start finish rows.reverse

structure Preconditions (job : Work root I J K G u b flip p xs h f src out) (τ : Params) : Prop where
  actual : Built job
  edit : PerturbedEdit I K b p xs J G flip
  legal : J.Legal
  clear : Boundaries job.x
  origin : job.a.pivot.eval τ ∉ edited job τ
  live : Available job τ
  dispatch : Dispatch job τ
  real : Real job τ

theorem arc_preconditions (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (legal : J.Legal) (clean : Boundaries job.x)
    (firm : ∀ z ∈ History.plain job.x b, Normal.Firm z.handle z.storage)
    (colors : Stamp.GuardedArchive job.x I K) :
    ∀ᶠ τ in levels, Preconditions job τ := by
  filter_upwards [no_pivot edit job,available firm colors,dispatch legal,real job legal]
    with τ p l d r
  exact ⟨actual,edit,legal,clean,p,l,d,r⟩

include model fixed

theorem left_present (low : lowCell) : low.data.second ∈ job.data.both := by
  obtain ⟨⟨pre,eq⟩,_,two⟩ := plan.left_source model fixed low
  exact Boundary.on_side job (by simp [eq]) two

theorem right_present (high : highCell) : high.data.first ∈ job.data.both := by
  obtain ⟨⟨post,eq⟩,one,_⟩ := plan.right_source model fixed high
  exact Boundary.on_side job (by simp [eq]) one

omit model fixed in
theorem wing_distinct (low : lowCell) (high : highCell) :
    low.data.second ≠ high.data.first := by
  intro same
  have a := low.data.two.low.1
  have b := high.data.one.low.1
  rw [same,b] at a
  contradiction

theorem west_arc (pre : Preconditions job τ)
    (low : lowCell) (active : Boundary.west first.pass.ctx.w = true)
    (side : Pull.Retrieved q false low.data.second low.data.first τ slabLeft.1 ln)
    (rim : Rim job τ g addr e test)
    (wide : Span job τ low.data.start (.equality e) slabLeft.1 e.point.1) :
    ∃ c : newVertex, c.origin = low.shield.origin ∧ c.right = low.shield.right ∧
      PreparedArc job τ true false (revise q.output.heap false low.data.second ln test)
        low.data.second (dummy (edge false low.data.second ln test))
        (packetL job τ e.point.1) (.selected c) (.equality e)
        ln.a test.b (.ptr job.lo.addr) (.ptr test.c.addr) := by
  have old := side.stock.edge
  have row := source_rows side.stock side.stroke
  have m := left_present plan model fixed low
  have present : low.data.second ∈ History.plain job.x b :=
    plan.inside.1 (by simp only [low.data.source];simp)
  have nd := (List.nodup_append.mp (simple_ids pre.actual pre.edit m)).2.1
  have hit := edge_matches rim false low.data.second ln
  obtain ⟨c,same,ray,task⟩ := Arc.left_recipe plan model low active rim.current wide pre.live old hit
  exact ⟨c,same,ray,task,single q pre.actual pre.edit m old row,
    legible_selected pre.origin (origin pre.clear present).lo task.lo (desc_stored row nd old.lo),
    legible_edge rim row,stand_west plan q pre.dispatch low side rim same wide,
    fun ok => (paths first rim ok pre.legal).1⟩

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
