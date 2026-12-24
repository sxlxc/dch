module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorSeal
import Mathlib.Tactic

/-! Prepare either outer cell from the same interval and brackets as its adjacent arc. -/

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

theorem prepared_west (pre : Preconditions job τ) (low : lowCell)
    (active : Boundary.west first.pass.ctx.w = true)
    (side : Pull.Retrieved q false low.data.second low.data.first τ slabLeft.1 ln)
    (ctx : MachineArc.Scope q g low.data.first)
    (same : c.origin = low.shield.origin)
    (wide : Span job τ low.data.start p₂ c' e') (limit : c.origin.1 ≤ p₂.point.1)
    (guards : GuardsAt job τ u₁ u₂ low.data.start.point.1 c.origin.1) :
    Prepared job τ g low.data.first false ln.b c low.data.start (.selected c) u₁ u₂ := by
  obtain ⟨start,hit,seg⟩ := anchor_west plan model low active same wide limit
  obtain ⟨⟨pre₁,eq⟩,one,_⟩ := plan.left_source model fixed low
  have mem : low.data.first ∈ job.data.both := Boundary.on_side job (by simp [eq]) one
  have old : low.data.first ∈ History.plain job.x b :=
    plan.inside.1 (by simp only [low.data.source];simp)
  have place : c.origin.1 ∈ Icc low.data.start.point.1 c.origin.1 := ⟨seg.sorted.1.le,le_rfl⟩
  have stock := stocked (east:=false) pre mem old ctx side.stock.wing hit
  have key := Arc.keys (west_preserved plan model low active).1.2 (pre.real seg).1
  refine ⟨stock,?_,path_west plan model fixed q pre.dispatch low side same seg.sorted,
    (discretize_innerSpan (T:=oldInner job τ) (H:=job.x.family τ (!b)) _).mp
      (seg.model.outerSpan _ place),guards,seg,key,fun w f => ⟨hit,f⟩,?_⟩
  · obtain ⟨kind,org,l,lk,_⟩ := low.data.one.high
    exact ⟨l,make_aim pre (origin pre.clear old).hi (org.trans same.symm)
      (seg.span _ place) mem lk kind⟩
  intro l d lo hi
  exact anchor_guards first.pass.ctx.fr.shrink low.data.anchor low.data.one.points
    (pre.live _ old).2 low.data.one.low low.data.one.high start
    (.selected _ _ same.symm) seg lo hi key

include model fixed

theorem prepared_east (pre : Preconditions job τ) (high : highCell)
    (active : Boundary.east first.pass.ctx.w = true)
    (side : Pull.Retrieved q true high.data.first high.data.second τ slabRight.1 rn)
    (ctx : MachineArc.Scope q g high.data.second)
    (same : c.origin = high.shield.origin)
    (wide : Span job τ p₁ high.data.stop c' e') (limit : p₁.point.1 ≤ c.origin.1)
    (guards : GuardsAt job τ u₁ u₂ c.origin.1 high.data.stop.point.1) :
    Prepared job τ g high.data.second true rn.a c (.selected c) high.data.stop u₁ u₂ := by
  obtain ⟨start,hit,seg⟩ := anchor_east plan model high active same wide limit
  obtain ⟨⟨pre₁,eq⟩,_,one⟩ := plan.right_source model fixed high
  have mem : high.data.second ∈ job.data.both := Boundary.on_side job (by simp [eq]) one
  have old : high.data.second ∈ History.plain job.x b :=
    plan.inside.2 (by simp only [high.data.source];simp)
  have place : c.origin.1 ∈ Icc c.origin.1 high.data.stop.point.1 := ⟨le_rfl,seg.sorted.1.le⟩
  have stock := stocked (east:=true) pre mem old ctx side.stock.wing hit
  have key := Arc.keys (east_preserved plan model high active).2.2 (pre.real seg).1
  refine ⟨stock,?_,path_east plan model fixed q pre.dispatch high side same seg.sorted,
    (discretize_innerSpan (T:=oldInner job τ) (H:=job.x.family τ (!b)) _).mp
      (seg.model.outerSpan _ place),guards,seg,key,fun w f => ⟨f,hit⟩,?_⟩
  · obtain ⟨kind,org,l,lk,_⟩ := high.data.two.low
    exact ⟨l,make_aim pre (origin pre.clear old).lo (org.trans same.symm)
      (seg.span _ place) mem lk kind⟩
  intro l d lo hi
  exact anchor_guards first.pass.ctx.fr.shrink high.data.anchor high.data.two.points
    (pre.live _ old).2 high.data.two.low high.data.two.high
    (.selected _ _ same.symm) start seg lo hi key
end Anchor
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
