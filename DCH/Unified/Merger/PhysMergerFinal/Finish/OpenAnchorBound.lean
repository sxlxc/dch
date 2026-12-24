module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorOutcome
import Mathlib.Tactic

/-! Find the exposed locators at the equality and count the probes to the shield. -/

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

def Signs (job : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  ∀ v ∈ job.data.lane b, ∀ z ∈ job.data.lane (!b), Exact.XSign true (Exact.point v) τ z

theorem signs (job : Work root I J K G u b flip p xs h f src out) :
    ∀ᶠ τ in levels, Signs job τ := Wing.pivot_signs _ _

theorem surface (drv : Dispatch job τ) :
    Ribbon.Surface job.data (!b) (floorHeap job) τ (oldInner job τ) (job.x.family τ (!b)) := by
  obtain ⟨_,scan⟩ := drv.scan
  exact scan.clipped.1


theorem endpoints {u v : Loc}
    {eq : EdgeEquality S (oldInner job τ) (job.x.family τ (!b))}
    (drv : Dispatch job τ) (mu : u ∈ static) (mv : v ∈ static)
    (adj : Adjacent (upperVertices (oldInner job τ)) (u.eval τ) (v.eval τ))
    (seg : eq.point ∈ _root_.segment ℝ (u.eval τ) (v.eval τ)) :
    Ribbon.Exposed static u ∧ Ribbon.Exposed static v := by
  have link : DisjointCoreCreate.Bridge.Consecutive static u v := pair drv.geometry.chain mu mv adj
  by_cases same : u.shortcut = v.shortcut
  · have clear : u.shortcut = none := by
      by_contra bad
      exact uncovered (e₀:=eq) (physical (floor_support job) _) drv.geometry mu mv seg bad same
    exact ⟨.inl clear,.inl (same.symm.trans clear)⟩
  exact ⟨.inr ⟨v,.inl link,Ne.symm same⟩,.inr ⟨u,.inr link,same⟩⟩

structure Path (job : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (east : Bool) (v : Loc) (c : PointCertificate (edited job τ) (oldInner job τ)
      (job.x.family τ (!b))) : Prop where
  source : v ∈ job.data.lane (!b)
  exposed : Ribbon.Exposed (job.data.lane (!b)) v
  side : Wing.Before east (v.eval τ) c.origin.1
  price : Wing.Budget east (Ribbon.reps job.data (!b) τ) ∅ (v.eval τ) c.origin.1 37
  beam : Ribbon.budget (!east) c ≤ 16

theorem beam {l r : ℝ} {a : PointCertificate S T H} {back : Bool}
    (width : DCH.Merger.closedColumns (UpperChain (discretize T H)) l r ≤ 16)
    (scope : ∀ p : Point, p.1 ∈ Ioo a.left.1 a.right.1 →
        Ribbon.axis back a.origin.1 < Ribbon.axis back p.1 → p.1 ∈ Icc l r) :
    Ribbon.budget back a ≤ 16 := by
  rw [DCH.Merger.closedColumns,List.countP_eq_length_filter] at width
  refine (Finset.card_le_card ?_).trans ((List.toFinset_card_le _).trans width)
  intro p m
  obtain ⟨mem,zone⟩ := Finset.mem_filter.mp m
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨List.mem_toFinset.mp mem,decide_eq_true (scope _ zone.1 zone.2)⟩)
end Anchor
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
