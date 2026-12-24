module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPayload
public import DCH.Unified.Merger.PhysMergerFinal.Border.Interval
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Front
import Mathlib.Tactic

/-! The search paths can be chosen simultaneously for all accessible endpoint pairs. -/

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

def CanRun (job : Work root I J K G u b flip p xs h f src out) (τ : Params) (u w : Loc) :=
  ¬scalarTag (floorHeap job) u.addr → ¬scalarTag (floorHeap job) w.addr →
  ∀ {v : DisjointCoreTwoPhase.State} {base : Heap} {k limit : ℕ}
    {jobs : ℕ → Refine.Job (edited job τ) (oldInner job τ) (job.x.family τ (!b))}, Contains (floorHeap job) base → v.size+1 ≤ limit →
    demand base job.data b (edited job τ) ≤ limit →
    Request job.data b (floorHeap job) base τ v u w (Reverse.table job τ) k jobs →
    (Bool → Update.Query) → ∀ (a b' : Contact.Bank) (z : Forward.Aux) (r : Forward.Scratch),
    ∃ o n i ys, (Border.execute b).Runs (Forward.load v a b' z r) o n limit ∧
      Solved job.data b τ (jobs i) k o ys n (Reverse.table job τ) base

structure Dispatch (job : Work root I J K G u b flip p xs h f src out) (τ : Params) : Prop where
  geometry : TwoPhaseEngine.Cursor.Model job.data (!b) τ (oldInner job τ) (job.x.family τ (!b))
  scan : ∃ loc, Ribbon.Scanner job.data b τ (floorHeap job) (edited job τ) (oldInner job τ) (job.x.family τ (!b)) loc
  send : ∀ u ∈ job.data.lane (!b), ∀ w ∈ job.data.lane (!b), CanRun job τ u w

theorem can_run (legal : J.Legal)
    (mu : u₁ ∈ static) (mw : u₂ ∈ static) :
    ∀ᶠ τ in levels, CanRun job τ u₁ u₂ := by
  by_cases start : scalarTag (floorHeap job) u₁.addr
  · exact Eventually.of_forall fun _ h => (h start).elim
  by_cases finish : scalarTag (floorHeap job) u₂.addr
  · exact Eventually.of_forall fun _ _ h => (h finish).elim
  obtain ⟨lo,hi,route⟩ := find_route (sd:=b) (physical (floor_support job) _) mu mw start finish radius
  have inj : Forward.Unique (job.data.lane (!b)) :=
    fun m n same => List.inj_on_of_nodup_map (job.post.lanes _).unique m n same
  filter_upwards [Border.access (floor_support job) legal,route.cover] with τ info cover
  obtain ⟨geom,loc,path,data⟩ := info
  intro _ _ v base k limit jobs inc room cap ask search a d z r
  obtain ⟨⟨l,d',vs,handle,phi,g,p,q,s,rfl⟩,cells,⟨u',w',c,e,low,high,span⟩,
    west,east,fr⟩ := ask
  obtain ⟨reach,width⟩ := cover (Border.target b 0 l d' vs handle phi g p q s) geom
    data.clipped.1 inj low high span west east
  obtain ⟨o,i,ys,n,run,out,pay⟩ := execute_runs (W:=sharpWindows _ _)
    data path inj inc cells route reach room cap search fr a d z r
  exact ⟨o,_,i,ys,run,solved out pay (cells i) span width⟩

theorem dispatch (legal : J.Legal) :
    ∀ᶠ τ in levels, Dispatch job τ := by
  have all : ∀ᶠ τ in levels, ∀ u ∈ static, ∀ w ∈ static, CanRun job τ u w :=
    (eventually_all_finite (job.data.lane (!b)).finite_toSet).mpr fun _ m =>
      (eventually_all_finite (job.data.lane (!b)).finite_toSet).mpr fun _ n =>
        can_run legal m n
  filter_upwards [Border.access (floor_support job) legal,all] with τ info send
  obtain ⟨geom,loc,_,data⟩ := info
  exact ⟨geom,⟨loc,data⟩,send⟩

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
