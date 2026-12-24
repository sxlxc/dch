module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardOne
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardBoth
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardWindow
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAligned
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSpans
import Mathlib.Tactic

/-! Construct a run for each geometric branch of the boundary action. -/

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

open MachineArc (Signals Inputs124 InputF CopyRegs SourceMap Device Width)
open WingChain
namespace SideRun
variable {M : ℕ} {image : SourceMap M} {reg : Fin M → Word}

variable {a₁ : Inputs124} {a₂ : InputF} {st₀ : ArchivePath.State}

variable {t : Forward.Memory} {ys : List SiteData} {time : ℕ}

open BackPrep (Source)
variable {inv : Signals} {ah : CopyRegs} {arc guard : SiteData}

variable {line : Line} {i : ℕ}

variable {tag : Word} {pad : Fin R_tp → Word} {blank : Fin MachineArc.Width → Word}

variable {after : Store Device 10}

variable {anchor : SiteData} {o : Store Anchor.Device 10} {zs : List SiteData}
  {oldRows : List SiteData} {pair : Fin 2 → Word} {p₃ p₄ : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))}
  {inbox : Pad (Loaded M)} {sideHeap : Heap}

open MachineArc (held SourceArgs)

variable {A B : Scratch}

namespace Board
variable {regs : Pad beginWidth} {buff : Extra} {br : Branch beginWidth} {z₀ : Store (Both beginWidth) 10}
  {lo₂ hi₂ : List SiteData} {cut : List SiteData}
local notation "staRows" => q.pass.result.sta
local notation "editRows" => q.pass.result.edit
local notation "mixedRows" => (q.pass.result.fresh.map Prod.snd)
local notation "coreIds" => List.flatMap SiteData.ids (staRows ++ editRows)

open Traversal (available)

open Indexing.Old
variable {left right : Bool} {other : SiteData} {ids : List ℕ}
  {v₁ : Board.Memory} {a₀ b₀ : ℝ}

variable (pre : Preconditions job τ) (sg : Anchor.Signs job τ)
  (check : Bridge.Searches job events div) (signs : Signs job τ)
  (triples : NoThreeCollinear (oldOuter job τ ∪ edited job τ : Finset Point))
  (step : PaintedStep first) (search : Bool → Update.Query)



include model fixed pre q in
theorem west_window (low : lowCell) :
    Window job true false low.data.first low.data.second low.data.first low.data.first := by
  obtain ⟨_,_,_,sub⟩ := left_ready plan model fixed q pre low
  refine ⟨fun _ => plan.left_source model fixed low,fun h => by contradiction,
    fun _ m => sub ?_, ((low_supply plan model fixed low).perm (List.Perm.swap _ _ _)).plain⟩
  change _ ∈ [low.data.first,low.data.second] at m
  simpa [or_comm] using m

include model fixed pre q in
theorem east_window (high : highCell) :
    Window job false true high.data.second high.data.second high.data.first high.data.second := by
  obtain ⟨_,_,_,sub⟩ := right_ready plan model fixed q pre high
  exact ⟨fun h => by contradiction,fun _ => plan.right_source model fixed high,
    sub,(high_supply plan model fixed high).plain⟩

include model fixed pre q in
theorem both_window (low : lowCell) (high : highCell) :
    Window job true true low.data.first low.data.second high.data.first high.data.second := by
  have left_ := west_window plan model fixed q pre low
  have right_ := east_window plan model fixed q pre high
  refine ⟨left_.left,right_.right,?_,((full_supply plan model fixed low high).perm
    (List.Perm.swap _ _ _)).plain⟩
  intro z hz
  exact (List.mem_append.mp hz).elim (fun h => left_.members h) (fun h => right_.members h)

include model fixed pre sg check signs triples step search in
theorem cases_run
    {ll rr : Bool} {lx rx : Option Point} {ys zs : List SiteData}
    {core whole : List (HeldSegment (oldInner job τ) (job.x.family τ (!b)) (Reverse.table job τ))}
    (piece : Choices τ (oldInner job τ) (job.x.family τ (!b))
      (storedRows (UpperChain ((painted τ I K).side b).toFinset) rfl)
      (Reverse.table job τ) slabLeft slabRight ll rr lx rx ys zs core whole)
    (act : ll || rr)
    (fw : Boundary.west first.pass.ctx.w = ll)
    (fe : Boundary.east first.pass.ctx.w = rr)
    (w : plan.wing.pre = ys) (v : plan.wing.post = zs)
    (l : endpoint false = lx) (r : endpoint true = rx)
    (cover : ∀ h ∈ whole, h ∈ m.middle) (buff : Extra) :
    ∃ z x w y, Window job ll rr z x w y ∧
      Receipt q first buff ll rr z x w y (fun p s => Fuse.AlignedPieces p s piece) := by
  cases piece with
  | closed => contradiction
  | left low e cells old xs =>
    subst_vars
    have wide := plan.left_span model fixed low e cells (cover _ (by simp)) l
    exact ⟨_,_,_,_,west_window plan model fixed q pre low,
      opening_left plan model fixed q pre sg check signs triples step search low fw e l wide buff⟩
  | right high e cells _ xs₀ =>
    subst_vars
    have wide := plan.right_span model fixed high e cells (cover _ (by simp)) r
    obtain ⟨t,ps,qs,n,run,out,log,pos,marks_,bracket,solved,empty_⟩ :=
      opening_right plan model fixed q pre sg check signs triples step search high fe e r wide buff
    exact ⟨_,_,_,_,east_window plan model fixed q pre high,t,ps,qs,n,run,out,log,pos,marks_,bracket,empty_,solved⟩
  | both low high e f one two xs₀ =>
    subst_vars
    have A := plan.left_span model fixed low e one (cover _ (by simp)) l
    have B := plan.right_span model fixed high f two (cover _ (by simp)) r
    exact ⟨_,_,_,_,both_window plan model fixed q pre low high,
      opening_both plan model fixed q pre sg check signs triples step search
        low fw high fe e f l r A B buff⟩
  | joined low high cells =>
    subst_vars
    have A := plan.joined_span model fixed low high cells (cover _ (by simp)) l
    exact ⟨_,_,_,_,both_window plan model fixed q pre low high,
      opening_joined plan model fixed q pre sg check signs triples step search low fw high fe l A buff⟩

end Board

end SideRun
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
