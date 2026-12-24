module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenTwins
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenUnilateral
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorInput
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenWingMarks
import Mathlib.Tactic

/-! Realize separate opening sweeps with their geometric replacements. -/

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
set_option maxHeartbeats 160000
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

include model fixed in
theorem left_runs
    (pre : Preconditions job τ) (sg : Anchor.Signs job τ)
    (step : PaintedStep first)
    (low : lowCell) (flag : Boundary.west first.pass.ctx.w = true)
    (side : Pull.Retrieved q false low.data.second low.data.first τ slabLeft.1 ln)
    (rim : Rim job τ div addr e test)
    (wide : Span job τ low.data.start (.equality e) slabLeft.1 e.point.1)
    (last : q.output.heap.lookup job.hi.addr = some metal)
    (active : WingChain.Pending q g [low.data.second,low.data.first])
    (stock : WingChain.Input job [low.data.second,low.data.first])
    (src : SourceArgs job (reg ∘ image) addr)
    (hold : held (reg ∘ image) false low.data.second low.data.first ln)
    (search : Bool → Update.Query) (A : Scratch) :
    ∃ v ys n, Result first g reg [low.data.second,low.data.first] ys (single image b false)
      (outPorts M) A v n ∧
      Second.marked τ [low.data.second,low.data.first] ⊆ Second.marked τ ys ∧
      Fuse.Replacement τ low.data.start (.equality e) newTable ys := by
  obtain ⟨c,same,_,input⟩ := west_arc plan model fixed q pre low flag side rim wide
  have go {gh} (ctx : MachineArc.Scope q gh low.data.first) :=
    Anchor.prepared_left plan model fixed q pre low flag side ctx rim same wide
  obtain ⟨o,ys,n,call,left,firstRows⟩ :=
    fire_runs q active stock pre (reg:=reg) (image:=image) rfl src hold rim side last input search A.pulse
  rw [← Nat.add_zero (MachineArc.loading image + n)] at call
  obtain ⟨v,z,t,k,run,right,reset,_,ends,rows⟩ :=
    cycle_runs q (ys:=ys) (c:=c) (extra:=0) (oldRows:=[low.data.second]) (reg:=reg) (image:=image)
      (sideHeap:=o.heap) (after:=o) (time:=n) (legalLeft:=true) (legalRight:=false)
      active stock pre sg rfl src hold (by decide) call left firstRows go search A.reset A.last
  refine ⟨v,z ++ ys,_,⟨run,reset,ends,rows,?_⟩,west_marks plan low flag same (guard_rows right) ys,(guard_rows right).append (arc_rows left)⟩
  apply Paid.cycle (east:=false) left right (go (MachineArc.scope q _)) model step (.inl rfl)
  simp [westSite,eastSite,Arc.cost_dummy,archiveReserve]

include model fixed in
theorem right_runs
    (pre : Preconditions job τ) (sg : Anchor.Signs job τ)
    (step : PaintedStep first)
    (high : highCell) (flag : Boundary.east first.pass.ctx.w = true)
    (side : Pull.Retrieved q true high.data.first high.data.second τ slabRight.1 rn)
    (rim : Rim job τ div addr e test)
    (wide : Span job τ (.equality e) high.data.stop e.point.1 slabRight.1)
    (last : q.output.heap.lookup job.hi.addr = some metal)
    (active : WingChain.Pending q g [high.data.first,high.data.second])
    (stock : WingChain.Input job [high.data.first,high.data.second])
    (src : SourceArgs job (reg ∘ image) addr)
    (hold : held (reg ∘ image) true high.data.first high.data.second rn)
    (search : Bool → Update.Query) (A : Scratch) :
    ∃ v ys n, Result first g reg [high.data.first,high.data.second] ys (single image b true)
      (outPorts M) A v n ∧
      Second.marked τ [high.data.first,high.data.second] ⊆ Second.marked τ ys ∧
      Fuse.Replacement τ (.equality e) high.data.stop newTable ys := by
  obtain ⟨c,same,_,input⟩ := east_arc plan model fixed q pre high flag side rim wide last
  have go {gh} (ctx : MachineArc.Scope q gh high.data.second) :=
    Anchor.prepared_right plan model fixed q pre high flag side ctx rim same wide
  obtain ⟨o,ys,n,call,left,firstRows⟩ :=
    fire_runs q active stock pre (reg:=reg) (image:=image) rfl src hold rim side last input search A.pulse
  rw [← Nat.add_zero (MachineArc.loading image + n)] at call
  obtain ⟨v,z,t,k,run,right,reset,_,ends,rows⟩ :=
    cycle_runs q (ys:=ys) (c:=c) (extra:=0) (oldRows:=[high.data.first]) (reg:=reg) (image:=image)
      (sideHeap:=o.heap) (after:=o) (time:=n) (legalLeft:=false) (legalRight:=true)
      active stock pre sg rfl src hold (by decide) call left firstRows go search A.reset A.last
  refine ⟨v,ys ++ z,_,⟨run,reset,ends,rows,?_⟩,east_marks plan high flag same (guard_rows right) ys,(arc_rows left).append (guard_rows right)⟩
  apply Paid.cycle (east:=true) left right (go (MachineArc.scope q _)) model step (.inr rfl)
  simp [westSite,eastSite,Arc.cost_dummy,archiveReserve]

end SideRun
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
