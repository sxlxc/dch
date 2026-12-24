module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSidePrice
import Mathlib.Tactic

/-! Pair consecutive side routines and merge their resource guarantees. -/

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

structure Scratch where
  pulse : Pad Device
  reset : Pad Anchor.Device
  last : Pad 16

def stage (r : Pad M) (p : Scratch) (g : Heap) := board r p.pulse p.reset p.last g

structure Result (first : First a target elapsed τ) (g : Heap) (r : Pad M)
    (old new : List SiteData) (prog : Routine (WidthOut M) 10) (p : Ports (WidthOut M))
    (x : Scratch) (t : Store (WidthOut M) 10) (n : ℕ) : Prop where
  run : prog.Runs (stage r x g) t n (g.keys.card + 2*MachineArc.allowance I xs)
  same : t.reg ∘ prior M = r
  read : p.Reads t.reg new new
  rows : BlockRows g t.heap (claim old) [] new new
  paid : Paid first old new n

def empty (image : SourceMap M) := Ports.raw (prior M (image 51)) (prior M (image 51))

theorem empty_runs (first : First a target elapsed τ) (g : Heap) (r : Pad M)
    (image : SourceMap M) (zero : r (image 51) = .nil) (x : Scratch) :
    Result first g r [] [] (Routine.skip _ _) (empty image) x (stage r x g) 0 := by
  have same : (stage r x g).reg ∘ prior M = r := by
    funext i
    exact (Banks.left_reg ..).trans ((Banks.left_reg ..).trans (Banks.left_reg ..))
  have nil_ := (congrFun same (image 51)).trans zero
  refine ⟨(Routine.skip_runs _).mono le_rfl (Nat.le_add_right ..),same,
    ⟨nil_,nil_,nil_,nil_⟩,?_,.mk .nil ?_⟩
  · refine ⟨Swap.none g [] (by simp) .nil,
      .refl _,by simp,empty_chain g 0 1,empty_chain g 0 1,empty_chain g 7 8⟩
  intro z
  have zero_ := OpenBudget.nil first z
  exact zero_.raise (n:=0) (v:=0) (Nat.zero_le _) le_rfl (Nat.zero_le _) (by decide)

abbrev Both (M : ℕ) := WidthOut (WidthOut M)
def entryBoard (r : Pad M) (x y : Scratch) (g : Heap) := stage (stage r x g).reg y g
def prior₂ (M : ℕ) := prior (WidthOut M) ∘ prior M
def together (nil_ : Fin M) (front : Routine (WidthOut M) 10)
    (back : Routine (Both M) 10) :=
  Routine.seq (prior₂ M nil_) (((front.bank Device).bank Anchor.Device).bank 16) back

variable {lp : Routine (WidthOut M) 10} {rp : Routine (Both M) 10}
  {pL : Ports (WidthOut M)} {pR : Ports (Both M)}
  {lOld rOld lNew rNew : List SiteData}
  {next : Store (WidthOut M) 10} {v₀' : Store (Both M) 10}
  {A B : Scratch} {j₀ j₁ : ℕ}

structure PairResult (first : First a target elapsed τ) (g : Heap) (r : Pad M)
    (lOld rOld lNew rNew : List SiteData) (prog : Routine (Both M) 10)
    (pL pR : Ports (Both M)) (A B : Scratch)
    (t : Store (Both M) 10) (n : ℕ) : Prop where
  run : prog.Runs (entryBoard r A B g) t n (g.keys.card + 4*MachineArc.allowance I xs)
  same : t.reg ∘ prior₂ M = r
  left : pL.Reads t.reg lNew lNew
  right : pR.Reads t.reg rNew rNew
  rows : ∃ middle, BlockRows g middle (claim lOld) [] lNew lNew ∧
    BlockRows middle t.heap (claim rOld) [] rNew rNew
  origin : Sources job τ (lNew ++ rNew)
  budget : ∀ x, OpenBudget first x (archiveReserve (lOld ++ rOld)) (lNew ++ rNew)
    n (sideRate + sideRate + 1) 228

theorem join (nil_ : Fin M)
    (left : Result first g reg lOld lNew lp pL A next j₀)
    (right : Result first next.heap next.reg rOld rNew rp pR B v₀' j₁) :
    PairResult first g reg lOld rOld lNew rNew (together nil_ lp rp)
      (pL.map (prior (WidthOut M))) pR A B v₀' (j₀ + 1 + j₁) := by
  have front := Routine.bank_runs _ B.last
    (Routine.bank_runs _ B.reset (Routine.bank_runs _ B.pulse left.run))
  have go := Routine.seq_runs (prior₂ M nil_) front right.run
  have fit : next.heap.keys.card ≤ g.keys.card + 2 * MachineArc.allowance I xs :=
    left.run.output_size
  refine ⟨go.mono ?_ ?_,?_,left.read.pull right.same,right.read,⟨_,left.rows,right.rows⟩,
    .append left.paid.origin right.paid.origin,?_⟩
  · omega
  · omega
  · funext i
    exact (congrFun right.same _).trans (congrFun left.same _)
  intro z
  rw [show archiveReserve (lOld ++ rOld) = archiveReserve lOld + archiveReserve rOld
    by simp [archiveReserve],show j₀ + 1 + j₁ = 1 + (j₀ + j₁) by omega]
  exact ((left.paid.budget z).append (right.paid.budget z)).overhead 1

end SideRun
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
