module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenCycle
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSideSources
import Mathlib.Tactic

/-! Collect tree bill and archive-size bounds side by side. -/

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

open Traversal

def arcRate (l r : Bool) := MachineArc.rate + MachineArc.overhead l r + OpenBudget.formatPrice 57 + 1
def anchorRate := Anchor.rate + OpenBudget.formatPrice 57 + 1
def sideRate := arcRate true true + arcRate true false + arcRate false true + anchorRate + 265

structure Paid (first : First a target elapsed τ) (old result : List SiteData) (n : ℕ) : Prop where
  origin : Sources job τ result
  budget : ∀ finalX, OpenBudget first finalX (archiveReserve old) result n sideRate 114

variable {v w₀ n k₀ : ℕ} {finalX : Data}

private theorem raise (p : OpenBudget first finalX v ys n w₀ k₀)
    (amount : w₀ ≤ sideRate) (count_ : k₀ ≤ 114) :
    OpenBudget first finalX v ys n sideRate 114 :=
  p.raise (n:=0) (v:=0) (Nat.zero_le _) le_rfl amount count_

theorem Paid.guard_step
    (after_ : Anchor.Performed job τ g anchor p₁ p₂ o zs k)
    (a₁ : Anchor.Prepared job τ g anchor east u₃ c p₁ p₂ u₁ u₂)
    (geo : Cross.Model τ (painted τ I K) I job.x priorCols)
    (step : PaintedStep first) : Paid first [anchor] zs (108 + k) := by
  refine ⟨.anchor after_,fun x => ?_⟩
  obtain ⟨_,_,_,_,_,_,bound⟩ := a₁.span.range
  have p := (after_.budget (finalX:=x) bound geo step).overhead 108
  rw [show archiveReserve [anchor] = siteReserve anchor by simp [archiveReserve]]
  apply raise p _ (by decide)
  change anchorRate + 108 ≤ sideRate
  unfold sideRate
  omega

theorem Paid.cycle {n m : ℕ} {base' : Heap}
    (one : MachineArc.Performed job τ legalLeft legalRight inv g x w
      p₁ p₂ u₁ u₂ start finish after ys n)
    (two : Anchor.Performed job τ sideHeap anchor p₃ p₄ o zs m)
    (ready : Anchor.Prepared job τ base' anchor east u₃ c p₃ p₄ u₁ u₂)
    (geo : Cross.Model τ (painted τ I K) I job.x priorCols)
    (step : PaintedStep first)
    (either : legalLeft = true ∨ legalRight = true)
    (equal : archiveReserve oldRows = siteReserve x + siteReserve w + siteReserve anchor) :
    Paid first oldRows (pull east ys zs) (price n m) := by
  have orig : Sources job τ (pull east ys zs) := by
    unfold pull
    split
    · exact .append (.arc one) (.anchor two)
    exact .append (.anchor two) (.arc one)
  refine ⟨orig,fun z => ?_⟩
  obtain ⟨_,_,_,_,_,_,bound⟩ := ready.span.range
  have p := one.budget (finalX:=z) geo step
  have t := two.budget (finalX:=z) bound geo step
  have rate : arcRate legalLeft legalRight + anchorRate + 265 ≤ sideRate := by
    unfold sideRate
    cases legalLeft <;> cases legalRight <;> first | omega | simp at either
  rw [equal]
  unfold pull price
  split
  · rw [show n + m + 265 = 265 + (n + m) by omega]
    exact raise ((p.append t).overhead 265) rate (by decide)
  rw [Nat.add_comm _ (siteReserve anchor),show n + m + 265 = 265 + (m + n) by omega]
  apply raise ((t.append p).overhead 265) _ (by decide)
  change anchorRate + arcRate legalLeft legalRight + 265 ≤ sideRate
  omega

end SideRun
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
