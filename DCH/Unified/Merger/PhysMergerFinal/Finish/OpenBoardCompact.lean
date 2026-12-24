module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardBind
import Mathlib.Tactic

/-! Operate directly inside the populated packet bank and a scratch bank for the archive detach. -/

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
variable {metal : TieBookWrapper.Row} {start : Word}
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

variable {z : SiteData} {otherReg : Pad 124} {v : Board.Memory}
  {lead tail_ : List SiteData} {spare : Pad DeviceWidth} {charge : ℕ}


open BackPrep (Source)
abbrev Compact := DeviceWidth + 124

def reclaim (i : Fin 124) : Source DeviceWidth :=
  .copy (packet (argIx (if i = 5 then 7 else if i = 6 then 6 else 31)))

def restage (l r : Bool) : Routine Compact 10 :=
  Mount.filled (Function.Embedding.refl _) (packet (scanIx 0)) reclaim (Margin.detach l r)

def mounted (b l r : Bool) : Routine Compact 10 :=
  .seq (Fin.castAdd 124 (packet (scanIx 0))) ((program b l r).bank 124) (restage l r)


theorem restage_runs {state : ArchivePath.State} (same : v.reg ∘ packet = q.packet)
    (run : (Margin.detach left right).Runs (loadOld q v otherReg) state 4128 v.size) :
    (restage left right).Runs (v.extend otherReg)
      (Banks.store v.reg state.reg state.heap) (247 + 1 + 4128) v.size := by
  have eq : loadOld q v otherReg =
      ⟨Mount.values (Function.Embedding.refl _) reclaim v.reg otherReg,v.heap⟩ := by
    apply (Store.mk.injEq ..).mpr
    refine ⟨?_,rfl⟩
    funext i
    refine (Mount.values_get (Function.Embedding.refl _) (getOld N) (context q v) otherReg i).trans
      (Eq.trans ?_ (Mount.values_get (Function.Embedding.refl _) reclaim v.reg otherReg i).symm)
    exact (Banks.left_reg q.output.reg v.reg v.heap
      (bundle N (argIx (if i = 5 then 7 else if i = 6 then 6 else 31)))).trans
      (congrFun same _).symm

  have nil_ : v.reg (packet (scanIx 0)) = .nil := (congrFun same _).trans (q.stamp 0)
  rw [eq] at run
  have fired := Mount.filled_runs (Function.Embedding.refl _) (packet (scanIx 0)) reclaim
    (Margin.detach left right) nil_ run
  rw [Mount.toll _ reclaim (fun i => .inr ⟨_,rfl⟩),
    max_eq_right (show v.heap.keys.card ≤ v.size from le_rfl)] at fired
  exact fired

theorem pack_eq (valid : spare ∘ packet = q.packet) :
    Mount.values entry (input N) q.output.reg spare = spare := by
  funext i
  by_cases hit : ∃ j, entry j = i
  · obtain ⟨j,rfl⟩ := hit
    exact (Mount.values_get entry (input N) q.output.reg spare j).trans (congrFun valid j).symm
  exact RegisterMap.outside _ _ _ (fun j m => hit ⟨j,m⟩)

theorem mounted_runs {state : ArchivePath.State}
    (eq : (prepare q.packet buff q.output.heap).reg = spare)
    (same : v.reg ∘ packet = q.packet)
    (run : (program b left right).Runs (prepare q.packet buff q.output.heap) v k limit)
    (final_ : (Margin.detach left right).Runs (loadOld q v otherReg) state 4128 v.size) :
    (mounted b left right).Runs (Banks.store spare otherReg q.output.heap)
      (Banks.store v.reg state.reg state.heap) (padFee+k) limit := by
  subst spare
  have one := Routine.bank_runs _ otherReg run
  have both := Routine.seq_runs (Fin.castAdd 124 (packet (scanIx 0))) one
    (restage_runs q same final_)
  refine both.mono ?_ (max_le le_rfl run.output_size)
  unfold padFee
  omega
end Board

end SideRun
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
