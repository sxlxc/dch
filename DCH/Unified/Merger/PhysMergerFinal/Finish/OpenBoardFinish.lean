module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoard
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBudgetPerm
import Mathlib.Tactic

/-! Append both newly swept blocks around the stationary and edited core lists. -/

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
set_option maxHeartbeats 125000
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
variable {regs : Pad M} {buff : Extra} {br : Branch M} {z₀ : Store (Both M) 10}
  {lo₂ hi₂ : List SiteData} {cut : List SiteData}
local notation "staRows" => q.pass.result.sta
local notation "editRows" => q.pass.result.edit
local notation "mixedRows" => (q.pass.result.fresh.map Prod.snd)
local notation "coreIds" => List.flatMap SiteData.ids (staRows ++ editRows)

open Traversal (available)

def completeAt (nil_ : Fin M) (p : Fin WindowSize → Fin M) (b : Branch M) :=
  Routine.seq (saved M nil_) ((b.execute.bank 16).bank 16)
    (WingChain.program (prior₂ M nil_) b.left (WingChain.core (prior₂ M ∘ p)) b.right)

structure Stitched (q : Routed r₀ y events div initial final s a elapsed work)
    (first : First a target elapsed τ) (v : Pad M) (t : Store ((Both M + 16)+16) 10)
    (cut L R : List SiteData) (time : ℕ) : Prop where
  same : t.reg ∘ saved M = v
  swap : Swap q.output.heap t.heap (rests cut ++ ((q.pass.result.sta ++ q.pass.result.edit).flatMap SiteData.ids))
    ((q.pass.result.sta ++ (L ++ q.pass.result.edit ++ R)).flatMap SiteData.ids)
  book : Book t.heap q.pass.result.sta (L ++ q.pass.result.edit ++ R) (L ++ (q.pass.result.fresh.map Prod.snd) ++ R)
  edges : (Ports.linked (Both M+16)).Reads t.reg (L ++ q.pass.result.edit ++ R) (L ++ (q.pass.result.fresh.map Prod.snd) ++ R)
  sources : Sources job τ (L ++ R)
  budget : ∀ x, OpenBudget first x (archiveReserve cut) (L ++ R)
    time (sideRate + sideRate + 1 + 88) 228

theorem complete_runs {key : Fin M} {pick : Fin WindowSize → Fin M}
    (pre : Preconditions job τ) (search : Bridge.Searches job events div)
    (input : Input job (lo₂ ++ hi₂)) (eq : regs ∘ pick = q.packet)
    (zero : regs key = .nil)
    (pr : (lo₂ ++ hi₂).Perm cut)
    (trace : Trace first q.output.heap regs lo₂ hi₂ ys zs br buff.A buff.B z₀ k) :
    ∃ t, (completeAt key pick br).Runs (startFrom regs buff q.output.heap) t (k+1+87)
        (q.output.size + 4*MachineArc.allowance I xs) ∧
      Stitched q first regs t cut ys zs (k+1+87) ∧
      t.reg ∘ Fin.castAdd 16 ∘ Fin.castAdd 16 = z₀.reg := by
  obtain ⟨_,l,r⟩ := trace.rows
  have nil_ := (congrFun trace.same key).trans zero
  have mid_ := (core_reads q eq).pull trace.same
  obtain ⟨t,stitch,same,swap,book,edges⟩ :=
    WingChain.run q (v:=z₀.reg) (nil_:=prior₂ M key) pre search input l r nil_ trace.left mid_ trace.right buff.one buff.two
  have go := Routine.seq_runs (saved M key)
    (Routine.bank_runs _ buff.two (Routine.bank_runs _ buff.one trace.run)) stitch
  have limit : z₀.heap.keys.card ≤ q.output.size + 4*MachineArc.allowance I xs :=
    trace.run.output_size
  refine ⟨t,go.mono ?_ (max_le le_rfl limit),⟨?_,?_,book,edges,trace.origin,?_⟩,same⟩
  · omega
  · funext i
    exact (congrFun same _).trans (congrFun trace.same i)
  · exact swap.perm ((pr.flatMap_right (fun z => z.ids.tail)).append_right _) (.refl _)
  intro x
  rw [show k + 1 + 87 = 88 + k by omega]
  exact ((trace.budget x).shift pr).overhead 88

end Board

end SideRun
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
