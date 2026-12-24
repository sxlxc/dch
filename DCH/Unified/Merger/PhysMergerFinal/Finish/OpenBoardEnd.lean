module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardFinish
import Mathlib.Tactic

/-! Execute both sides on the working bank and transfer the untouched registers. -/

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
set_option maxHeartbeats 145000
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

def choice (b left right : Bool) (ids : List ℕ) :=
  if left then
    if right then
      if ids = [] then adjacent lowMap b else separate lowMap highMap b true true
    else separate lowMap highMap b true false
  else separate lowMap highMap b false true

def rate := sideRate + sideRate + 1 + 88 + (beginRate + 2)

structure Opening (q : Routed r₀ y events div initial final s a elapsed work)
    (first : First a target elapsed τ) (t : Board.Memory)
    (cut L R : List SiteData) (time : ℕ) : Prop where
  same : t.reg ∘ packet = q.packet
  swap : Swap q.output.heap t.heap (rests cut ++ ((q.pass.result.sta ++ q.pass.result.edit).flatMap SiteData.ids))
    ((q.pass.result.sta ++ (L ++ q.pass.result.edit ++ R)).flatMap SiteData.ids)
  book : Book t.heap q.pass.result.sta (L ++ q.pass.result.edit ++ R) (L ++ (q.pass.result.fresh.map Prod.snd) ++ R)
  edges : ports.Reads t.reg (L ++ q.pass.result.edit ++ R) (L ++ (q.pass.result.fresh.map Prod.snd) ++ R)
  sources : Sources job τ (L ++ R)
  budget : ∀ x, OpenBudget first x (archiveReserve cut) (L ++ R) time rate 228


private theorem store_run {prog : Routine M 10} {a b : Pad M}
    (eq : prog.Runs ⟨a,g⟩ ⟨b,g⟩ k limit) (buff : Extra) :
    (((reserve _ (reserve _ prog)).bank 16).bank 16).Runs
      (startFrom a buff g) (startFrom b buff g) k limit := by
  have first := Routine.bank_runs _ buff.A.last
    (Routine.bank_runs _ buff.A.reset (Routine.bank_runs _ buff.A.pulse eq))
  have second := Routine.bank_runs _ buff.B.last
    (Routine.bank_runs _ buff.B.reset (Routine.bank_runs _ buff.B.pulse first))
  exact Routine.bank_runs _ buff.two (Routine.bank_runs _ buff.one second)

theorem startFrom_runs
    (eq : (beginCode left right).Runs ((Banks.store q.packet buff.edge q.output.heap).extend buff.log)
      ⟨regs,q.output.heap⟩ k q.output.size) :
    (mount left right).Runs (prepare q.packet buff q.output.heap)
      (startFrom regs buff q.output.heap) k q.output.size := by
  exact store_run (a:=((Banks.store q.packet buff.edge q.output.heap).extend buff.log).reg)
      (b:=regs) (g:=q.output.heap) eq buff

private theorem read_chain {A B C : ℕ} {p : Fin A → Fin B} {q : Fin B → Fin C}
    {r : Pad C} {s : Pad B} {t : Pad A} (one : r ∘ q = s) (two : s ∘ p = t) :
    r ∘ (q ∘ p) = t :=
  funext fun i => (congrFun one (p i)).trans (congrFun two i)

private theorem cases_map {X Y : Type} (f : X → Y) (l r : Bool)
    (is : List ℕ) (x y z j : X) :
    f (if l then if r then if is = [] then j else z else x else y) =
    (if l then if r then if is = [] then f j else f z else f x else f y) := by
  cases l <;> cases r <;> cases is <;> rfl

theorem dispatch_runs
    (src : SourceArgs job (regs ∘ lowMap) (front ids))
    (step : (complete (choice b left right ids)).Runs
      (startFrom regs buff g) v₁ k limit) :
    (dispatch b left right).Runs (startFrom regs buff g) v₁ (k+1) limit := by
  have eq : ((startFrom regs buff g).reg ∘ feeds) ∘ SweepEdges.west = regs ∘ lowMap :=
    read_chain (p:=lowMap) (keep regs buff g) rfl
  rw [←eq] at src
  have code : complete (choice b left right ids) =
      (if left then if right then if ids = [] then complete (adjacent lowMap b)
        else complete (separate lowMap highMap b true true)
        else complete (separate lowMap highMap b true false)
      else complete (separate lowMap highMap b false true)) := cases_map complete left right ids
        (separate lowMap highMap b true false) (separate lowMap highMap b false true)
        (separate lowMap highMap b true true) (adjacent lowMap b)
  rw [code] at step
  exact SweepEdges.after_runs (st:=startFrom regs buff g) feeds src step

theorem finished
    (src : SourceArgs job (regs ∘ lowMap) (front ids))
    (packet_ : regs ∘ packetAt = q.packet)
    (start : (mount left right).Runs (prepare q.packet buff q.output.heap)
      (startFrom regs buff q.output.heap) (beginTotal (emitted events).length) q.output.size)
    (step : (complete (choice b left right ids)).Runs
      (startFrom regs buff q.output.heap) v₁ k (q.output.size + 4*MachineArc.allowance I xs))
    (ready : Stitched q first regs v₁ cut ys zs k) :
    (program b left right).Runs (prepare q.packet buff q.output.heap) v₁
      (beginTotal (emitted events).length + 1 + (k+1)) (q.output.size + 4*MachineArc.allowance I xs) ∧
    Opening q first v₁ cut ys zs (beginTotal (emitted events).length + 1 + (k+1)) := by
  have run := Routine.seq_runs (packet (scanIx 0)) start (dispatch_runs src step)
  refine ⟨run.mono ?_ (max_le (Nat.le_add_right ..) le_rfl),?_,ready.swap,ready.book,ready.edges,
    ready.sources,?_⟩
  · omega
  · exact read_chain ready.same packet_
  intro x
  have base : units I J xs ≤ Traversal.available first x := by
    unfold Traversal.available Traversal.allowance
    omega
  have u := (beginTotal_le q).trans (Nat.mul_le_mul_left beginRate base)
  have extra : beginTotal (emitted events).length + 2 ≤ (beginRate + 2) * Traversal.available first x := by
    rw [Nat.add_mul]
    have pos := OpenBudget.one first x
    omega
  exact (ready.budget x).raise extra (by omega) le_rfl le_rfl
end Board

end SideRun
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
