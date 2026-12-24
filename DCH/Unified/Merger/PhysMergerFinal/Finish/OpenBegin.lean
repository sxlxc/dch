module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenStartAfter
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenHitCollect
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenToll
import Mathlib.Tactic

/-! Run the divider and journal the requests that the open arcs will supersede. -/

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


open BackPrep (Source)

open MachineArc (SourceArgs Signals held takeBank)
variable {left right : Bool} {x w other guard : SiteData} {ln rn : Line} {c e : ℝ}


open Indexing.Old

abbrev beginWidth := WindowSize + startupWidth + logWidth
def packetAt : Fin WindowSize → Fin beginWidth := Fin.castAdd logWidth ∘ Fin.castAdd startupWidth
def sourceAt := Banks.right WindowSize startupWidth
def signalsAt : Fin startupWidth → Fin beginWidth := Fin.castAdd logWidth ∘ sourceAt
def logAt : Fin 48 → Fin beginWidth := Banks.right _ _ ∘ Indexing.Old.ledger

def beginCode (left right : Bool) : Routine beginWidth 10 :=
  .seq (packetAt (scanIx 0)) ((startup left right).bank logWidth)
    (Indexing.Old.record (sourceAt ∘ west) left right)

def beginTotal (n : ℕ) := startupPrice n + 1 + 408
def beginRate := startupRate + 409

include q in
theorem beginTotal_le :
    beginTotal (emitted events).length ≤ beginRate * units I J xs := by
  have h := startupPrice_le q
  have u : 1 ≤ units I J xs := by unfold units;omega
  rw [beginTotal,beginRate,Nat.add_mul]
  omega

private theorem fee_record (left right : Bool) :
    logCost (sourceAt ∘ west) left right = 408 := by
  let image := sourceAt ∘ west
  have basic (a d : Bool) (i j : Fin 24) (k : Fin 9) :
      Indexing.Old.send image a d i j k = .nil ∨
        ∃ v, Indexing.Old.send image a d i j k = .copy v := by
    cases a <;> fin_cases k <;> simp [Indexing.Old.send]
  have simple (i : Fin 8) (j : Fin 9) :
      Indexing.Old.rows image left right i j = .nil ∨
        ∃ v, Indexing.Old.rows image left right i j = .copy v := by
    fin_cases i <;> simp [Indexing.Old.rows,basic]
  unfold logCost
  rw [WingChain.Mount.toll (image 51) (Indexing.Old.args image left right) (fun i => simple _ _)]
  rfl

theorem begin_runs (d : Passage first s y events div initial final work)
    (triples : NoThreeCollinear (oldOuter job τ ∪ edited job τ : Finset Point))
    (signs : Signs job τ)
    (l : ReadySide q false left x guard τ c ln) (r : ReadySide q true right w other τ e rn)
    (left_ : left → [x,guard] ⊆ job.data.archive b)
    (right_ : right → [w,other] ⊆ job.data.archive b)
    (plain : ∀ z ∈ dropped guard x w other left right, z.owner = none)
    (scratch : Fin startupWidth → Word) (extra : LogBank) :
    ∃ regs ids, (beginCode left right).Runs ((Banks.store q.packet scratch q.output.heap).extend extra)
        ⟨regs,q.output.heap⟩ (beginTotal (emitted events).length) q.output.size ∧
      regs ∘ packetAt = q.packet ∧
      (∀ tab, Retiring.Located job tab → regs ∘ logAt =
        Indexing.Old.log (fun v => (tab v).addr) guard x w other left right) ∧
      List.Forall₂ (Fits job τ div) ids ((Reverse.bands first).reverse.flatMap Ticket.ends).reverse ∧
      SourceArgs job ((regs ∘ signalsAt) ∘ west) (front ids) ∧
      SourceArgs job ((regs ∘ signalsAt) ∘ east) (optPtr ids.getLast?) ∧
      (left = true → held ((regs ∘ signalsAt) ∘ west) false x guard ln ∧
        held ((regs ∘ signalsAt) ∘ east) false x guard ln) ∧
      (right = true → held ((regs ∘ signalsAt) ∘ west) true w other rn ∧
        held ((regs ∘ signalsAt) ∘ east) true w other rn) := by
  obtain ⟨u,ids,read,matches_,one,two,wl,wr⟩ := startup_runs q d triples signs l r scratch
  let v := (Banks.store q.packet u q.output.heap).reg
  have eq : v ∘ (sourceAt ∘ west) = u ∘ west := funext fun _ => Banks.right_reg ..
  have sub : dropped guard x w other left right ⊆ job.data.archive b := by
    intro z m
    rcases List.mem_append.mp m with ml|mr
    · split at ml
      · rename_i a
        exact left_ a (by simpa [or_comm] using ml)
      contradiction
    split at mr
    · rename_i a
      exact right_ a mr
    contradiction
  obtain ⟨t,step,log_⟩ := collect q eq one.nil (fun h => (wl h).1) (fun h => (wr h).1) sub plain extra
  rw [fee_record] at step
  let now := (Banks.store v t q.output.heap).reg
  have out : now ∘ signalsAt = u :=
    funext fun i => (Banks.left_reg v t _ (sourceAt i)).trans (Banks.right_reg ..)
  have keep : now ∘ packetAt = q.packet :=
    funext fun i => (Banks.left_reg v t _ (Fin.castAdd startupWidth i)).trans (Banks.left_reg ..)
  have bank : now ∘ logAt = t ∘ Indexing.Old.ledger := funext fun _ => Banks.right_reg ..
  refine ⟨now,ids,(Routine.seq_runs _ (Routine.bank_runs _ extra read) step).mono le_rfl
    (max_le le_rfl le_rfl),keep,fun tab loc => bank.trans (log_ tab loc),matches_,?_⟩
  rw [out]
  exact ⟨one,two,wl,wr⟩

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
