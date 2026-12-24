module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenStartBanks
import Mathlib.Tactic

/-! Load the two exterior arcs alongside the extreme divider addresses. -/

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

def outgoing (a b : Loc) (t : Tape) (l r : Fin 24 → Word) :=
  (Banks.store (Banks.store t.reg (Banks.store l r t.heap).reg t.heap).reg
    ![.ptr a.addr,.ptr b.addr] t.heap).reg

variable {a₀ b₀ : Loc} {t : Tape} {l r : Fin 24 → Word} {low high_ : Word}

theorem source_args (cursor : Cursor t a₀ b₀ .nil low high_)
    (lo : a₀ = job.lo) (hi : b₀ = job.hi) (side : Bool) :
    SourceArgs job (outgoing a₀ b₀ t l r ∘ startSlot side) (if side then high_ else low) := by
  constructor
  · rw [← lo]
    exact Banks.right_reg _ _ _ 0
  · rw [← hi]
    exact Banks.right_reg _ _ _ 1
  · have eq : startSlot side 50 =
        Fin.castAdd 2 (Fin.castAdd (24+24) (high (if side then 1 else 0))) := by cases side <;> rfl
    rw [Function.comp_apply,eq,outgoing,Banks.left_reg,Banks.left_reg]
    cases side
    · exact cursor.west
    exact cursor.east
  · have eq : startSlot side 51 =
        Fin.castAdd 2 (Fin.castAdd (24+24) (high 15)) := by cases side <;> rfl
    rw [Function.comp_apply,eq,outgoing,Banks.left_reg,Banks.left_reg]
    exact cursor.nil

theorem kept_left (a₀ b₀ : Loc) (t : Tape) (r : Fin 24 → Word) (side : Bool)
    (eq : l = pulled x guard false ln) :
    held (outgoing a₀ b₀ t l r ∘ startSlot side) false x guard ln := by
  intro i
  have at_ : startSlot side (takeBank false i) =
      Fin.castAdd 2 (Banks.right R_tp (24+24) (Fin.castAdd 24 i)) := by
    unfold startSlot
    rw [dite_eq_left (show (takeBank false i).val < 48 by change i.val < 48;omega)]
    rfl
  rw [Function.comp_apply,at_,outgoing,Banks.left_reg,Banks.right_reg,Banks.left_reg,eq]
  rfl

theorem kept_right (a₀ b₀ : Loc) (t : Tape) (l : Fin 24 → Word) (side : Bool)
    (eq : r = pulled w other true rn) :
    held (outgoing a₀ b₀ t l r ∘ startSlot side) true w other rn := by
  intro i
  have at_ : startSlot side (takeBank true i) =
      Fin.castAdd 2 (Banks.right R_tp (24+24) (Banks.right 24 24 i)) := by
    unfold startSlot
    rw [dite_eq_left (show (takeBank true i).val < 48 by change 24+i.val < 48;omega)]
    rfl
  rw [Function.comp_apply,at_,outgoing,Banks.left_reg,Banks.right_reg,Banks.right_reg,eq]
  rfl

theorem startup_runs (d : Passage first s y events div initial final work)
    (triples : NoThreeCollinear (oldOuter job τ ∪ edited job τ : Finset Point))
    (signs : Signs job τ)
    (l : ReadySide q false left x guard τ c ln) (r : ReadySide q true right w other τ e rn)
    (scratch : Fin startupWidth → Word) :
    ∃ regs ids, (startup left right).Runs (Banks.store q.packet scratch q.output.heap)
        (Banks.store q.packet regs q.output.heap) (startupPrice (emitted events).length) q.output.size ∧
      List.Forall₂ (Fits job τ div) ids ((Reverse.bands first).reverse.flatMap Ticket.ends).reverse ∧
      SourceArgs job (regs ∘ west) (front ids) ∧
      SourceArgs job (regs ∘ east) (optPtr ids.getLast?) ∧
      (left = true → held (regs ∘ west) false x guard ln ∧ held (regs ∘ east) false x guard ln) ∧
      (right = true → held (regs ∘ west) true w other rn ∧ held (regs ∘ east) true w other rn) := by
  obtain ⟨t,ids,scan,same,cursor,order⟩ := select_runs q d triples signs
  obtain ⟨a,one,west_⟩ := take_runs q l
  obtain ⟨b,two,east_⟩ := take_runs q r
  have pair := Banks.runs 23 one two
  have next : (twin left right).Runs
      ⟨Dock.data pairArgs q.packet,t.heap⟩
      (Banks.store a b q.output.heap) (33+1+33) q.output.size := by
    unfold pairArgs
    rw [append_data _ _ _ q.output.heap,same]
    exact pair.mono le_rfl (max_le le_rfl le_rfl)
  have all := Banks.runs 0 scan next
  let args : Fin 2 → Word := ![.ptr job.lo.addr,.ptr job.hi.addr]
  have go := Routine.bank_runs _ args all
  have nil : q.packet (scanIx 0) = .nil := q.stamp 0
  have run : ((Banks.join select (twin left right) 0).bank 2).Runs
      ⟨Dock.data startArgs q.packet,q.output.heap⟩
      ⟨outgoing job.lo job.hi t a b,q.output.heap⟩
      (cost (emitted events).length+1+(33+1+33)) q.output.size := by
    rw [start_args q,outgoing,same]
    exact go.mono le_rfl (max_le le_rfl le_rfl)
  refine ⟨outgoing job.lo job.hi t a b,ids,?_,order,?_,?_,?_,?_⟩
  · exact (Block.stage_runs _ _ _ scratch nil run).mono le_rfl (max_le le_rfl le_rfl)
  · exact source_args (l:=a) (r:=b) cursor rfl rfl false
  · exact source_args (l:=a) (r:=b) cursor rfl rfl true
  · exact fun active => ⟨kept_left _ _ _ _ _ (west_ active),kept_left _ _ _ _ _ (west_ active)⟩
  exact fun active => ⟨kept_right _ _ _ _ _ (east_ active),kept_right _ _ _ _ _ (east_ active)⟩

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
