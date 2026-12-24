module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenStartRun
import Mathlib.Tactic

/-! Dispatch one-sided, distinct and joined pairs using the divider stack. -/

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

variable {M : ℕ}

def after (prefix_ : Fin startupWidth → Fin M) (left right : Bool)
    (one two both joint : Routine M 10) : Routine M 10 :=
  if left then
    if right then ifEq (prefix_ (west 50)) (prefix_ (west 51)) joint both
    else one
  else two

theorem after_runs {st t : Store M 10} {ids : List ℕ} {k lim : ℕ} {left right : Bool}
    {one two both joint : Routine M 10} (prefix_ : Fin startupWidth → Fin M)
    (src : MachineArc.SourceArgs job ((st.reg ∘ prefix_) ∘ west) (front ids))
    (run : (if left then if right then if ids = [] then joint else both else one else two).Runs
      st t k lim) :
    (after prefix_ left right one two both joint).Runs st t (k+1) lim := by
  cases left
  · exact run.mono (Nat.le_succ _) le_rfl
  cases right
  · exact run.mono (Nat.le_succ _) le_rfl
  cases ids with
  | nil =>
    have eq : st.reg (prefix_ (west 50)) = st.reg (prefix_ (west 51)) :=
      src.mark.trans src.nil.symm
    exact (ifEq_true eq run).mono le_rfl (max_le run.input_size le_rfl)
  | cons i is =>
    have ne : st.reg (prefix_ (west 50)) ≠ st.reg (prefix_ (west 51)) := by
      intro eq
      have bad : Word.ptr i = .nil := src.mark.symm.trans (eq.trans src.nil)
      contradiction
    exact (ifEq_false ne run).mono le_rfl (max_le run.input_size le_rfl)

def startupRate := Dock.cost (scanIx 0) startArgs + 77 + (fee+2)*12

include q in
theorem startupPrice_le :
    startupPrice (emitted events).length ≤ startupRate * units I J xs := by
  have small := q.selected.batch.count
  have u : 1+xs.length ≤ units I J xs := by unfold units;omega
  have cap := Nat.mul_le_mul_left (fee+2)
    (show (emitted events).length ≤ 12 * units I J xs by omega)
  have base := Nat.mul_le_mul_left (Dock.cost (scanIx 0) startArgs + 77)
    (show 1 ≤ units I J xs by omega)
  rw [startupPrice,cost,startupRate,Nat.add_mul _ ((fee+2)*12),Nat.mul_assoc (fee+2)]
  omega

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
