module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenDividers
import Mathlib.Tactic

/-! Read current divider queries from the emitted queue and retain both cache pairs. -/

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


def Fits (job : Start.Work root I J K G u b flip p xs h f src out) (τ : Params) (g : Heap)
    (i : ℕ) (m : Ticket.Mark job τ) :=
  ∃ q, Ticket.Found job τ m.1 m.2 q ∧ g.lookup i = some (Contact.divider q)

def Signs (job : Start.Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  ∀ v ∈ job.data.lane (!b), ∀ w ∈ job.data.lane (!b),
    ∀ x ∈ job.data.lane b, ∀ y ∈ job.data.lane b,
      Exact.XSign false ⟨v,w,x,y⟩ τ job.lo ∧ Exact.XSign false ⟨v,w,x,y⟩ τ job.hi

theorem signs (job : Start.Work root I J K G u b flip p xs h f src out) :
    ∀ᶠ τ in levels, Signs job τ := by
  unfold Signs
  apply (eventually_all_finite (job.data.lane (!b)).finite_toSet).mpr
  intro v _
  apply (eventually_all_finite (job.data.lane (!b)).finite_toSet).mpr
  intro w _
  apply (eventually_all_finite (job.data.lane b).finite_toSet).mpr
  intro x _
  apply (eventually_all_finite (job.data.lane b).finite_toSet).mpr
  intro y _
  filter_upwards [Exact.slice_signs false ⟨v,w,x,y⟩ [job.lo,job.hi]] with t h
  exact ⟨h.1 _ List.mem_cons_self,h.1 _ (by simp)⟩

theorem stamps (seq : ms.Forall₂ (Ticket.Stamped job τ div) es) :
    List.Forall₂ (Fits job τ div) (dividers es) ms := by
  induction seq with
  | nil => exact .nil
  | cons ok _ ih =>
    obtain ⟨q,a,_,_,lk⟩ := ok
    exact .cons ⟨q,a,lk⟩ ih

theorem retained {lo hi : Loc}
    (seq : List.Forall₂ (Fits job τ g) is ms) :
    List.Forall₂ (Fits job τ g) (strip lo hi τ is (ms.map fun m => m.2.point))
      (ms.filter (fun m => decide (¬Zone.Outside lo hi τ m.2.point))) := by
  induction seq with
  | nil => exact .nil
  | @cons i m is ms ok _ ih =>
    by_cases h : Zone.Outside lo hi τ m.2.point
    · simpa [strip,h] using ih
    simpa [strip,h] using List.Forall₂.cons ok ih

theorem ledger : Contains div q.output.heap ∧ CrossingWire.QueueRows q.output.heap (emitted events) := by
  have a := q.selected.batch.scrub.after_
  have ready := q.selected.batch.input
  constructor
  · intro i row lk
    change q.selected.t.heap.lookup _ = _
    rw [a.eq];exact TieBookWrapper.leftRead lk
  apply ready.queue.move
  intro i row lk
  change q.selected.t.heap.lookup _ = _
  rw [a.eq]
  exact TieBookWrapper.rightRead ready.dividersSeparate (TieBookWrapper.leftRead lk)

theorem cache {v : Loc} {sd : Bool} (m : v ∈ job.data.lane sd) :
    TaggedPointRow q.output.heap v.cache v.point := by
  obtain ⟨r,lk,tag⟩ := (front_pinned job.post (base:=job.ext) (fun _ _ h => h) sd).caches v m
  exact ⟨r,q.included _ _ ((q.selected.batch.scrub.batch.lane _ _ m).2.trans lk),tag⟩

theorem read_marks (valid : Signs job τ)
    (old : List.Forall₂ (Fits job τ div) is ms) :
    List.Forall₂ (Reading q.output.heap job.lo job.hi τ) is (ms.map fun m => m.2.point) := by
  induction old with
  | nil => exact .nil
  | cons ok _ ih =>
    obtain ⟨ask,found,lk⟩ := ok
    have test := valid _ found.first.1 _ found.first.2 _ found.second.1 _ found.second.2
    exact .cons ⟨ask,(ledger q).1 _ _ lk,
      ⟨cache q found.first.1,cache q found.first.2,cache q found.second.1,cache q found.second.2⟩,
      found.exact,test⟩ ih

end SweepEdges
end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
