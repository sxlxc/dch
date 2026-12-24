module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenDivision
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ExitWords
import Mathlib.Tactic

/-! Select the extreme repaired divider addresses directly from the routed input. -/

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


def locate : Fin R_tp → BackPrep.Source WindowSize :=
  fun i => if i = port 0 then .copy (mainIx (port 0))
    else if i = high 12 then .copy (argIx 126)
    else if i = high 13 then .copy (argIx 127)
    else .nil

def setup : Step R_tp 10 :=
  .seq (.read (high 12) 2 (high 12)) (.read (high 13) 2 (high 13))

def select : Machine := .seq (port 27) (setup.toRoutine (port 27)) drive
def launch (q : Routed r₀ y events div initial final s a elapsed work) : Tape :=
  ⟨Dock.data locate q.packet,q.output.heap⟩

theorem launch_links :
    (launch q).reg (port 0) = headE (emitted events) ∧
    (launch q).reg (high 12) = .ptr job.lo.addr ∧ (launch q).reg (high 13) = .ptr job.hi.addr ∧
    (launch q).reg (high 0) = .nil ∧ (launch q).reg (high 1) = .nil ∧
    (launch q).reg (high 15) = .nil := by
  simp +decide [launch,Dock.data,locate,BackPrep.Source.value,q.head,q.oldArg,job.west,job.east,
    (show high 13 ≠ high 12 from Exact.high_ne (by decide)),
    (show high 0 ≠ high 12 from Exact.high_ne (by decide)),
    (show high 0 ≠ high 13 from Exact.high_ne (by decide)),
    (show high 1 ≠ high 12 from Exact.high_ne (by decide)),
    (show high 1 ≠ high 13 from Exact.high_ne (by decide)),
    (show high 15 ≠ high 12 from Exact.high_ne (by decide)),
    (show high 15 ≠ high 13 from Exact.high_ne (by decide))]

theorem setup_runs :
    ∃ t, (setup.toRoutine (port 27)).Runs (launch q) t 6 q.output.size ∧ t.heap = q.output.heap ∧
      Cursor t job.lo job.hi (headE (emitted events)) .nil .nil := by
  obtain ⟨head,lo,hi,west,east,nil⟩ := launch_links q
  obtain ⟨pre,tail,seq⟩ := List.append_of_mem (endpoints job).1
  obtain ⟨_,l,_,ll⟩ := prior_link (intact q) seq
  obtain ⟨pre,tail,seq⟩ := List.append_of_mem (endpoints job).2
  obtain ⟨_,r,_,rr⟩ := prior_link (intact q) seq
  let t := ((launch q).put (high 12) (.ptr job.lo.cache)).put (high 13) (.ptr job.hi.cache)
  have hp : (launch q).heap = q.output.heap := rfl
  have ev : setup.exec (launch q) = some t := by
    simp (disch := first | apply Exact.high_ne;decide | exact apart _ _ | exact (apart _ _).symm | apply Fusion.ports;decide | decide) [setup,Step.exec,t,Store.put,lo,hi,hp,l,r,ll,rr]
  refine ⟨_,(Step.sound _ _ ev).1.mono (by decide) le_rfl,rfl,?_⟩
  constructor <;> simp (disch := first | apply Exact.high_ne;decide | exact apart _ _ | exact (apart _ _).symm | apply Fusion.ports;decide | decide) [t,Store.put,head,west,east,nil]

def cost (n : ℕ) := 6+1+((fee+2)*n+1)

theorem select_runs (d : Passage first s y events div initial final work)
    (triples : NoThreeCollinear (oldOuter job τ ∪ edited job τ : Finset Point))
    (signs : Signs job τ) :
    ∃ t ids, select.Runs (launch q) t (cost (emitted events).length) q.output.size ∧
      t.heap = q.output.heap ∧ Cursor t job.lo job.hi .nil (front ids) (optPtr ids.getLast?) ∧
      List.Forall₂ (Fits job τ div) ids ((Reverse.bands first).reverse.flatMap Ticket.ends).reverse := by
  obtain ⟨v,start,hp,setup_⟩ := setup_runs q
  obtain ⟨t,ids,run,g,c,ok⟩ := scan q d triples signs hp setup_
  have size : v.size = q.output.size := congrArg (fun g : Heap => g.keys.card) hp
  rw [size] at run
  exact ⟨_,_,(Routine.seq_runs (port 27) start run).mono le_rfl (by simp),g.trans hp,c,ok⟩

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
