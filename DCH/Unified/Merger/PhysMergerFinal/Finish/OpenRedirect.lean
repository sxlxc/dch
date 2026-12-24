module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRevise
import Mathlib.Tactic

/-! Store both outer locators and packet endpoints while redirecting the old crossing to the new equality. -/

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


variable {x : Exact.Query} {arc anchor : SiteData} {east : Bool} {line : Line} {wk : Word}
open DisjointCoreFront (facingLine)

def redirect (east : Bool) : Machine :=
  .seq (port 27) ((panel east).toRoutine (port 27)) (Refresh.program (!east))

def extra : Step R_tp 10 := .seqList [
  .read (high 1) 1 (high 4), .read (high 4) 6 (high 4),
  .read (high 1) 2 (high 5), .read (high 5) 6 (high 5),
  .read (high 1) 3 (high 10),.read (high 10) 6 (high 10),
  .read (high 2) 3 (high 11)]

def located (st : Tape) (x : Exact.Query) (last : Word) :=
  (((st.put (high 4) (.ptr x.a.addr)).put (high 5) (.ptr x.b.addr)).put
    (high 10) (.ptr x.c.addr)).put (high 11) last

structure Seed (st : Tape) (arc : SiteData) (hi : Loc) (id : ℕ) : Prop where
  head : st.reg (high 0) = .ptr arc.addr
  sep : st.reg (high 1) = .ptr id
  top : st.reg (high 2) = .ptr hi.addr
  nil : st.reg (high 15) = .nil

theorem extra_run {i : ℕ} {r : TieBookWrapper.Row}
    (start : Seed st arc hi i) (rd : st.heap.lookup i = some (Contact.divider x))
    (one : Pull.backlink st.heap x.a) (two : Pull.backlink st.heap x.b)
    (three : Pull.backlink st.heap x.c)
    (four : st.heap.lookup hi.addr = some r) :
    (extra.toRoutine (port 27)).Runs st (located st x (r 3)) 16 st.size ∧
      Seed (located st x (r 3)) arc hi i := by
  obtain ⟨_,a,aa⟩ := one
  obtain ⟨_,b,bb⟩ := two
  obtain ⟨_,c,cc⟩ := three
  have ev : extra.exec st = some (located st x (r 3)) := by
    simp (disch := first | apply Exact.high_ne;decide | exact apart _ _ | exact (apart _ _).symm | apply Fusion.ports;decide | decide) [extra,Step.exec,Step.seqList,Store.put,located,start.sep,start.top,rd,Contact.divider,
      a,aa,b,bb,c,cc,four]
  refine ⟨(Step.sound _ _ ev).1.mono (by decide) le_rfl,?_⟩
  constructor <;> simp (disch := first | apply Exact.high_ne;decide | exact apart _ _ | exact (apart _ _).symm | apply Fusion.ports;decide | decide) [located,Store.put,start.head,start.sep,start.top,start.nil]

theorem redirect_runs {i : ℕ}
    (start : Seed st arc hi i) (rd : st.heap.lookup i = some (Contact.divider x))
    (rows : Refresh.Rows st.heap arc (!east) line)
    (a : Pull.backlink st.heap x.c) (b : Pull.backlink st.heap x.d) :
    ∃ t, (redirect east).Runs st t 38 st.size ∧ DisjointCoreTwoPhase.saved t = DisjointCoreTwoPhase.saved (afterPanel st east x) ∧
      t.heap = revise st.heap east arc line x := by
  obtain ⟨run,at_,cur⟩ := panel_ready start.sep start.nil rd east
  have hit : Contact.At (afterPanel st east x) (Contact.directed (!(!east)) (reorient x)) := by
    rw [Bool.not_not];exact at_
  have key : bankRegs (afterPanel st east x) 0 = .ptr arc.addr := cur.trans start.head
  obtain ⟨t,step,banks,heap⟩ := Refresh.program_runs
    (s:=afterPanel st east x) (l:=line) (back:=!east) rows key hit
      (by cases east;exact a;exact b)
  exact ⟨t,(Routine.seq_runs (port 27) run step).mono le_rfl (max_le le_rfl le_rfl),banks,heap⟩

def refresh (east : Bool) : Machine :=
  .seq (port 27) (extra.toRoutine (port 27)) (redirect east)

structure Keys (st : Tape) (x : Exact.Query) (last : Word) : Prop where
  west : st.reg (high 4) = .ptr x.a.addr
  east : st.reg (high 5) = .ptr x.b.addr
  at_ : st.reg (high 10) = .ptr x.c.addr
  prior : st.reg (high 11) = last

theorem saved_keys {last : Word} {v : Tape}
    (banks : DisjointCoreTwoPhase.saved v = DisjointCoreTwoPhase.saved (afterPanel (located st x last) east x)) : Keys v x last := by
  have kept (i) : v.reg (high i) =
      (afterPanel (located st x last) east x).reg (high i) :=
    congrFun banks (laneReg i)
  cases east <;> constructor <;> simp (disch := first | apply Exact.high_ne;decide | exact apart _ _ | exact (apart _ _).symm | apply Fusion.ports;decide | decide) [kept,afterPanel,located,Store.put]

theorem refresh_runs {i : ℕ} {r : TieBookWrapper.Row}
    (start : Seed st arc hi i) (rd : st.heap.lookup i = some (Contact.divider x))
    (rows : Refresh.Rows st.heap arc (!east) line)
    (a : Pull.backlink st.heap x.a) (b : Pull.backlink st.heap x.b)
    (c : Pull.backlink st.heap x.c) (d : Pull.backlink st.heap x.d)
    (top : st.heap.lookup hi.addr = some r) :
    ∃ t, (refresh east).Runs st t 55 st.size ∧ Keys t x (r 3) ∧
      t.heap = revise st.heap east arc line x := by
  obtain ⟨run,ok⟩ := extra_run start rd a b c top
  obtain ⟨t,go,keys,heap⟩ := redirect_runs ok rd rows c d
  exact ⟨t,(Routine.seq_runs (port 27) run go).mono le_rfl (max_le le_rfl le_rfl),
    saved_keys keys,heap⟩

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
