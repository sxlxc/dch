module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenReady
import Mathlib.Tactic

/-! Inspect a divider on the actual event queue, recording the first and last intersections strictly inside the edited window. -/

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
open ColumnRay FingerTree24Mut Fusion SymbolicApply
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false repeatWhileNeq whileNeq_done whileNeq_step)
abbrev Tape := DisjointCoreTwoPhase.State
variable {st : Tape} {g : Heap} {lo hi : Loc} {slotId : ℕ} {ev : Event}
  {pt : Point} {l₀ r₀ : Word} {query : Exact.Query}

structure Reading (g : Heap) (lo hi : Loc) (τ : Params) (pid : ℕ) (pt : Point) : Prop where
  source : ∃ q : Exact.Query, g.lookup pid = some (Contact.divider q) ∧
    q.ready g ∧ Exact.Intersection q τ pt ∧ Exact.XSign false q τ lo ∧ Exact.XSign false q τ hi

structure Cursor (st : Tape) (lo hi : Loc) (top l r : Word) : Prop where
  current : st.reg (port 0) = top
  west : st.reg (high 0) = l
  east : st.reg (high 1) = r
  nil : st.reg (high 15) = .nil
  left : st.reg (high 12) = .ptr lo.cache
  right : st.reg (high 13) = .ptr hi.cache

def load : Step R_tp 10 := .seqList [
  .read (port 0) 2 (high 2),.read (port 0) 3 (port 0),
  .read (high 2) 1 (high 6),.read (high 2) 2 (high 7),
  .read (high 2) 3 (high 8),.read (high 2) 4 (high 9)]

def input (st : Tape) (i : ℕ) (n : Word) (q : Exact.Query) : Tape :=
  (((((st.put (high 2) (.ptr i)).put (port 0) n).put (high 6) (.ptr q.a.cache)).put (high 7)
    (.ptr q.b.cache)).put (high 8) (.ptr q.c.cache)).put (high 9) (.ptr q.d.cache)

def record : Step R_tp 10 :=
  .ifEq (port 14) (high 15) (.seq
    (.ifEq (high 0) (high 15) (.copy (high 2) (high 0)) .skip)
    (.copy (high 2) (high 1))) .skip

def round : Machine := .seq (port 27) (load.toRoutine (port 27))
    (.seq (port 27) (Zone.classify false) (record.toRoutine (port 27)))

def fee := Zone.fee false + 32

def next (lo hi : Loc) (τ : Params) (pt : Point) (j : ℕ) (l r : Word) :=
  if Zone.Outside lo hi τ pt then (l,r)
  else (if l = .nil then Word.ptr j else l, Word.ptr j)

theorem record_runs {n : Word} (c : Cursor st lo hi n l₀ r₀)
    (id : st.reg (high 2) = .ptr slotId)
    (off : st.reg (port 14) ≠ .nil ↔ Zone.Outside lo hi τ pt) :
    ∃ t, (record.toRoutine (port 27)).Runs st t 12 st.size ∧ t.heap = st.heap ∧
      Cursor t lo hi n (next lo hi τ pt slotId l₀ r₀).1 (next lo hi τ pt slotId l₀ r₀).2 := by
  by_cases a : Zone.Outside lo hi τ pt
  · have eq : record.exec st = some st := by
      simp [record,Step.exec,c.nil,off.mpr a]
    exact ⟨_,(Step.sound _ _ eq).1.mono (by decide) le_rfl,rfl,by simpa [next,a]⟩
  have eq : st.reg (port 14) = .nil := Classical.byContradiction fun h => a (off.mp h)
  by_cases m : l₀ = .nil
  · let t := (st.put (high 0) (.ptr slotId)).put (high 1) (.ptr slotId)
    have go : record.exec st = some t := by
      simp (disch := first | apply Exact.high_ne;decide | exact apart _ _ | exact (apart _ _).symm | apply Fusion.ports;decide | decide) [record,Step.exec,c.nil,eq,c.west,m,id,Store.put,t]
    refine ⟨_,(Step.sound _ _ go).1.mono (by decide) le_rfl,rfl,?_⟩
    constructor <;> simp (disch := first | apply Exact.high_ne;decide | exact apart _ _ | exact (apart _ _).symm | apply Fusion.ports;decide | decide) [next,t,Store.put,c.current,c.nil,c.left,c.right,a,m]
  let t := st.put (high 1) (.ptr slotId)
  have go : record.exec st = some t := by
    simp [record,Step.exec,c.nil,eq,c.west,m,id,t]
  refine ⟨_,(Step.sound _ _ go).1.mono (by decide) le_rfl,rfl,?_⟩
  constructor <;> simp (disch := first | apply Exact.high_ne;decide | exact apart _ _ | exact (apart _ _).symm | apply Fusion.ports;decide | decide) [next,t,Store.put,c.current,c.west,c.nil,c.left,c.right,a,m]

theorem round_runs (c : Cursor st lo hi (.ptr ev.slot) l₀ r₀)
    (at_ : st.heap.lookup ev.slot = some ev.row)
    (sep : ev.row 2 = .ptr ev.query.sep)
    (read : Reading st.heap lo hi τ ev.query.sep pt)
    (left : TaggedPointRow st.heap lo.cache lo.point)
    (right : TaggedPointRow st.heap hi.cache hi.point) :
    ∃ t, round.Runs st t fee st.size ∧ t.heap = st.heap ∧
      Cursor t lo hi (ev.row 3) (next lo hi τ pt ev.query.sep l₀ r₀).1
        (next lo hi τ pt ev.query.sep l₀ r₀).2 := by
  obtain ⟨q,lk,rd,geo,x,y⟩ := read.source
  let u := input st ev.query.sep (ev.row 3) q
  have ev' : load.exec st = some u := by
    simp (disch := first | apply Exact.high_ne;decide | exact apart _ _ | exact (apart _ _).symm | apply Fusion.ports;decide | decide) [load,Step.exec,Step.seqList,Store.put,c.current,at_,sep,lk,u,input,Contact.divider]
  have one : (load.toRoutine (port 27)).Runs st u 16 st.size :=
    (Step.sound _ _ ev').1.mono (by decide) le_rfl
  have pre : Cursor u lo hi (ev.row 3) l₀ r₀ := by
    constructor <;> simp (disch := first | apply Exact.high_ne;decide | exact apart _ _ | exact (apart _ _).symm | apply Fusion.ports;decide | decide) [input,u,Store.put,c.west,c.east,c.nil,c.left,c.right]
  have tok : u.reg (high 2) = .ptr ev.query.sep := by
    simp (disch := first | apply Exact.high_ne;decide | exact apart _ _ | exact (apart _ _).symm | apply Fusion.ports;decide | decide) [input,u,Store.put]
  have data : Zone.Loaded u st.heap q lo hi := by
    refine ⟨pre.left,pre.right,pre.nil,left,right,?_,rd⟩
    change u.reg (high 6) = _ ∧ u.reg (high 7) = _ ∧ u.reg (high 8) = _ ∧ u.reg (high 9) = _
    simp (disch := first | apply Exact.high_ne;decide | exact apart _ _ | exact (apart _ _).symm | apply Fusion.ports;decide | decide) [input,u,Store.put]
  obtain ⟨v,run,keep,off⟩ := Zone.classify_runs (wall:=false) (z:=pt) data
    (fun _ _ h => h) geo x y
  have cur : Cursor v lo hi (ev.row 3) l₀ r₀ :=
    ⟨keep.root.trans pre.current,(congrFun keep.bank 0).trans pre.west,(congrFun keep.bank 1).trans pre.east,
      (congrFun keep.bank 15).trans pre.nil,(congrFun keep.bank 12).trans pre.left,
      (congrFun keep.bank 13).trans pre.right⟩
  obtain ⟨t,step,hp,res⟩ := record_runs (slotId:=ev.query.sep) cur ((congrFun keep.bank 2).trans tok) off
  have sz : u.size = st.size := rfl
  have sz' : v.size = u.size := congrArg (fun g : Heap => g.keys.card) keep.heap
  exact ⟨_,(Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) run step)).mono
    (by unfold fee;omega) (by omega),hp.trans keep.heap,res⟩

end SweepEdges
end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
