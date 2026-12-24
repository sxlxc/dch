module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorAim
import Mathlib.Tactic

/-! Load a candidate from its retained bound and follow its new raw neighbor. -/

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
variable {metal : TieBookWrapper.Row} {start finish : Word}
  {legalLeft legalRight : Bool}

namespace Anchor

variable {anchor : SiteData} {v next : Loc} {line : Line}
open DisjointCoreTwoPhase (saved)
local notation "faceD" => DisjointCoreFront.boundary anchor (!east)
local notation "holdD" => DisjointCoreFront.boundary anchor east

def Leads (s : DisjointCoreTwoPhase.State) (z : SiteData) (L R : Loc) :=
  bankRegs s 0 = .ptr z.lo.addr ∧ bankRegs s 1 = .ptr z.hi.addr ∧
  bankRegs s 2 = .ptr L.addr ∧ bankRegs s 3 = .ptr R.addr ∧ bankRegs s 4 = .nil ∧
  bankRegs s 5 = z.handle

variable {s₀ s₁ : DisjointCoreTwoPhase.State}

theorem bank (s : DisjointCoreTwoPhase.State) (i : Fin 32) : bankRegs s i = s.reg (high i) := rfl

theorem Leads.keep (a : Leads s₀ anchor u₁ u₂)
    (f : ∀ i : Fin 32, i.val < 6 → bankRegs s₁ i = bankRegs s₀ i) :
    Leads s₁ anchor u₁ u₂ :=
  ⟨(f _ (by decide)).trans a.1,(f _ (by decide)).trans a.2.1,
    (f _ (by decide)).trans a.2.2.1,(f _ (by decide)).trans a.2.2.2.1,
    (f _ (by decide)).trans a.2.2.2.2.1,(f _ (by decide)).trans a.2.2.2.2.2⟩

theorem Leads.face (a : Leads s₀ anchor u₁ u₂) (east : Bool) :
    s₀.reg (high (if east then 0 else 1)) = .ptr (DisjointCoreFront.boundary anchor (!east)).addr ∧
    s₀.reg (high (if east then 1 else 0)) = .ptr (DisjointCoreFront.boundary anchor east).addr := by
  cases east
  · exact ⟨a.2.1,a.1⟩
  exact ⟨a.1,a.2.1⟩

def initiation (east : Bool) : Step R_tp 10 := .seqList [
  .read (high (if east then 0 else 1)) 1 (high 6),
  .copy (high 6) (high 7),.copy (high 6) (high 8),.copy (high 6) (high 9),
  .read (high (if east then 0 else 1)) 4 (high 10),
  .read (high 10) (if east then 3 else 1) (high 11),.read (high 11) 2 (high 11)]

def stageOne (s : DisjointCoreTwoPhase.State) (d : BoundRec) (w : Loc) :=
  ((((((s.put (high 6) (.ptr d.vertex.cache)).put (high 7) (.ptr d.vertex.cache)).put
    (high 8) (.ptr d.vertex.cache)).put (high 9) (.ptr d.vertex.cache)).put
    (high 10) (.ptr d.vertex.addr)).put (high 11) (.ptr w.addr)).put (high 11) (.ptr w.cache)

theorem initiation_runs (hd : Leads s₀ anchor u₁ u₂)
    (cur : bankRegs s₀ 12 = .ptr v.cache) (empty : bankRegs s₀ 15 = .nil)
    (aim : Aim job τ east anchor line next c)
    (row : s₀.heap.lookup (faceD).addr = some (boundRow faceD))
    (inc : Contains (floorHeap job) s₀.heap) :
    ∃ t, ((initiation east).toRoutine (port 27)).Runs s₀ t 13 s₀.size ∧
      t.heap = s₀.heap ∧ Leads t anchor u₁ u₂ ∧ Wing.At t (faceD).vertex v ∧
      bankRegs t 11 = .ptr next.cache := by
  obtain ⟨_,⟨_,rd,ptr⟩,nb⟩ := aim.approach
  obtain ⟨_,_,lk,cache⟩ := nb next rfl
  have row2 : boundRow faceD .nil 1 = .ptr (faceD).vertex.cache := rfl
  have key : boundRow faceD .nil 4 = .ptr (faceD).vertex.addr := rfl
  let t := stageOne s₀ faceD next
  have prev := (hd.face east).1
  have ev : (initiation east).exec s₀ = some t := by
    change _ = Word.ptr next.addr at ptr
    simp (disch := apply Exact.high_ne;first | decide | split <;> decide) [initiation,Step.seqList,Step.exec,Store.put,prev,row2,key,row,
      inc _ _ rd,inc _ _ lk,ptr,cache,t,stageOne]
  refine ⟨t,(Step.sound _ _ ev).1.mono (by cases east <;> decide) le_rfl,rfl,hd.keep ?_,?_,?_⟩
  · intro i low
    have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases split with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (disch := apply Exact.high_ne;decide) [bank,t,stageOne,Store.put]
  · unfold Wing.At Exact.Query.loaded
    change s₀.reg (high 12) = _ at cur
    change s₀.reg (high 15) = _ at empty
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals rw [bank]
    all_goals simp (disch := apply Exact.high_ne;decide) [t,stageOne,Store.put,Exact.point]
    all_goals assumption
  simp [bank,t,stageOne,Store.put]
end Anchor
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
