module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSelect
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPull
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRegisters
public import DCH.Unified.Merger.PhysMergerFinal.Finish.InspectPair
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

abbrev startupWidth := (R_tp + (24+24)) + 2
def startSlot (east : Bool) (i : Fin 52) : Fin startupWidth :=
  if h : i.val < 48 then
    Fin.castAdd 2 (Fin.natAdd R_tp (⟨i.val,h⟩ : Fin (24+24)))
  else if i = 48 then Fin.natAdd (R_tp+(24+24)) 0
  else if i = 49 then Fin.natAdd (R_tp+(24+24)) 1
  else Fin.castAdd 2 (Fin.castAdd (24+24) (if i = 50 then high (if east then 1 else 0) else high 15))
def west := startSlot false
def east := startSlot true

def taken (side : Bool) : Fin 24 → Source WindowSize :=
  fun i => if i = 0 then .copy (argIx (if side then 6 else 7)) else .nil
def pullCode (active side : Bool) : Routine 24 10 :=
  if active then Pull.load side else .skip 24 10

def pairArgs : Fin (24+24) → Source WindowSize := Fin.addCases (m:=24) (n:=24) (taken false) (taken true)
def startArgs : Fin startupWidth → Source WindowSize :=
  Fin.addCases (m:=R_tp+(24+24)) (n:=2)
    (Fin.addCases (m:=R_tp) (n:=24+24) locate pairArgs) ![.copy (argIx 126),.copy (argIx 127)]
def twin (left right : Bool) := Banks.join (pullCode left false) (pullCode right true) 23
def startup (left right : Bool) : Routine (WindowSize+startupWidth) 10 :=
  Block.stage (scanIx 0) startArgs ((Banks.join select (twin left right) 0).bank 2)

def startupPrice (n : ℕ) := Dock.cost (scanIx 0) startArgs + 1 + (cost n + 1 + (33 + 1 + 33))

def ReadySide (q : Routed r₀ y events div initial final s a elapsed work)
    (side active : Bool) (z guard : SiteData) (τ : Params) (cut : ℝ) (line : Line) :=
  active = true → (flagInput q side).reg 0 = .ptr z.addr ∧ Pull.Retrieved q side z guard τ cut line

def pulled (arc guard : SiteData) (side : Bool) (line : Line) :=
  (Pull.loaded ⟨Function.update (fun _ => .nil) 0 (.ptr arc.addr),∅⟩ side arc guard line).reg

variable {side active : Bool} {z guard : SiteData} {cut : ℝ} {line : Line}

theorem take_runs (input : ReadySide q side active z guard τ cut line) :
    ∃ regs, (pullCode active side).Runs
      ⟨Dock.data (taken side) q.packet,q.output.heap⟩ ⟨regs,q.output.heap⟩ 33 q.output.size ∧
      (active = true → regs = pulled z guard side line) := by
  have eq : Dock.data (taken side) q.packet = (Pull.baseIn q side).reg := by
    funext i
    by_cases at_ : i = 0
    · subst i
      cases side <;> rfl
    simp [Pull.baseIn,Dock.data,taken,at_,BackPrep.Source.value]
  rw [eq]
  cases active
  · exact ⟨_,(Routine.skip_runs (Pull.baseIn q side)).mono (by decide) le_rfl,by simp⟩
  obtain ⟨ptr,rd⟩ := input rfl
  refine ⟨_,rd.run,fun _ => ?_⟩
  simp only [Pull.loaded,Pull.withLine,Pull.withHeads,Pull.baseIn,pulled,Store.put,ptr]

theorem append_data {m n : ℕ} (L : Fin m → Source WindowSize) (R : Fin n → Source WindowSize)
    (v : Packet) (g : Heap) :
    Dock.data (Fin.addCases (m:=m) (n:=n) L R) v =
      (Banks.store (Dock.data L v) (Dock.data R v) g).reg := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [Dock.data,Fin.addCases_left,Fin.addCases_right]
  · exact (Banks.left_reg (Dock.data L v) (Dock.data R v) g _).symm
  exact (Banks.right_reg (Dock.data L v) (Dock.data R v) g _).symm

theorem start_args :
    Dock.data startArgs q.packet =
      (Banks.store (Banks.store (launch q).reg (Dock.data pairArgs q.packet) q.output.heap).reg
        ![.ptr job.lo.addr,.ptr job.hi.addr] q.output.heap).reg := by
  have ends : Dock.data (m:=WindowSize) (n:=2) ![.copy (argIx 126),.copy (argIx 127)] q.packet =
      ![.ptr job.lo.addr,.ptr job.hi.addr] := by
    funext j
    fin_cases j
    · exact (q.oldArg 126).trans job.west
    exact (q.oldArg 127).trans job.east
  unfold startArgs
  rw [append_data _ _ _ q.output.heap,ends,append_data _ _ _ q.output.heap]
  rfl

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
