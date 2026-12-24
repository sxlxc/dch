module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAssemble
import Mathlib.Tactic

/-! Feed the newly stitched root directly into the sweep, preserving both supplied brackets. -/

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

namespace MachineArc
abbrev Width := 124+Forward.Device
abbrev Board := Store Width 10
abbrev Inputs124 := Fin 124 → Word
abbrev InputF := Fin Forward.Device → Word
def note (i : Fin 10) := Forward.pin (DisjointCoreTwoPhase.slot (DisjointCoreTwoPhase.arg i))
variable {a₁ : Inputs124} {a₂ : InputF} {st₀ : ArchivePath.State}

def program (b left right : Bool) : Routine Width 10 :=
  Banks.feed (Arc.stitch left right) (Border.execute b) 0 (Forward.pin (port 0))

structure Ready (x w : SiteData) (lo hi : Loc) (start finish : Word)
    (a₁ : Inputs124) (a₂ : InputF) : Prop where
  left : a₁ 0 = x.handle
  right : a₁ 32 = w.handle
  stop : a₁ 34 = start
  first : a₁ 33 = finish
  low : a₂ (note 0) = .ptr x.lo.addr
  high : a₂ (note 1) = .ptr w.hi.addr
  west : a₂ (note 2) = .ptr lo.addr
  east : a₂ (note 3) = .ptr hi.addr
  empty : a₂ (note 4) = .nil

theorem decode (o : Forward.Memory) :
    ∃ a b z r, o = Forward.load (RegisterMap.gather Border.pins o) a b z r := by
  let t := o.base (R:=Forward.Width) (K:=32)
  let p := t.base (R:=Forward.N) (K:=9)
  obtain ⟨s,a,b,eq⟩ := Forward.unpack p
  have rebuild : o = Forward.load s a b (t.extra (R:=Forward.N) (K:=9))
      (o.extra (R:=Forward.Width) (K:=32)) := by
    unfold Forward.load Forward.state
    rw [←eq]
    exact ((congrArg (fun v : Store Forward.Width 10 => v.extend
        (o.extra (R:=Forward.Width) (K:=32))) (Store.extend_base t)).trans
      (Store.extend_base o)).symm
  refine ⟨a,b,t.extra (R:=Forward.N) (K:=9),o.extra (R:=Forward.Width) (K:=32),?_⟩
  conv => rhs;arg 1;rw [rebuild,Border.at_load]
  exact rebuild

def transfer (a : InputF) (u : ArchivePath.State) : Forward.Memory :=
  (Store.mk a u.heap).put (Forward.pin (port 0)) (u.reg 0)

theorem Ready.ports (ok : Ready x w u₁ u₂ start finish a₁ a₂) (t : ArchivePath.State) :
    Ports (RegisterMap.gather Border.pins (transfer a₂ t)) x.lo w.hi u₁ u₂ (t.reg 0) := by
  have at_ (i : Fin 10) :
      DisjointCoreTwoPhase.saved (RegisterMap.gather Border.pins (transfer a₂ t)) (DisjointCoreTwoPhase.arg i) = a₂ (note i) := by
    change Function.update a₂ (Forward.pin (port 0)) (t.reg 0)
      (Forward.pin (DisjointCoreTwoPhase.slot (DisjointCoreTwoPhase.arg i))) = _
    exact Function.update_of_ne (fun eq => DisjointCoreTwoPhase.apart _ _ (Border.pins.injective eq)) _ _
  refine ⟨(at_ _).trans ok.low,(at_ _).trans ok.high,(at_ _).trans ok.west,
    (at_ _).trans ok.east,(at_ _).trans ok.empty,?_⟩
  exact Function.update_self (Forward.pin (port 0)) (t.reg 0) a₂

end MachineArc
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
