module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenProceeds
import Mathlib.Tactic

/-! Select the arc splitter roots, packet bounds and directions from the cached headers and divider. -/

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
variable {a₁ : Inputs124} {a₂ : InputF} {st₀ : ArchivePath.State}

variable {t : Forward.Memory} {ys : List SiteData} {time : ℕ}

open BackPrep (Source)
abbrev Signals := Fin 52 → Word
abbrev CopyWidth := 52+R_tp
abbrev CopyRegs := Fin CopyWidth → Word
variable {inv : Signals} {ah : CopyRegs} {arc guard : SiteData}

def takeBank (east : Bool) (i : Fin 24) : Fin 52 :=
  if east then ⟨24+i.val,by omega⟩ else ⟨i.val,by omega⟩

def held (inv : Signals) (east : Bool) (arc guard : SiteData) (l : Line) :=
  ∀ i, inv (takeBank east i) =
    (Pull.loaded ⟨Function.update (fun _ => .nil) 0 (.ptr arc.addr),∅⟩ east arc guard l).reg i

structure SourceArgs (job : Work root I J K G u b flip p xs h f src out) (inv : Signals)
    (tag : Word) : Prop where
  lo : inv 48 = .ptr job.lo.addr
  hi : inv 49 = .ptr job.hi.addr
  mark : inv 50 = tag
  nil : inv 51 = .nil

def raw (i : Fin 52) : Fin CopyWidth := Fin.castAdd R_tp i
def key (i : Fin 32) : Fin CopyWidth := Fin.natAdd 52 (high i)
def before (s : Tape) (inv : Signals) : CopyRegs := (Banks.store inv s.reg s.heap).reg

def firstBank (l r : Bool) (i : Fin 124) : Source CopyWidth :=
  if i = 0 then (if l then .copy (raw 4) else .nil)
  else if i = 32 then (if r then .copy (raw 28) else .nil)
  else if i = 34 then .copy (if l then raw 48 else key 10)
  else if i = 33 then .copy (if r then key 11 else key 10)
  else .nil

def secondBank (l r : Bool) (i : Fin Forward.Device) : Source CopyWidth :=
  if i = note 0 then .copy (if l then raw 2 else raw 26)
  else if i = note 1 then .copy (if r then raw 27 else raw 3)
  else if i = note 2 then .copy (if l then raw 13 else key 4)
  else if i = note 3 then .copy (if r then raw 38 else key 5)
  else .nil

def panel (l r : Bool) : Fin Width → Source CopyWidth :=
  Fin.addCases (firstBank l r) (secondBank l r)

abbrev packetA (l r : Bool) := Dock.data (firstBank l r)
abbrev packetB (l r : Bool) := Dock.data (secondBank l r)

theorem panel_rows (l r : Bool) (a : CopyRegs) (g : Heap) :
    (⟨Dock.data (panel l r) a,g⟩ : Board) = Banks.store (packetA l r a) (packetB l r a) g := by
  apply (Store.mk.injEq ..).mpr
  refine ⟨?_,rfl⟩
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp [Dock.data,panel,packetA,packetB]

theorem old_words (stock : held inv east arc guard ln) :
    inv (takeBank east 0) = .ptr arc.addr ∧ inv (takeBank east 2) = .ptr arc.lo.addr ∧
    inv (takeBank east 3) = .ptr arc.hi.addr ∧ inv (takeBank east 4) = arc.handle ∧
    inv (takeBank east 10) = .ptr ln.addr ∧ inv (takeBank east 13) = .ptr ln.a.addr ∧
    inv (takeBank east 14) = .ptr ln.b.addr := by
  unfold held at stock
  simp [stock,Pull.loaded,Pull.withHeads,Pull.withLine,Store.put]

@[simp] theorem on_key (i : Fin 32) : before st inv (key i) = st.reg (high i) := by
  simp [before,key,Banks.store,Store.extend]

@[simp] theorem on_raw (i : Fin 52) : before st inv (raw i) = inv i := by
  simp [before,raw,Banks.store,Store.extend]

@[simp] theorem note_inj {i j : Fin 10} : note i = note j ↔ i = j := by
  constructor
  · intro eq
    apply Fin.ext
    have v := congrArg Fin.val eq
    exact Nat.add_left_cancel (show _ + i.val = _ + j.val from v)
  exact congrArg note

theorem west_ready (src : SourceArgs job inv addr) (held_ : held inv false arc guard ln)
    (found : Keys st test finish) :
    Ready arc (dummy (edge false arc ln test)) ln.a test.b (.ptr job.lo.addr) (.ptr test.c.addr)
      (packetA true false (before st inv)) (packetB true false (before st inv)) := by
  have bank := old_words held_
  change inv 0 = _ ∧ inv 2 = _ ∧ inv 3 = _ ∧ inv 4 = _ ∧ inv 10 = _ ∧ inv 13 = _ ∧ inv 14 = _ at bank
  constructor <;> simp +decide [packetA,packetB,Dock.data,firstBank,secondBank,Source.value,bank,
    src.lo,found.east,found.at_,dummy,Candidate.header,edge,Refresh.bound]
  rfl

end MachineArc
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
