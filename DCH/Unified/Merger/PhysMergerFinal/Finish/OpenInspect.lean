module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenMove
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSubmit
import Mathlib.Tactic

/-! Read the packet predecessor, refreshing an old descriptor only for a one-sided arc. -/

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
variable {inv : Signals} {ah : CopyRegs} {arc guard : SiteData}

variable {line : Line} {i : ℕ}

def trigger (east : Bool) (i : Fin R_tp) : Source 52 :=
  if i = high 0 then .copy (takeBank east 0)
  else if i = high 1 then .copy 50
  else if i = high 2 then .copy 49 else .nil

def starting (east : Bool) (inv : Signals) (g : Heap) : Tape :=
  ⟨Dock.data (trigger east) inv,g⟩

def top : Step R_tp 10 := .read (high 2) 3 (high 11)

def opening (l r : Bool) : Machine :=
  if l && r then top.toRoutine (port 27) else refresh (!l)

def inspect (l r : Bool) : Routine CopyWidth 10 :=
  Block.stage 51 (trigger (!l)) (opening l r)

def inspectFee (l : Bool) := Dock.cost 51 (trigger (!l)) + 1 + 55

theorem start_ready (src : SourceArgs job inv addr) (mark : addr = .ptr i)
    (stock : held inv east arc guard ln) :
    Seed (starting east inv g) arc job.hi i := by
  constructor <;> simp (disch := first | apply Exact.high_ne;decide | exact apart _ _ | exact (apart _ _).symm | apply Fusion.ports;decide | decide) [starting,Dock.data,trigger,Source.value,(old_words stock).1,src.mark,mark,src.hi,
    show high 1 ≠ high 0 from Exact.high_ne (by decide),
    show high 2 ≠ high 0 from Exact.high_ne (by decide),
    show high 2 ≠ high 1 from Exact.high_ne (by decide),
    show high 15 ≠ high 0 from Exact.high_ne (by decide),
    show high 15 ≠ high 1 from Exact.high_ne (by decide),
    show high 15 ≠ high 2 from Exact.high_ne (by decide)]

theorem inspect_one (src : SourceArgs job inv addr) (stock : held inv east arc guard ln)
    (ctx : Scope q g arc) (rim : Rim job τ div addr e test)
    (old : Pull.Retrieved q east arc guard τ c' ln)
    (last : q.output.heap.lookup job.hi.addr = some metal) (pad : Fin R_tp → Word) :
    ∃ v : Tape, (inspect (!east) east).Runs (Banks.store inv pad g) (Banks.store inv v.reg v.heap)
      (inspectFee (!east)) g.keys.card ∧ Keys v test (metal 3) ∧
        v.heap = revise g east arc ln test := by

  obtain ⟨i,mark,rd⟩ := rim.read
  obtain ⟨v,run,keys,heap⟩ := refresh_runs (east:=east)
    (start_ready (g:=g) src mark stock) (ctx.divs i _ rd) (ctx.rows (source_rows old.stock old.stroke))
    (ctx.backlink rim.first.1) (ctx.backlink rim.first.2) (ctx.backlink rim.second.1)
    (ctx.backlink rim.second.2) (ctx.top last)
  have go := Block.stage_runs 51 (trigger east) _ pad src.nil run
  have name : opening (!east) east = refresh east := by cases east <;> rfl
  rw [inspect,inspectFee,name,Bool.not_not]
  exact ⟨v,go.mono le_rfl (max_le le_rfl le_rfl),keys,heap⟩

theorem inspect_pair (src : SourceArgs job inv addr)
    (last : g.lookup job.hi.addr = some metal) (pad : Fin R_tp → Word) :
    ∃ v : Tape, (inspect true true).Runs (Banks.store inv pad g) (Banks.store inv v.reg v.heap)
      (inspectFee true) g.keys.card ∧ v.reg (high 11) = metal 3 ∧ v.heap = g := by
  let s := starting false inv g
  have key : s.reg (high 2) = .ptr job.hi.addr := by
    simp (disch := first | apply Exact.high_ne;decide | exact apart _ _ | exact (apart _ _).symm | apply Fusion.ports;decide | decide) [s,starting,Dock.data,trigger,Source.value,src.hi,
      show high 2 ≠ high 0 from Exact.high_ne (by decide),show high 2 ≠ high 1 from Exact.high_ne (by decide)]
  have ev : top.exec s = some (s.put (high 11) (metal 3)) := by
    simp [top,Step.exec,key,show s.heap = g from rfl,last]
  have first : (opening true true).Runs s (s.put (high 11) (metal 3)) 55 s.size :=
    (Step.sound _ (port 27) ev).1.mono (by decide) le_rfl
  have go := Block.stage_runs 51 (trigger false) _ pad src.nil first
  exact ⟨_,go.mono le_rfl (max_le le_rfl le_rfl),by simp [Store.put],rfl⟩

end MachineArc
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
