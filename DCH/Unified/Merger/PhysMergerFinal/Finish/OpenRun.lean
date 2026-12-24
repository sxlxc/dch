module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenInspect
import Mathlib.Tactic

/-! One physical routine redirects the contact, merges its candidates and starts the charged sweep. -/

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

variable {tag : Word} {pad : Fin R_tp → Word} {blank : Fin Width → Word}

abbrev Device := CopyWidth+Width
def routine (b l r : Bool) : Routine Device 10 :=
  .seq (Fin.castAdd Width (raw 51)) ((inspect l r).bank Width) (prepareProgram b l r)
def overhead (l r : Bool) := inspectFee l + 1 + prepareFee l r
def board (inv : Signals) (pad : Fin R_tp → Word) (blank : Fin Width → Word) (g : Heap) :=
  (Banks.store inv pad g).extend blank
def finished (inv : Signals) (v : Tape) (r : Inputs124) (t : Forward.Memory) :=
  Banks.store (before v inv) (Banks.store r t.reg t.heap).reg t.heap

structure Space (job : Work root I J K G u b flip p xs h f src out)
    (τ : Params) (g : Heap) (x w : SiteData) (rows : List Loc) (limit : ℕ) : Prop where
  merge : mergePeak ⟨fun _ => .nil,g⟩ x w rows g + 1 ≤ limit
  scan : demand g job.data b (edited job τ) ≤ limit

theorem Space.alter (room : Space job τ g x w vs₀ limit) (same : g'.keys = g.keys) :
    Space job τ g' x w vs₀ limit := by
  constructor
  · simpa only [mergePeak,Store.size,same] using room.merge
  simpa only [demand,Refine.peak,same] using room.scan

theorem Space.before (room : Space job τ g x w vs₀ limit) : g.keys.card ≤ limit := by
  have old := room.merge
  simp only [mergePeak,Store.size] at old
  omega

theorem combine (pre : Preconditions job τ) (src : SourceArgs job inv tag)
    (test : (inspect legalLeft legalRight).Runs (Banks.store inv pad g)
      (Banks.store inv st.reg st.heap) (inspectFee legalLeft) g.keys.card)
    (same : st.heap.keys = g.keys)
    (input : PreparedArc job τ legalLeft legalRight st.heap x w vs₀ p₁ p₂ u₁ u₂ start finish)
    (ok : Ready x w u₁ u₂ start finish
      (packetA legalLeft legalRight (before st inv)) (packetB legalLeft legalRight (before st inv)))
    (room : Space job τ g x w vs₀ limit) (search : Bool → Update.Query)
    (blank : Fin Width → Word) :
    ∃ r t ys n, (routine b legalLeft legalRight).Runs (board inv pad blank g)
        (finished inv st r t) (overhead legalLeft legalRight + n) limit ∧
      Outcome job τ st.heap x w p₁ p₂ t ys n := by
  have next := room.alter same
  obtain ⟨r,o,ys,n,run,out⟩ := submit pre input src ok next.merge next.scan search blank
  have path := Routine.seq_runs (Fin.castAdd Width (raw 51)) ((inspect legalLeft legalRight).bank_runs
    blank test) run
  refine ⟨_,_,_,_,path.mono ?_ (max_le room.before le_rfl),out⟩
  simp only [overhead,Nat.add_assoc,le_refl]

end MachineArc
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
