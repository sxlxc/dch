module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenReceipt
import Mathlib.Tactic

/-! A one-sided repair consumes a descriptor at the first or last ticket, even after the other side has run. -/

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

variable {after : Store Device 10}

def firstLoc (east : Bool) (ln : Line) (test : Exact.Query) :=
  if east then test.a else ln.a
def lastLoc (east : Bool) (ln : Line) (test : Exact.Query) :=
  if east then ln.b else test.b
def initialAddr (east : Bool) (lo : Loc) (test : Exact.Query) :=
  Word.ptr (if east then test.c.addr else lo.addr)
def finalAddr (east : Bool) (last : TieBookWrapper.Row) (test : Exact.Query) :=
  if east then last 3 else Word.ptr test.c.addr

theorem run_single (pre : Preconditions job τ) (src : SourceArgs job inv addr)
    (stock : held inv east arc guard ln)
    (ctx : Scope q g arc) (rim : Rim job τ div addr e test)
    (old : Pull.Retrieved q east arc guard τ c' ln)
    (mem : arc ∈ job.data.both)
    (last : q.output.heap.lookup job.hi.addr = some metal)
    (input : PreparedArc job τ (!east) east (revise q.output.heap east arc ln test)
      (westSite east arc ln test) (eastSite east arc ln test) vs₀ p₁ p₂
      (firstLoc east ln test) (lastLoc east ln test)
      (initialAddr east job.lo test) (finalAddr east metal test))
    (room : Space job τ g (westSite east arc ln test) (eastSite east arc ln test) vs₀ limit)
    (search : Bool → Update.Query)
    (pad : Fin R_tp → Word) (blank : Fin Width → Word) :
    ∃ t ys n, (routine b (!east) east).Runs (board inv pad blank g)
        t (overhead (!east) east + n) limit ∧
      Receipt job τ (!east) east inv g (westSite east arc ln test) (eastSite east arc ln test)
        p₁ p₂ (firstLoc east ln test) (lastLoc east ln test)
        (initialAddr east job.lo test) (finalAddr east metal test) t ys n := by

  obtain ⟨v,inspect,keys,heap⟩ := inspect_one q src stock ctx rim old last pad
  have row := source_rows old.stock old.stroke
  have perm := allocation_eq (fresh:=test) row
  have change : PreparedArc job τ (!east) east v.heap
      (westSite east arc ln test) (eastSite east arc ln test) vs₀ p₁ p₂
      (firstLoc east ln test) (lastLoc east ln test)
      (initialAddr east job.lo test) (finalAddr east metal test) := by
    rw [heap]
    refine move input (ctx.floor pre mem row) ?_
    exact fun _ m _ read => revise_move ctx ((ids_sub arc).subset (perm.mem_iff.mp m)) read
  refine run pre src inspect ?_ ?_ change ?_ room search blank
  · rw [heap,revise,(ctx.rows row).domain]
  · intro i off
    rw [heap]
    exact desc_lookup (ctx.rows row) (fun mi => off (perm.mem_iff.mpr (desc_mem _ mi)))
  cases east
  · exact west_ready src stock keys
  exact east_ready src stock keys

end MachineArc
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
