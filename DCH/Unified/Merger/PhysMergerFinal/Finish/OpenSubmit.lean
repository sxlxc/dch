module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRegisters
import Mathlib.Tactic

/-! Set the sweep registers for one-sided and joined repairs, keeping both old headers available. -/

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

theorem east_ready (_src : SourceArgs job inv addr) (held_ : held inv true arc guard rn)
    (found : Keys st test finish) :
    Ready (dummy (edge true arc rn test)) arc test.a rn.b (.ptr test.c.addr) finish
      (packetA false true (before st inv)) (packetB false true (before st inv)) := by
  have bank := old_words held_
  change inv 24 = _ ∧ inv 26 = _ ∧ inv 27 = _ ∧ inv 28 = _ ∧ inv 34 = _ ∧ inv 37 = _ ∧ inv 38 = _ at bank
  constructor <;> simp +decide [packetA,packetB,Dock.data,firstBank,secondBank,Source.value,bank,
    found.west,found.at_,found.prior,dummy,Candidate.header,edge,Refresh.bound]
  rfl

theorem both_ready {other : SiteData} (src : SourceArgs job inv addr)
    (left : held inv false x guard ln) (right : held inv true w other rn)
    (found : st.reg (high 11) = finish) :
    Ready x w ln.a rn.b (.ptr job.lo.addr) finish
      (packetA true true (before st inv)) (packetB true true (before st inv)) := by
  have bank := old_words left
  have next := old_words right
  change inv 0 = _ ∧ inv 2 = _ ∧ inv 3 = _ ∧ inv 4 = _ ∧ inv 10 = _ ∧ inv 13 = _ ∧ inv 14 = _ at bank
  change inv 24 = _ ∧ inv 26 = _ ∧ inv 27 = _ ∧ inv 28 = _ ∧ inv 34 = _ ∧ inv 37 = _ ∧ inv 38 = _ at next
  constructor <;> simp +decide [packetA,packetB,Dock.data,firstBank,secondBank,Source.value,bank,
    next,src.lo,found]

def prepareProgram (b l r : Bool) := Block.stage (raw 51) (panel l r) (program b l r)
def prepareFee (l r : Bool) := Dock.cost (raw 51) (panel l r) + 1

theorem submit
    (pre : Preconditions job τ)
    (input : PreparedArc job τ legalLeft legalRight st.heap x w vs₀ p₁ p₂ u₁ u₂ start finish)
    (src : SourceArgs job inv addr)
    (ok : Ready x w u₁ u₂ start finish
      (packetA legalLeft legalRight (before st inv)) (packetB legalLeft legalRight (before st inv)))
    (room : mergePeak ⟨packetA legalLeft legalRight (before st inv),st.heap⟩
      x w vs₀ st.heap + 1 ≤ limit)
    (cap : demand st.heap job.data b (edited job τ) ≤ limit) (search : Bool → Update.Query)
    (blank : Fin Width → Word) :
    ∃ r : Inputs124, ∃ o : Forward.Memory, ∃ ys n, (prepareProgram b legalLeft legalRight).Runs
        (Banks.store (before st inv) blank st.heap)
        (Banks.store (before st inv) (Banks.store r o.reg o.heap).reg o.heap)
        (prepareFee legalLeft legalRight + n) limit ∧
      Outcome job τ st.heap x w p₁ p₂ o ys n := by

  obtain ⟨r,o,ys,n,run,done⟩ := program_runs pre input ok room cap search
  rw [←panel_rows] at run
  have nil : before st inv (raw 51) = .nil := (on_raw _).trans src.nil
  have go := Block.stage_runs (raw 51) (panel legalLeft legalRight) _ blank nil run
  exact ⟨_,o,ys,n,go.mono le_rfl (max_le run.input_size le_rfl),done⟩

end MachineArc
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
