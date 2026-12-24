module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRun
import Mathlib.Tactic

/-! Package the returned ordered cells, their cost, and an exact statement of the heap region they replace. -/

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

/-- A returned arc consumes the two stores and exactly its two outer descriptors.
The old header words stay live until the caller updates both incident lists. -/
structure Receipt (job : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (left right : Bool) (inv : Signals) (g : Heap) (x w : SiteData)
    (p q : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b)))
    (lo hi : Loc) (start finish : Word) (out : Store Device 10) (ys : List SiteData)
    (n : ℕ) : Prop where
  guards : GuardsAt job τ lo hi p.point.1 q.point.1
  result : ∃ st r t, out = finished inv st r t ∧
    Ready x w lo hi start finish (packetA left right (before st inv)) (packetB left right (before st inv)) ∧
    Outcome job τ st.heap x w p q t ys n
  layout : ∃ base, Region g base (allocation x w) ∧ Contains (floorHeap job) base ∧
    Region out.heap base (ys.flatMap SiteData.ids)


theorem Receipt.returned (doc : Receipt job τ legalLeft legalRight inv g x w p₁ p₂ u₁ u₂ start finish after ys time) :
    Returned τ p₁ p₂ newTable ys := by
  obtain ⟨_,_,_,_,_,done⟩ := doc.result
  exact done.cells

theorem Receipt.paid {finalX : Data}
    (doc : Receipt job τ legalLeft legalRight inv g x w p₁ p₂ u₁ u₂ start finish after ys time)
    (geo : Cross.Model τ (painted τ I K) I job.x priorCols)
    (step : PaintedStep first) (marked : Second.marked τ ys ⊆ marks τ finalX) :
    TreeBill (siteReserve x + siteReserve w) (archiveReserve ys) time
      (rate * Traversal.available first finalX) := by
  obtain ⟨_,_,_,_,_,done⟩ := doc.result
  obtain ⟨_,_,_,_,_,_,range⟩ := doc.guards.range
  exact done.charge range geo step marked

theorem run (pre : Preconditions job τ) (src : SourceArgs job inv tag)
    (test : (inspect legalLeft legalRight).Runs (Banks.store inv pad g)
      (Banks.store inv st.reg st.heap) (inspectFee legalLeft) g.keys.card)
    (same : st.heap.keys = g.keys)
    (kept : ∀ i ∉ allocation x w, st.heap.lookup i = g.lookup i)
    (input : PreparedArc job τ legalLeft legalRight st.heap x w vs₀ p₁ p₂ u₁ u₂ start finish)
    (ok : Ready x w u₁ u₂ start finish
      (packetA legalLeft legalRight (before st inv)) (packetB legalLeft legalRight (before st inv)))
    (room : Space job τ g x w vs₀ limit) (search : Bool → Update.Query)

    (blank : Fin Width → Word) :
    ∃ t ys n, (routine b legalLeft legalRight).Runs (board inv pad blank g)
        t (overhead legalLeft legalRight + n) limit ∧
      Receipt job τ legalLeft legalRight inv g x w p₁ p₂ u₁ u₂ start finish t ys n := by
  obtain ⟨r,t,ys,n,go,done⟩ := combine pre src test same input ok room search blank
  obtain ⟨base,old,inc,new,_⟩ := done.layout
  have renew : Region g base (allocation x w) :=
    old.update same.symm (fun i m => (kept i (fun hit => old.free _ hit m)).symm)
  exact ⟨_,ys,n,go,input.guards,⟨st,r,t,rfl,ok,done⟩,base,renew,inc,new⟩

end MachineArc
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
