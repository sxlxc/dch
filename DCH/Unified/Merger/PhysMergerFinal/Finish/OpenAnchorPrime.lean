module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorStart
import Mathlib.Tactic

/-! Arrange the ray registers while retaining the outer cell handles. -/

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

variable {s₀ s₁ : DisjointCoreTwoPhase.State}

private theorem remote (i j : Fin 32) : high i ≠ port j := DisjointCoreTwoPhase.apart _ _

def prime (east : Bool) : Step R_tp 10 := .seqList [
  .copy (high (if east then 1 else 0)) (port 16),
  .copy (high (if east then 11 else 6)) (port 17),
  .copy (high (if east then 6 else 11)) (port 18),
  .clear (port 31),
  .read (high 13) 6 (port (if !east then 20 else 19))]

theorem prime_runs (hd : Leads s₀ anchor u₁ u₂) (w : ColumnRay.Window)
    (drv : Dispatch job τ)

    (vertex : bankRegs s₀ 6 = .ptr (faceD).vertex.cache)
    (nb : bankRegs s₀ 11 = .ptr next.cache)
    (inc : Contains (floorHeap job) s₀.heap)
    (gap : Ribbon.Gap job.data (!b) w.l w.r)
    (hl : bankRegs s₀ (if east then 13 else 12) = .ptr w.l.cache)
    (hr : bankRegs s₀ (if east then 12 else 13) = .ptr w.r.cache) :
    ∃ t, ((prime east).toRoutine (port 27)).Runs s₀ t 9 s₀.size ∧
      t.heap = s₀.heap ∧ DisjointCoreTwoPhase.saved t = DisjointCoreTwoPhase.saved s₀ ∧
      Ribbon.Armed (floorHeap job) (shot b (!east) anchor line next) t ∧
      t.reg (port (if !east then 20 else 19)) = .ptr (if !east then w.r else w.l).addr := by
  let x := if !east then w.r else w.l
  have mx : x ∈ static := by unfold x;split <;> first | exact gap.right | exact gap.left
  obtain ⟨_,rd,_,_,_,link⟩ := (surface drv).lane.cache _ mx
  have start : s₀.reg (high 13) = .ptr x.cache := by cases east <;> [exact hr;exact hl]

  let j := shot b (!east) anchor line next
  have ha : s₀.reg (high (if east then 11 else 6)) = .ptr j.line.a.cache := by
    cases east <;> [exact vertex;exact nb]
  have hb : s₀.reg (high (if east then 6 else 11)) = .ptr j.line.b.cache := by
    cases east <;> [exact nb;exact vertex]
  let t := ((((s₀.put (port 16) (.ptr j.site.addr)).put (port 17) (.ptr j.line.a.cache)).put
    (port 18) (.ptr j.line.b.cache)).put (port 31) .nil).put
    (port (if !east then 20 else 19)) (.ptr x.addr)
  have hp : s₀.reg (high (if east then 1 else 0)) = .ptr j.site.addr := by
    cases east <;> [exact hd.1;exact hd.2.1]
  have ev : (prime east).exec s₀ = some t := by
    simp (disch := exact remote _ _) [prime,Step.seqList,Step.exec,Store.put,hp,ha,hb,start,inc _ _ rd,
      link,t]
  refine ⟨t,(Step.sound _ _ ev).1.mono (by cases east <;> decide) le_rfl,rfl,?_,⟨?_,inc⟩,?_⟩
  · funext i
    simp [t,Store.put,Fusion.reg_saved,DisjointCoreTwoPhase.apart]
  · change Wing.RayRegs t j
    unfold Wing.RayRegs
    cases east <;> simp (disch := apply Fusion.ports;decide) [t,Store.put]
  simp [t,x,Store.put]

end Anchor
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
