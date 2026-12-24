module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorReuse
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorInput
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPerformed
import Mathlib.Tactic

/-! Attach the renewed anchor to the same normalized chain format used for an inner arc. -/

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

open MachineArc (Signals InputF held SourceArgs)
variable {inv : Signals} {bridge anchor : SiteData} {args : Pair}


open WingChain
def programPin : Fin R_tp ↪ Fin Device := Border.pins.trans (Banks.right Width Forward.Device)
def code (b east : Bool) := WingChain.attach (program b east) programPin

variable {after : Store MachineArc.Device 10} {ys : List SiteData} {time : ℕ}
theorem reuse_done (doc : MachineArc.Performed job τ legalLeft legalRight inv g x w p₁ p₂ u₁ u₂
    start finish after ys time) :
    reused legalLeft legalRight after 0 = .ptr u₁.addr ∧
    reused legalLeft legalRight after 1 = .ptr u₂.addr := by
  obtain ⟨t,raw,n,k,doc,_,eq,_⟩ := doc.proof
  obtain ⟨l,r⟩ := reuse doc
  exact ⟨(eq _).trans l,(eq _).trans r⟩

structure Performed (job : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (g : Heap) (z : SiteData)
    (p q : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b)))
    (o : Store Device 10) (ys : List SiteData) (cost : ℕ) : Prop where
  proof : ∃ t raw n k, Outcome job τ g z p q t raw n ∧
    WingChain.Produced g (pairIds z) raw ys k o programPin ∧ cost = n + 1 + k

theorem Prepared.storage
    (ok : Prepared job τ g anchor east (takeStart east ln) c p₁ p₂ u₁ u₂) :
    fitsStorage anchor := by
  exact Refine.storage_closed ok.ready.tree


theorem wrapped (pre : Preconditions job τ) (sg : Signs job τ)
    (ok : Prepared job τ g anchor east (takeStart east ln) c p₁ p₂ u₁ u₂)
    (src : SourceArgs job inv addr)
    (hold : held inv east bridge anchor ln)
    (west : args 0 = .ptr u₁.addr) (right : args 1 = .ptr u₂.addr)
    (search : Bool → Update.Query) (scratch : InputF) :
    ∃ o zs cost, (code b east).Runs (Banks.store (preload inv args) scratch g) o cost
      (g.keys.card + MachineArc.allowance I xs) ∧ Performed job τ g anchor p₁ p₂ o zs cost := by
  obtain ⟨room,cap⟩ := opening_room job τ g
  obtain ⟨t,n,raw,call,done⟩ := runs pre sg ok src hold west right room cap search scratch
  obtain ⟨base,old,_,now,clean,stack,head,zero⟩ := done.layout
  have physical (i : Fin 10) :
      (Banks.store (preload inv args) t.reg t.heap).reg
        (programPin (DisjointCoreTwoPhase.slot (DisjointCoreTwoPhase.arg i))) = t.reg (MachineArc.note i) :=
    Banks.right_reg ..
  obtain ⟨o,zs,k,go,new,_⟩ := attach_runs programPin call ((physical 3).trans head)
    ((physical 9).trans zero) ⟨_,old,now⟩ stack clean
  refine ⟨_,_,_,go.mono le_rfl (max_le ?_ (done.format_space ok.seg ok.storage call.output_size)),
    ⟨t,raw,n,k,done,new,rfl⟩⟩
  apply Nat.add_le_add_left
  unfold MachineArc.allowance
  exact Nat.mul_le_mul_right _ (by omega)

open MergerCharges
theorem Performed.budget {finalX : Data} {o : Store Device 10} {c' e' : ℝ}
    (doc : Performed job τ g anchor p₁ p₂ o ys time)
    (range : OpenRange job τ p₁.point.1 p₂.point.1 c' e')
    (geo : Cross.Model τ (painted τ I K) I job.x (Axis.columns τ (painted τ I K) job.x))
    (step : PaintedStep first) :
    OpenBudget first finalX (siteReserve anchor) ys time (rate + OpenBudget.formatPrice 57 + 1) 57 := by
  obtain ⟨_,_,n,k,receipt,new,rfl⟩ := doc.proof
  have paid := ((receipt.budget (finalX:=finalX) range geo step).format new.table new.fee).overhead 1
  rwa [show 1 + (n + k) = n + 1 + k by omega] at paid
end Anchor
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
