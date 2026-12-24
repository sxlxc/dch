module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorReset
import Mathlib.Tactic

/-! The refreshed facing exit and intact guard compose with boundary refinement. -/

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

def westEnd (east : Bool) (z : SiteData) (w : BoundRec) :=
  if east then w else z.lo

def eastEnd (east : Bool) (z : SiteData) (w : BoundRec) :=
  if east then z.hi else w

structure Prepared (job : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (g : Heap) (z : SiteData) (east : Bool) (v : Loc)
    (c : PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b)))
    (p₁ p₂ : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b)))
    (u₁ u₂ : Loc) : Prop where
  ready : Stocked job g z east
  aim : ∃ line next, Aim job τ east z line next c
  path : Path job τ east v c
  dom : InnerSpan (UpperChain (oldInner job τ)) c.origin.1
  span : GuardsAt job τ u₁ u₂ p₁.point.1 p₂.point.1
  seg : Border.Interval job.data b τ z.inner p₁ p₂
  keys : z.keys = Candidate.keys z.inner
  bind : ∀ w : BoundRec, w.matches τ (!east) (.selected c) →
    (westEnd east z w).matches τ false p₁ ∧ (eastEnd east z w).matches τ true p₂
  guards : ∀ l d : BoundRec, l.matches τ false p₁ → d.matches τ true p₂ →
    Stamp.Guards τ (edited job τ) (oldInner job τ) (job.x.family τ (!b)) (reface b z l d)

theorem Oriented.layout (hd : Leads s₀ anchor u₁ u₂)
    (cur : s₀.reg (port 0) = anchor.handle) {w : BoundRec}
    (o : Oriented job τ s₀.heap base anchor w c east) :
    let l := westEnd east anchor w
    let d := eastEnd east anchor w
    Ports s₀ l d u₁ u₂ anchor.handle ∧ Border.Payload s₀ base l d anchor.storage ∧
    Legible job s₀.heap l ∧ Legible job s₀.heap d := by

  intro l d
  have ⟨lo,hi⟩ : Legible job s₀.heap l ∧ Legible job s₀.heap d := by
    cases east
    · exact ⟨o.left,o.right⟩
    exact ⟨o.right,o.left⟩
  have ⟨loAddr,b'⟩ : l.addr = anchor.lo.addr ∧ d.addr = anchor.hi.addr := by
    cases east
    · exact ⟨rfl,o.share⟩
    exact ⟨o.share,rfl⟩
  have same : Border.heads l d ++ anchor.storage.keys.toList = pairIds anchor := by
    have eq := o.line
    unfold pairIds Border.heads
    rw [loAddr,b']
    cases east <;> simp [l,d,westEnd,eastEnd,DisjointCoreFront.boundary] at eq ⊢ <;> rw [eq]
  exact ⟨⟨by rw [loAddr];exact hd.1,by rw [b'];exact hd.2.1,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2.1,cur⟩,
    ⟨by rw [same];exact o.region,o.storage,⟨_,lo.link⟩,⟨_,hi.link⟩⟩,lo,hi⟩

theorem Prepared.serves (pre : Preconditions job τ)
    (hd : Leads s₀ anchor u₁ u₂) (cur : s₀.reg (port 0) = anchor.handle)
    (ok : Prepared job τ g anchor east v c p₁ p₂ u₁ u₂)
    (aim : Aim job τ east anchor line next c)
    (out : Reset job τ east anchor line next c g s₀)
    (room : s₀.size + 1 ≤ limit)
    (cap : demand g job.data b (edited job τ) ≤ limit)
    (search : Bool → Update.Query)
    (a₁ a₂ : Contact.Bank) (z : Forward.Aux) (r : Forward.Scratch) :
    ∃ o n ys, (Border.execute b).Runs (Forward.load s₀ a₁ a₂ z r) o n limit ∧
      Outcome job τ g anchor p₁ p₂ o ys (preparation + n) := by

  obtain ⟨base,reg,inside⟩ := ok.ready.layout
  obtain ⟨w,fresh⟩ := reset_legible ok.ready aim out reg
  obtain ⟨pins,payload,l,d⟩ := fresh.layout hd cur
  obtain ⟨lo,hi⟩ := ok.bind _ fresh.matches_
  have size : base.keys.card ≤ g.keys.card := by
    apply Finset.card_le_card
    intro i mi
    exact Finmap.mem_keys.mpr ((reg.domain i).mpr (.inr (Finmap.mem_keys.mp mi)))
  have enough : demand base job.data b (edited job τ) ≤ limit := by
    dsimp only [demand,Refine.peak] at cap ⊢
    omega
  have tree : ∃ col, fastSplitter.closed anchor.handle
      (reface b anchor (westEnd east anchor w) (eastEnd east anchor w)).entries col
      anchor.splitterPhi anchor.storage := by
    have ent : (reface b anchor (westEnd east anchor w) (eastEnd east anchor w)).entries =
        anchor.entries := by simp [SiteData.entries,reface,Candidate.header,ok.keys]
    rw [ent]
    exact ok.ready.tree
  obtain ⟨o,n,j,ys,run,done,a,d',names,paid⟩ := pre.dispatch.serves ok.span inside
    ok.seg lo hi pins payload l d tree (ok.guards _ _ lo hi) room enough search a₁ a₂ z r
  exact ⟨o,n,ys,run,⟨names,base,reg,inside,j,n,done,a,d',paid,rfl⟩⟩

end Anchor
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
