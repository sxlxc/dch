module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorPrime
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAnchorWrite
import Mathlib.Tactic

/-! Probe and record the new facing ray without allocating rows. -/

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

def probe (east : Bool) : Routine R_tp 10 :=
  .seq (port 27) ((initiation east).toRoutine (port 27))
    (.seq (port 27) (walk east 37)
      (.seq (port 27) ((prime east).toRoutine (port 27))
        (.seq (port 27) (Ribbon.beginAt (!east))
          (.seq (port 27) (Ribbon.walk (!east)) ((rewrite east).toRoutine (port 27))))))

def fee := 50 + Ribbon.unitCost*37 + max (Wing.startFee true) (Wing.startFee false) +
  max (Ribbon.fee true 18) (Ribbon.fee false 18)

structure Reset (job : Work root I J K G u b flip p xs h f src out) (τ : Params) (east : Bool)
    (z : SiteData) (line : Line) (next : Loc)
    (c : PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b)))
    (g : Heap) (t : DisjointCoreTwoPhase.State) : Prop where
  result : ∃ a y rt,
    t.heap = g.insert line.addr (lineRow (completed east z line next a y rt)) ∧
    Scan.Contact τ (if !east then c.left else c.right) a y
      (shot b (!east) z line next).line ∧ Wing.RayHit job.data (!b) a y rt

theorem probe_runs (hd : Leads s₀ anchor u₁ u₂)
    (cur : bankRegs s₀ 12 = .ptr v.cache) (empty : bankRegs s₀ 15 = .nil)
    (drv : Dispatch job τ) (sg : Signs job τ)
    (aim : Aim job τ east anchor line next c)
    (path : Anchor.Path job τ east v c)
    (dom : InnerSpan (UpperChain (oldInner job τ)) c.origin.1)
    (row : s₀.heap.lookup (faceD).addr = some (boundRow faceD))
    (ls : s₀.heap.lookup line.addr = some (lineRow line))
    (inc : Contains (floorHeap job) s₀.heap) :
    ∃ t, (probe east).Runs s₀ t fee s₀.size ∧ Leads t anchor u₁ u₂ ∧
      t.reg (port 0) = anchor.handle ∧ Reset job τ east anchor line next c s₀.heap t := by

  obtain ⟨s₁,g₁,h₁,lead,visit,nb⟩ := initiation_runs hd cur empty aim row inc
  have org : (faceD).vertex.eval τ = c.origin := by
    cases east <;> exact aim.probe.setup.vertex
  have tag := cache_tag aim.approach.1
  have ready : (Exact.point (faceD).vertex).ready (floorHeap job) := ⟨tag,tag,tag,tag⟩
  obtain ⟨s₂,w,g₂,keep,gap,br,hl,hr⟩ := locate (surface drv) ready (sg _ aim.source)
    (by rw [org];exact dom) (by rw [h₁];exact inc) visit path.source path.exposed
    (by rw [org];exact path.side) (n:=37) (by rw [org];exact path.price)
  have now := lead.keep (s₁:=s₂) (fun i lt => keep.2 i (by omega) (by omega))
  have h₂ := keep.1.trans h₁
  obtain ⟨s₃,g₃,h₃,k₃,arm,start⟩ := prime_runs (line:=line) now w drv
    ((keep.2 _ (by decide) (by decide)).trans visit.2.2.1)
    ((keep.2 _ (by decide) (by decide)).trans nb) (by rw [h₂];exact inc) gap hl hr
  rw [org] at br
  obtain ⟨s₄,g₄,h₄,k₄,enter⟩ := aim.probe.begin_runs arm
    (gap.start (!east) ⟨br.left,br.right.le⟩) start
  have h₄' := h₄.trans (h₃.trans h₂)
  obtain ⟨s₅,g₅,h₅,k₅,rr,a,y,rt,hit,ct,_,ray⟩ :=
    Ribbon.walk_runs aim.probe (by rw [h₄'];exact inc) enter
  have same := h₅.trans h₄'
  have kept := bank_keep (k₅.trans (k₄.trans k₃))

  obtain ⟨t,g₆,end_,out,ptr⟩ := rewrite_runs
    (now.keep (s₁:=s₅) (fun i _ => congrFun kept i)) aim (by rw [same];exact row)
    (by rw [same];exact ls) rr hit
  rw [same] at end_
  have seq := Routine.seq_runs (port 27) g₁ (Routine.seq_runs (port 27) g₂
    (Routine.seq_runs (port 27) g₃ (Routine.seq_runs (port 27) g₄
      (Routine.seq_runs (port 27) g₅ g₆))))
  refine ⟨t,seq.mono ?_ ?_,out,ptr,a,y,rt,end_,ct,ray⟩
  · have beam : Ribbon.fee (!east) (Ribbon.budget (!east) c + 2) ≤ Ribbon.fee (!east) 18 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right path.beam 2)) _
    unfold fee
    cases east <;> simp only [Bool.not_true,Bool.not_false] at beam ⊢ <;> omega
  have s₂' := g₂.output_size.trans g₁.output_size
  have s₃' := g₃.output_size.trans s₂'
  have s₄' := g₄.output_size.trans s₃'
  have s₅' := g₅.output_size.trans s₄'
  have := g₁.output_size
  omega
end Anchor
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
