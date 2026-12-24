module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenMachine
import Mathlib.Tactic

/-! Composition of the merge and the protected wing scan on a common register bank. -/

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

theorem partition_size (part : Partition job g x w middle base) :
    base.keys.card ≤ middle.keys.card ∧ middle.keys.card ≤ g.keys.card := by
  constructor
  · apply Finset.card_le_card
    intro i m
    rw [Finmap.mem_keys,part.rows.domain]
    exact .inr (Finmap.mem_keys.mp m)
  apply Finset.card_le_card
  intro i m
  rw [Finmap.mem_keys,part.sp.eq,Finmap.mem_union,Finmap.mem_union]
  exact .inr (.inr (Finmap.mem_keys.mp m))

structure Outcome (job : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (g : Heap) (x w : SiteData)
    (l d : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b)))
    (o : Forward.Memory) (ys : List SiteData) (time : ℕ) : Prop where
  named : References job.data b ys
  frame : ∃ middle base, Partition job g x w middle base ∧
    ∃ j : Refine.Job (edited job τ) (oldInner job τ) (job.x.family τ (!b)),
      ∃ m n, Solved job.data b τ j (182 + damage job τ) o ys n (Reverse.table job τ) base ∧
        j.a = l ∧ j.d = d ∧
        m + siteReserve j.z ≤ siteReserve x + siteReserve w + Border.allowanceRate * (1+xs.length) ∧
        time = m+1+(1+1+n)

theorem program_runs
    (pre : Preconditions job τ)
    (input : PreparedArc job τ legalLeft legalRight g x w vs₀ p₁ p₂ u₁ u₂ start finish)
    (ok : Ready x w u₁ u₂ start finish a₁ a₂)
    (room : mergePeak ⟨a₁,g⟩ x w vs₀ g + 1 ≤ limit)
    (cap : demand g job.data b (edited job τ) ≤ limit) (search : Bool → Update.Query) :
    ∃ r, ∃ o : Forward.Memory, ∃ ys n, (program b legalLeft legalRight).Runs
        (Banks.store a₁ a₂ g) (Banks.store r o.reg o.heap) n limit ∧
      Outcome job τ g x w p₁ p₂ o ys n := by
  obtain ⟨mid,base,part⟩ := input.cells.partition
  let st : ArchivePath.State := ⟨a₁,g⟩
  have path : Candidate.Segment mid (st.reg 34) (st.reg 33) vs₀.reverse := by
    rw [show st.reg 34 = _ from ok.stop,show st.reg 33 = _ from ok.first]
    exact input.segment part.intact
  obtain ⟨u,phi,gs,m,built,split,tree,guard,bill⟩ :=
    input.recipe.stitch (st:=st) pre.real part.sp part.apart ok.left ok.right path
  have size := partition_size part
  have peak : mergePeak st x w vs₀ mid + 1 ≤ limit := by
    change mergePeak st x w vs₀ g + 1 ≤ limit at room
    unfold mergePeak at room ⊢
    omega

  let v := RegisterMap.gather Border.pins (transfer a₂ u)
  have one : v.size+1 ≤ limit := (Nat.succ_le_succ built.output_size).trans peak
  have two : demand base job.data b (edited job τ) ≤ limit := by
    dsimp only [demand,Refine.peak] at cap ⊢
    omega
  obtain ⟨pay,left,right⟩ := part.payload (v:=v) split input.west input.east
  obtain ⟨A,B,z,r,e⟩ := decode (transfer a₂ u)
  obtain ⟨o,n,j,ys,send,solved,lo,hi,names,eq⟩ :=
    pre.dispatch.serves input.guards part.inside input.recipe.interval input.recipe.lo
      input.recipe.hi (ok.ports u) pay left right tree guard one two search A B z r
  have run : (Border.execute b).Runs (transfer a₂ u) o n limit := by
    rw [e]
    exact send
  have fly := Banks.feed_runs 0 (Forward.pin (port 0)) (b:=a₂) built run
  refine ⟨u.reg,o,ys,_,fly.mono le_rfl (max_le (by omega) (max_le
      (built.output_size.trans (by omega)) le_rfl)),⟨names,mid,base,part,j,m,n,solved,lo,hi,?_,rfl⟩⟩
  rw [eq]
  exact bill

end MachineArc
end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
