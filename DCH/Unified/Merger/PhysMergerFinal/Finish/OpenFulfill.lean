module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenDispatch
import Mathlib.Tactic

/-! The inclusive packet interval supplies a sweep with exactly the prepaid splitter reserve. -/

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

structure GuardsAt (job : Work root I J K G u b flip p xs h f src out)
    (τ : Params) (u w : Loc) (j l : ℝ) : Prop where
  west : u ∈ job.data.lane (!b)
  east : w ∈ job.data.lane (!b)
  readable : ¬scalarTag (floorHeap job) u.addr
  reverse : ¬scalarTag (floorHeap job) w.addr
  range : ∃ u' w' c e, Bracket τ (oldInner job τ) u u' c ∧ Bracket τ (oldInner job τ) w' w e ∧
    OpenRange job τ j l c e

theorem Dispatch.serves (drv : Dispatch job τ) (span : GuardsAt job τ u₁ u₂ p₁.point.1 p₂.point.1)
    (inc : Contains (floorHeap job) base)
    (seg : Border.Interval job.data b τ vs₀ p₁ p₂)
    (lo : l₀'.matches τ false p₁) (hi : r₀'.matches τ true p₂)
    (ports : Ports v₀ l₀' r₀' u₁ u₂ handle) (payload : Border.Payload v₀ base l₀' r₀' gs)
    (low : Legible job v₀.heap l₀') (high : Legible job v₀.heap r₀')
    (tree : ∃ c, fastSplitter.closed handle (Candidate.header b 0 l₀' r₀' vs₀ handle phi gs).entries c phi gs)
    (guards : Stamp.Guards τ (edited job τ) (oldInner job τ) (job.x.family τ (!b))
      (Candidate.header b 0 l₀' r₀' vs₀ handle phi gs))
    (room : v₀.size+1 ≤ limit) (cap : demand base job.data b (edited job τ) ≤ limit)
    (search : Bool → Update.Query)
    (a₁ a₂ : Contact.Bank) (z : Forward.Aux) (r : Forward.Scratch) :
    ∃ o n, ∃ j : Refine.Job (edited job τ) (oldInner job τ) (job.x.family τ (!b)), ∃ ys, (Border.execute b).Runs (Forward.load v₀ a₁ a₂ z r) o n limit ∧
      Solved job.data b τ j (182+damage job τ) o ys n newTable base ∧
      j.a = p₁ ∧ j.d = p₂ ∧ References job.data b ys ∧
      siteReserve j.z = siteReserve (Candidate.header b 0 l₀' r₀' vs₀ handle phi gs) := by
  obtain ⟨loc,data⟩ := drv.scan
  let arr := ColumnArray.build (UpperChain (edited job τ)) (upperChain_increasing _)
  have ok (x : ℝ) : arr.Valid x := ColumnArray.valid_build (upperChain_increasing _) _
  have lt : p₁.point.1 < p₂.point.1 := seg.sorted.1
  have found := (Reverse.table job τ).interval_correct arr p₁.point p₂.point lt.le (ok _) (ok _)
  have frame := CandidateFrame.start (Reverse.table job τ) arr p₁.point p₂.point lt.le (ok _) (ok _)
  let cells := fun i => Border.target b i l₀' r₀' vs₀ handle phi gs p₁ p₂
    (.fresh ((Reverse.table job τ).interval arr p₁.point p₂.point).handle)
  have opp : Contact.Opposite (edited job τ) (oldInner job τ) (oldInner job τ) :=
    ⟨data.contact.gp,data.contact.dis,upperVertices_subset _⟩
  have task : Request job.data b (floorHeap job) base τ v₀ u₁ u₂ newTable (182+damage job τ) cells := by
    obtain ⟨⟨a,ma,la⟩,_⟩ := (discretize_innerSpan _).mp (seg.model.outerSpan _ ⟨le_rfl,lt.le⟩)
    obtain ⟨_,w,mw,lw⟩ := (discretize_innerSpan _).mp (seg.model.outerSpan _ ⟨lt.le,le_rfl⟩)
    obtain ⟨u',w',c,e,l,r,cover⟩ := span.range
    refine ⟨⟨l₀',r₀',vs₀,handle,phi,gs,p₁,p₂,_,rfl⟩,?_,⟨u',w',c,e,l,r,cover.zone⟩,
      ⟨a,ma,la.le⟩,⟨w,mw,lw.le⟩,frame⟩
    intro i
    exact ⟨ports,payload,low.read,high.read,tree,guards,
      seg.pending data.contact.lane.chain lo hi found rfl i,
      Border.flanks opp data.cuts seg.model seg.above lt,seg.model,seg.above⟩
  obtain ⟨o,n,i,ys,run,out⟩ := drv.send _ span.west _ span.east span.readable
    span.reverse inc room cap task search a₁ a₂ z r
  refine ⟨o,n,cells i,ys,run,out,rfl,rfl,out.2.2.1.1 ?_,rfl⟩
  intro j m
  rw [List.mem_singleton.mp m]
  exact ⟨rfl,out.2.1.1.lane,low.named,high.named,keys_of_candidate out.2.1.1.keys⟩

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
