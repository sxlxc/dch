module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenReachable
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexBody
public import DCH.Unified.Merger.PhysMergerFinal.Border.Uniform
import Mathlib.Tactic

/-! The fixed lane and cut records are disjoint from the old wing splitters. -/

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

def floorKeys (job : Work root I J K G u b flip p xs h f src out) :=
  laneIds job.data ++ (surviving job false ++ surviving job true).flatMap Cut.ids

def floorHeap (job : Work root I J K G u b flip p xs h f src out) :=
  restrictRows job.ext (floorKeys job)

theorem floor_support (job : Work root I J K G u b flip p xs h f src out) :
    Border.Support job.data job.ext (floorHeap job) := by
  have get {i} (m : i ∈ floorKeys job) :
      (floorHeap job).lookup i = job.ext.lookup i := by
    simp [floorHeap,restrictRows_lookup,m]
  have all {d v} (mv : v ∈ job.data.lane d) : v ∈ job.data.all := by
    cases d
    · exact List.mem_append_left _ mv
    exact List.mem_append_right _ mv
  refine ⟨?_,?_,?_⟩
  · intro d v mv
    exact get (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem (all mv)))))
  · intro d v mv
    exact get (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (all mv)))))
  intro d c mc k mk
  have mem := List.mem_map_of_mem (f:=fun z : Cut => (z.addr,z.left,z.right)) mc
  rw [job.post.model.retained d] at mem
  obtain ⟨z,mz,eq⟩ := List.mem_map.mp mem
  have rows : z.ids = c.ids := by
    obtain ⟨h,h'⟩ := Prod.mk.inj eq
    obtain ⟨l,r⟩ := Prod.mk.inj h'
    rw [Cut.ids,Cut.ids,h,l,r]
  apply get
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨z,?_,rows.symm ▸ mk⟩)
  cases d
  · exact List.mem_append_left _ mz
  exact List.mem_append_right _ mz

theorem floor_inc (job : Work root I J K G u b flip p xs h f src out) :
    Contains (floorHeap job) job.ext := by
  intro i r lk
  rw [floorHeap,restrictRows_lookup] at lk
  split at lk
  · exact lk
  contradiction

theorem retained_keys (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) :
    (floorKeys job ++ job.data.both.flatMap SiteData.ids).Nodup := by
  have read (v) (m : v ∈ job.data.all) :
      ∃ idx, TaggedLane.ViewIndex job.ext v idx (TaggedLane.MaskedAt job.x h v) := by
    obtain ⟨d,md⟩ := Ticket.locate m
    exact (job.post.live d v md).2
  let tab : IncidentTable := fun v => if h : v ∈ job.data.all then
      (read v h).choose else .blank 0
  have loc : Retiring.Located job tab := by
    intro v mv
    exact ⟨_,(read v mv).choose_spec,by simp [tab,mv]⟩
  exact (List.nodup_cons.mp (retained_simple actual edit loc)).2

theorem output_ext : Contains job.ext q.output.heap := by
  have empty (d : Bool) : Retiring.toRetire b d q.selected.ls q.selected.rs = [] := by
    simp [Retiring.toRetire,Tip.picked,q.selected.choice.lo.nil,q.selected.choice.hi.nil]
  have left := q.selected.choice.west_.idle (empty false)
  have right := q.selected.choice.east_.idle (empty true)
  intro i r lk
  exact q.included _ _ ((q.selected.batch.scrub.batch.away
    (by simp [left,Retiring.Choice.idle]) (by simp [right,Retiring.Choice.idle])).trans lk)

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
