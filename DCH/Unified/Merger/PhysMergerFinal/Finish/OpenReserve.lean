module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenInvoice
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.AnyHit
import Mathlib.Tactic

/-! The redirected contact and the shield still share exactly one live splitter. -/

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


variable {z : SiteData} {fresh : Exact.Query} {east : Bool} {ln : Line} {bound : BoundRec}

def westSite (east : Bool) (z : SiteData) (l : Line) (x : Exact.Query) :=
  if east then dummy (edge east z l x) else z

def eastSite (east : Bool) (z : SiteData) (l : Line) (x : Exact.Query) :=
  if east then z else dummy (edge east z l x)

theorem allocation_eq (row : Refresh.Rows g z (!east) ln) :
    (allocation (westSite east z ln fresh) (eastSite east z ln fresh)).Perm (pairIds z) := by
  have edgeMap (back) (eq : (!east) = back) :
      (edge east z ln fresh).addr = (boundary z back).addr ∧
      ((edge east z ln fresh).line.map Line.addr).toList =
        ((boundary z back).line.map Line.addr).toList := by
    rw [←eq,row.link]
    exact ⟨rfl,rfl⟩
  have bits := edgeMap _ rfl
  have low : Border.heads (westSite east z ln fresh).lo (eastSite east z ln fresh).hi =
      Border.heads z.lo z.hi := by
    cases east <;> simp only [Border.heads,westSite,eastSite,Bool.false_eq_true,ite_false,
      ite_true,Arc.dummy,Candidate.header,bits.1,bits.2] <;> rfl
  have left : (dummy (edge east z ln fresh)).storage.keys.toList = [] := by
    simp [dummy,Candidate.header]
  rw [allocation,low,pairIds]
  cases east <;> simp only [westSite,eastSite,Bool.false_eq_true,ite_false,ite_true] at *
  · rw [left,List.nil_append];exact List.perm_append_comm
  rw [left,List.nil_append];exact List.perm_append_comm

theorem single (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mem : z ∈ job.data.both) (closed : CutList.ClosedSite job.x q.output.heap z)
    (row : Refresh.Rows q.output.heap z (!east) ln) :
    Reserved job (revise q.output.heap east z ln fresh)
      (westSite east z ln fresh) (eastSite east z ln fresh) := by
  have nd := simple_ids actual edit mem
  have perm := allocation_eq (fresh:=fresh) row
  obtain ⟨_,parts,off⟩ := List.nodup_append.mp nd
  have keep : Contains z.storage (revise q.output.heap east z ln fresh) := by
    intro i r rd
    have no : i ∉ desc (boundary z (!east)) := by
      intro m
      have key := Finset.mem_toList.mpr (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
      have n : i ∈ desc z.lo ++ desc z.hi := by
        cases east
        · exact List.mem_append_right _ m
        exact List.mem_append_left _ m
      exact (List.nodup_append.mp ((ids_perm z).nodup_iff.mp parts)).2.2 _ n _ key rfl
    exact (desc_lookup row no).trans (closed.stored _ _ rd)
  have nil : Contains (dummy (edge east z ln fresh)).storage (revise q.output.heap east z ln fresh) := by
    intro i r lk
    simp [dummy,Candidate.header] at lk
  refine ⟨(perm.append_left _).nodup_iff.mpr nd,?_,?_,by cases east;exact keep;exact nil,
    by cases east;exact nil;exact keep⟩
  · intro i mi
    have m := ids_live q actual edit mem i (perm.mem_iff.mp mi)
    rw [←Finmap.mem_keys,revise,row.domain,Finmap.mem_keys]
    exact m
  intro i r lk
  have key : i ∈ floorKeys job := by
    rw [floorHeap,restrictRows_lookup] at lk
    split at lk
    · assumption
    contradiction
  have no : i ∉ desc (boundary z (!east)) :=
    fun m => off _ key _ (desc_mem _ m) rfl
  exact (desc_lookup row no).trans (output_ext q _ _ (floor_inc _ _ _ lk))

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
