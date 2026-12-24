module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenInvoice
import Mathlib.Tactic

/-! A single sweep rebuilding both exposed wings may use their outer descriptors and both splitter stores. -/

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

theorem separate_pair (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mx : x ∈ job.data.both) (mw : w ∈ job.data.both) (diff : x ≠ w) :
    List.Disjoint x.ids w.ids := by
  have distinct := (List.nodup_append.mp (retained_keys actual edit)).2.1
  have pw : job.data.both.Pairwise (fun a b : SiteData => a ≠ b → List.Disjoint a.ids b.ids) :=
    (List.nodup_flatMap.mp distinct).2.imp (fun {a b} sep (_ : a ≠ b) => sep)
  let sym : Std.Symm (fun a b : SiteData => a ≠ b → List.Disjoint a.ids b.ids) :=
    ⟨fun _ _ sep ne => (sep ne.symm).symm⟩
  exact pw.forall_of_forall (fun _ _ bad => (bad rfl).elim) mx mw diff

def part (east : Bool) (x : SiteData) :=
  x.storage.keys.toList ++ desc (boundary x east)

theorem partial_sub (east : Bool) (x : SiteData) :
    (part east x).Subperm (pairIds x) := by
  have sub : (desc (boundary x east)).Sublist (desc x.lo ++ desc x.hi) := by
    cases east
    · exact List.sublist_append_left _ _
    exact List.sublist_append_right _ _
  exact List.perm_append_comm.subperm.trans
    ((sub.append (List.Sublist.refl _)).subperm.trans (ids_perm x).symm.subperm)

theorem allocation_perm (x w : SiteData) :
    (allocation x w).Perm (part false x ++ part true w) := by
  have mid {u v xs : List ℕ} : (u ++ (v ++ xs)).Perm (v ++ (u ++ xs)) := by
    rw [←List.append_assoc,←List.append_assoc]
    exact List.perm_append_comm.append_right _
  unfold allocation part
  rw [List.append_assoc]
  apply List.Perm.append_left
  exact ((heads_perm _ _).append_left _).trans mid

theorem reserve_join (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mx : x ∈ job.data.both) (mw : w ∈ job.data.both) (diff : x ≠ w)
    (cx : CutList.ClosedSite job.x q.output.heap x)
    (cw : CutList.ClosedSite job.x q.output.heap w) :
    Reserved job q.output.heap x w := by
  have apart := List.disjoint_left.mp (separate_pair actual edit mx mw diff)
  obtain ⟨_,left,ex⟩ := List.nodup_append.mp (simple_ids actual edit mx)
  obtain ⟨floor,right,ew⟩ := List.nodup_append.mp (simple_ids actual edit mw)
  have nd : (floorKeys job ++ (pairIds x ++ pairIds w)).Nodup := by
    refine List.nodup_append.mpr ⟨floor,List.nodup_append.mpr ⟨left,right,?_⟩,?_⟩
    · rintro i m j n rfl
      exact apart ((ids_sub x).subset m) ((ids_sub w).subset n)
    intro i m j n
    exact (List.mem_append.mp n).elim (ex _ m _) (ew _ m _)
  have sub := (allocation_perm x w).subperm.trans
    ((partial_sub false x).append (partial_sub true w))
  obtain ⟨g,pe,sl⟩ := List.subperm_iff.mp
    ((List.Subperm.refl (floorKeys job)).append sub)
  refine ⟨List.Nodup.sublist sl (pe.nodup_iff.mpr nd),?_,
    fun i r lk => output_ext q _ _ (floor_inc _ _ _ lk),cx.stored,cw.stored⟩
  intro i mi
  exact (List.mem_append.mp (sub.subset mi)).elim
    (ids_live q actual edit mx i) (ids_live q actual edit mw i)

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
