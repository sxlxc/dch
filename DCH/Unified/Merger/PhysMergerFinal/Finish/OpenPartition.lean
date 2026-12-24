module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenOrigin
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenDivision
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenArcs
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRedirect
import Mathlib.Tactic

/-! Carving the splitter and its endpoint rows out of the heap preserves the lane and cut records. -/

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


theorem isolate (nd : is₀.Nodup) (live : ∀ i ∈ is₀, i ∈ g) :
    ∃ f, Region g f is₀ := by
  have sub : Contains (restrictRows g is₀) g := by
    intro i row lk
    rw [restrictRows_lookup] at lk
    split at lk
    · exact lk
    contradiction
  obtain ⟨f,sp,_⟩ := DisjointCoreFront.separate sub
  exact ⟨_,Region.of_split sp (CrossingWire.restrictRows_keys _ _ live) nd⟩

def allocation (x w : SiteData) :=
  x.storage.keys.toList ++ (w.storage.keys.toList ++ Border.heads x.lo w.hi)

structure Reserved (job : Work root I J K G u b flip p xs h f src out)
    (g : Heap) (x w : SiteData) : Prop where
  free : (floorKeys job ++ allocation x w).Nodup
  allocated : ∀ i ∈ allocation x w, i ∈ g
  access : Contains (floorHeap job) g
  left : Contains x.storage g
  right : Contains w.storage g

structure Partition (job : Work root I J K G u b flip p xs h f src out)
    (g : Heap) (x w : SiteData) (middle base : Heap) : Prop where
  sp : Split g x.storage (w.storage ∪ middle)
  apart : w.storage.Disjoint middle
  rows : Region middle base (Border.heads x.lo w.hi)
  inside : Contains (floorHeap job) base
  saved : ∀ i ∈ Border.heads x.lo w.hi, middle.lookup i = g.lookup i

variable {middle : Heap}

theorem Reserved.partition (ok : Reserved job g x w) :
    ∃ middle base, Partition job g x w middle base := by
  obtain ⟨_,nd,sep⟩ := List.nodup_append.mp ok.free
  obtain ⟨base,rg⟩ := isolate nd ok.allocated
  obtain ⟨a,sp,h₁⟩ := DisjointCoreFront.separate ok.left
  have first := rg.pop sp
  obtain ⟨_,tail,left⟩ := List.nodup_append.mp nd
  obtain ⟨_,_,right⟩ := List.nodup_append.mp tail
  have acc : Contains w.storage a := by
    intro i r lk
    refine (h₁ i ?_).trans (ok.right _ _ lk)
    intro m
    exact left i (Finset.mem_toList.mpr m) i (List.mem_append_left _ (Finset.mem_toList.mpr
      (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)))) rfl
  obtain ⟨middle,eq,h₂⟩ := DisjointCoreFront.separate acc
  refine ⟨_,_,by rw [←eq.eq];exact sp,eq.sep,first.pop eq,?_,?_⟩
  · intro i r lk
    have key : i ∈ floorKeys job := by
      rw [floorHeap,restrictRows_lookup] at lk
      split at lk
      · assumption
      contradiction
    have no : i ∉ allocation x w := fun m => sep _ key _ m rfl
    have m := Finmap.mem_of_lookup_eq_some (ok.access _ _ lk)
    obtain ⟨r',rd⟩ := Finmap.mem_iff.mp (((rg.domain i).mp m).resolve_left no)
    exact rd.trans ((rg.keep _ _ rd).symm.trans (ok.access _ _ lk))
  intro i mi
  rw [h₂ i (fun m => right i (Finset.mem_toList.mpr m) i mi rfl),
    h₁ i (fun m => left i (Finset.mem_toList.mpr m) i (List.mem_append_right _ mi) rfl)]

theorem Partition.intact (part : Partition job g x w middle base) :
    Intact job middle := by
  have has : Contains (floorHeap job) middle :=
    fun i r lk => part.rows.keep _ _ (part.inside i r lk)
  intro d v mv
  obtain ⟨_,rd,_⟩ := (job.post.live d v mv).2.choose_spec.1
  obtain ⟨_,lk,_⟩ := (job.post.live d v mv).1
  exact ⟨(has _ _ (((floor_support job).loc _ _ mv).trans rd)).trans rd.symm,
    (has _ _ (((floor_support job).cache _ _ mv).trans lk)).trans lk.symm⟩

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
