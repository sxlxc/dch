module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenFloor
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OrdinaryOrigins
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchivePrevious
import Mathlib.Tactic

/-! The inherited selected ray remains readable on the reduced heap. -/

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

variable {sd : Bool} {v₁ v₂ : Loc} {a' : Option Loc} {rt : Option ℕ}
  {u₀ : Data} {g₀ : Heap} {bound : BoundRec} {east : Bool}
  {z : SiteData} {c : PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b))}

theorem floor_pinned (job : Work root I J K G u b flip p xs h f src out) (sd : Bool) :
    PinnedLane job.data (floorHeap job) sd :=
  (floor_support job).pin (front_pinned job.post (base:=job.ext) (fun _ _ lk => lk) sd)

theorem floor_cache (mv : v₁ ∈ job.data.lane sd) : Access.Cache (floorHeap job) v₁ := by
  obtain ⟨r,lk,a,b,c⟩ := (floor_pinned job sd).caches _ mv
  obtain ⟨q,rd,addr⟩ := (job.post.live sd v₁ mv).1
  have same := (floor_support job).cache sd v₁ mv
  cases Option.some.inj (rd.symm.trans (same.symm.trans lk))
  exact ⟨_,lk,a,b,c,addr⟩

theorem ray_live (pin : PinnedLane u₀ g₀ sd)
    (hit : Wing.RayHit u₀ sd v₁ a' rt) :
    Access.Known g₀ v₁ ∧ ∀ y ∈ a', Access.Known g₀ y ∧ Oriented u₀ sd v₁ y := by
  cases hit with
  | wall top =>
    refine ⟨pin.caches _ ?_,by simp⟩
    rcases top with h|h
    · exact List.mem_of_mem_head? h
    exact List.mem_of_mem_getLast? h
  | @edge _ t adj =>
    have ok : Oriented u₀ sd v₁ t := .inl ⟨rfl,adj⟩
    have both := Refine.known_pair pin ok
    exact ⟨both.1,fun _ m => Option.mem_some_iff.mp m ▸ ⟨both.2,ok⟩⟩
  | @cut k m =>
    have ok : Oriented u₀ sd k.left k.right := .inr ⟨k,m,rfl,rfl⟩
    have both := Refine.known_pair pin ok
    exact ⟨both.1,fun _ m => Option.mem_some_iff.mp m ▸ ⟨both.2,ok⟩⟩

theorem no_pivot (edit : PerturbedEdit I K b p xs J G flip) (job : Work root I J K G u b flip p xs h f src out) :
    ∀ᶠ τ in levels, job.a.pivot.eval τ ∉ edited job τ := by
  filter_upwards [job.ordered,job.pivot_key edit] with τ ctx key
  obtain ⟨ctx,_⟩ := ctx
  obtain ⟨_,_,span,_⟩ := job.post.model.span
  have same := (key job.a.pivot (by simp [span])).mp rfl
  rw [same,←ctx.old]
  exact CutList.removed_absent ctx.fr.edit

theorem origin (clean : Boundaries job.x) (mz : z ∈ History.plain job.x b) :
    Refine.Referenced job.x b z := by
  obtain ⟨_,_,slab⟩ := job.post.slab
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  obtain ⟨mem,plain⟩ := List.mem_filter.mp mz
  exact ArchiveNames.old live.graph slab.logical clean (Data.mem_serial.mp mem)
    (Option.isNone_iff_eq_none.mp plain)

theorem read_selected (away : job.a.pivot.eval τ ∉ edited job τ)
    (ref : Refine.EndAt job.x b bound) (appear : bound.matches τ east (.selected c))
    (rows : ∀ l ∈ bound.line, g.lookup l.addr = some (lineRow l)) :
    Refine.ReadBound job.data b (floorHeap job) g bound := by
  obtain ⟨kind,_,l,ml,adj,_⟩ := appear
  obtain ⟨_,⟨_,both⟩,ray⟩ := ref.resolve_left
    (fun bad => Kind.noConfusion (kind.symm.trans bad.2.1))
  have ends : Refine.Ends (floorHeap job) l :=
    ⟨floor_cache (ArchiveNames.retained_origin away (both l ml).1 adj.1),
      floor_cache (ArchiveNames.retained_origin away (both l ml).2 adj.2.1)⟩
  obtain ⟨u,mu,exit⟩ := ray l ml
  obtain ⟨first,next⟩ := ray_live (floor_pinned job _) (ArchiveNames.other_ray exit)
  refine ⟨rows,?_,?_,?_⟩
  · intro _ line m
    cases Option.some.inj (ml.symm.trans m)
    refine ⟨Refine.cache_tag ends.1,Refine.cache_tag ends.2,?_,fun v mv => (next v mv).1⟩
    intro w mw
    cases Option.some.inj (mu.symm.trans mw)
    exact first
  · intro v mv
    simp only [facingLine,kind,ite_true] at mv
    cases Option.some.inj (ml.symm.trans mv)
    exact ends
  intro _ line m a ma b mb
  cases Option.some.inj (ml.symm.trans m)
  cases Option.some.inj (mu.symm.trans ma)
  exact (next _ mb).2

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
