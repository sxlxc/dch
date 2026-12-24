module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenArchive
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSource
import Mathlib.Tactic

/-! Each renewed anchor records both of the old selected endpoints of its exterior wing. -/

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


theorem active_slots
    {ll rr : Bool} {lx rx : Option Point} {ys zs : List SiteData}
    {core whole : List (HeldSegment (oldInner job τ) (job.x.family τ (!b)) (Reverse.table job τ))}
    (piece : Choices τ (oldInner job τ) (job.x.family τ (!b))
      (storedRows (UpperChain ((painted τ I K).side b).toFinset) rfl)
      (Reverse.table job τ) slabLeft slabRight ll rr lx rx ys zs core whole)
    (w : plan.wing.pre = ys) (v : plan.wing.post = zs) :
    (ll → Nonempty lowCell) ∧ (rr → Nonempty highCell) := by
  cases piece with
  | closed => exact ⟨nofun,nofun⟩
  | left low => subst_vars;exact ⟨fun _ => ⟨low⟩,nofun⟩
  | right high => subst_vars;exact ⟨nofun,fun _ => ⟨high⟩⟩
  | both low high => subst_vars;exact ⟨fun _ => ⟨low⟩,fun _ => ⟨high⟩⟩
  | joined low high => subst_vars;exact ⟨fun _ => ⟨low⟩,fun _ => ⟨high⟩⟩

end EnclosedSpan

namespace Block
variable {r₀ : Frame (3+N)} {q : Routed r₀ y events div initial final s a elapsed work}
  {ctx : Context q} {us vs left right : List SiteData} {ll rr : Bool}

theorem Expanded.bounds (exp : Expanded q ctx us left right vs ll rr)
    (edit : PerturbedEdit I K b p xs J G flip) :
    (∀ a b, left = [a,b] → b.hi.kind = .equality) ∧
    (∀ a b, right = [a,b] → a.lo.kind = .equality) := by
  obtain ⟨_,_,past⟩ := job.post.slab
  obtain ⟨_,_,_,_,live,_,_⟩ := job.post.indices
  have unique := SpineBack.unique live.origin.choose_spec.1
  obtain ⟨t,⟨first,d,_,m,plan,piece,_,_,fw,fe,_⟩,model,fixed⟩ :=
    (exp.built.and ((models past.logical).and (CutList.edit_stationary_iff edit))).exists
  have fixed' := (fixed (!b)).mpr rfl
  obtain ⟨low,high⟩ := EnclosedSpan.active_slots plan piece rfl rfl
  have cut := exp.outside.cut
  obtain ⟨l,r⟩ := Boundary.names job cut
  constructor
  · intro u v eq
    have act := exp.outside.low
    rw [eq,fw] at act
    have val : Boundary.west first.pass.ctx.w := by
      cases e : Boundary.west first.pass.ctx.w <;> simp [e] at act ⊢
    obtain ⟨s⟩ := low val
    obtain ⟨⟨before,h⟩,_,mem⟩ := plan.left_source model fixed' s
    have name := congrArg List.getLast? (l.symm.trans h)
    simp [eq] at name
    have same : v = s.data.second := List.inj_on_of_nodup_map unique
      (by simp [cut,eq]) mem name
    rw [same]
    exact s.data.two.high.1
  intro u v eq
  have act := exp.outside.high
  rw [eq,fe] at act
  have val : Boundary.east first.pass.ctx.w := by
    cases e : Boundary.east first.pass.ctx.w <;> simp [e] at act ⊢
  obtain ⟨s⟩ := high val
  obtain ⟨⟨after,h⟩,mem,_⟩ := plan.right_source model fixed' s
  have name := congrArg List.head? (r.symm.trans h)
  simp [eq] at name
  have same : u = s.data.first := List.inj_on_of_nodup_map unique
    (by simp [cut,eq]) mem name
  rw [same]
  exact s.data.one.low.1

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
