module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SweepOrigins
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexRetained
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Producer
import Mathlib.Tactic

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

open Refine Overlay CertRefine PhysMergerStep
open Launch (oldInner oldOuter edited family End)
open CutList
namespace SweepNames

variable {z z' y' : SiteData} {east : Bool} {line : Line} {v w : Loc}

open DisjointCoreCreate
theorem oldEnd (mem : z ∈ stream false job.hist)
    (clean : Boundaries job.x) (east : Bool) :
    (boundary z east).vertex ∈ job.x.lane (!b) ∧
    CleanBound (job.x.lane b) (boundary z east) ∧
    ∀ l ∈ (boundary z east).line, job.x.hitSource l := by
  obtain ⟨_,e,_,_,_,_,_,order,_⟩ := job.ordered.exists
  obtain ⟨_,batch⟩ := order.opened
  obtain ⟨_,old,_,_,_,_,ch,_⟩ := batch.source mem
  obtain ⟨orig,m,rfl⟩ := List.mem_map.mp old
  have source : orig ∈ job.x.archive (!b) := (e.toSlab.archive m).1
  have key : boundary z east ∈ [orig.lo,orig.hi] := by
    cases east
    · exact List.mem_cons.mpr (.inl ch.bounds.1)
    exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr ch.bounds.2))
  have bare := clean _ _ source _ key
  rw [Bool.not_not] at bare
  have data := (e.live orig ((collect e.rows).symm.subset (List.mem_append_left _ m))).2
  refine ⟨?_,bare,?_⟩
  · obtain ⟨_,_,post⟩ := job.post.slab
    obtain ⟨pre,tail,seq,left,right⟩ := post.logical.index.span _ _ source (e.toSlab.archive m).2.1
    rw [seq]
    rcases List.mem_cons.mp key with h|h
    · rw [h,List.append_assoc]
      exact List.mem_append_right _ (List.mem_of_mem_head? left)
    rw [List.mem_singleton.mp h]
    exact List.mem_append_left _ (List.mem_of_mem_getLast? right)
  intro l ml
  rcases List.mem_cons.mp key with h|h
  · rw [h] at ml
    exact (data.lo.2.2 _ ml).2.2.2.1
  rw [List.mem_singleton.mp h] at ml
  exact (data.hi.2.2 _ ml).2.2.2.1

theorem oldRoute {x : Data} {d : Bool} {e : BoundRec}
    (ok : x.bodyIds.Nodup) (bare : CleanBound (x.lane d) e)
    (kind : e.kind = .established) (ml : line ∈ e.line)
    (source : x.hitSource line) (m : v ∈ line.hitA)
    (oriented : ∀ w ∈ line.hitB, ColumnRay.Oriented x d v w) :
    Wing.RayHit x d v line.hitB line.route := by
  have nd := Indexing.unique_names ok
  have direct (here : v ∈ x.lane d) : line.route = none := by
    rcases source with ⟨eq,_⟩|⟨c,mc,_,own⟩
    · exact eq
    have off := nd.copies (Indexing.in_all here) mc
    rcases own _ m with rfl|rfl <;> simp [Cut.ids] at off
  cases eq : line.hitB with
  | none =>
    have wall := bare.terminal kind line ml eq v m
    rw [direct (wall.elim List.mem_of_mem_head? List.mem_of_mem_getLast?)]
    exact .wall wall
  | some w =>
    rcases oriented w eq with ⟨_,step⟩|⟨c,mc,rfl,rfl⟩
    · rw [direct (DisjointCoreCreate.Bridge.Consecutive.mem step).1]
      exact .edge step
    rcases source with ⟨_,all⟩|⟨k,mk,link,own⟩
    · exact (nd.copies (all _ m) (Cut.both mc) (by simp [Cut.ids])).elim
    have shared : c.left.cache ∈ k.ids := by
      rcases own _ m with h|h <;> simp [h,Cut.ids]
    obtain rfl := nd.identify (Cut.both mc) mk (by simp [Cut.ids]) shared
    rw [link]
    exact .cut mc

end SweepNames

end DCH.Unified.Merger.PhysMergerFinal.Finish
