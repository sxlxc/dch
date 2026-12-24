module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.AdjacentPorts
public import DCH.Unified.Merger.TwoPhaseEngine.Contiguous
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


namespace Boundary
open Historical Overlay Reestablish PhysMergerStep
variable (d : Passage first s y events div initial final work)

theorem exists_cursor (x : ℝ) {pts : List Point}
    (ordered : pts.Pairwise (fun p q => p.1 < q.1)) : Nonempty (Cursor pts x) := by
  induction ordered with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | @cons p ps h _ ih =>
    by_cases left : p.1 ≤ x
    · obtain ⟨cur⟩ := ih
      refine ⟨cur.before ++ [p],cur.after,by simpa using congrArg (List.cons p) cur.repr,
        ?_,cur.upper⟩
      intro q m
      rcases List.mem_append.mp m with m|m
      · exact cur.lower q m
      obtain rfl := List.mem_singleton.mp m
      exact left
    refine ⟨[],p::ps,rfl,by simp,?_⟩
    intro q m
    rcases List.mem_cons.mp m with rfl|m
    · exact lt_of_not_ge left
    exact (lt_of_not_ge left).trans (h q m)

theorem access (S V : Finset Point) (H L : Finset Shortcut) :
    ∃ read, GuardAccess.Valid read S V H L := by
  let cur := fun x => (exists_cursor x (upperChain_increasing (discretize S L))).some
  exact ⟨fun p => some ((cur p.1).before,(cur p.1).after),fun g => ⟨cur g.point.1,rfl⟩⟩

theorem traced :
    ∃ read, Nonempty (Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read) := by
  obtain ⟨read,ok⟩ := access ((painted τ J G).side (!b)).toFinset ((painted τ I K).side b).toFinset
    (job.x.family τ b) (job.x.family τ (!b))
  exact ⟨read,(Reverse.history first).margin d.result.op ok⟩

theorem slab_tiles {c : Columns} (first : First a target elapsed τ)
    (geo : Geometry τ (painted τ I K) job.x h c)
    (same : (painted τ I K).side (!b) = (painted τ J G).side (!b)) :
    Interval c first.pass.ctx.w.faces.p.point.1 first.pass.ctx.w.faces.q.point.1
      first.pass.ctx.toSlab.sites := by
  have fw := geo.bounds b
  have bw := geo.bounds (!b)
  rw [same] at fw
  rw [Bool.not_not,same] at bw
  have sub (d) : stream d first.pass.ctx.rows ⊆ History.plain job.x (if d then b else !b) := by
    obtain ⟨pre,post,eq⟩ := first.pass.ctx.source d
    change History.plain job.x _ = _ at eq
    rw [eq]
    exact fun _ m => List.mem_append_right _ (List.mem_append_left _ m)
  exact aligned_interval first.pass.ctx.w.faces.part.live fw bw (sub false) (sub true)
    first.pass.ctx.aligned

end Boundary

end DCH.Unified.Merger.PhysMergerFinal.Finish
