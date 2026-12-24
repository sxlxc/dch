module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FencePorts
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
open Extract

theorem unique_split {zs seg a a' r r' : List ℕ} (nd : zs.Nodup) (ne : seg ≠ [])
    (one : zs = a ++ (seg ++ r)) (two : zs = a' ++ (seg ++ r')) : a = a' ∧ r = r' := by
  cases seg with
  | nil => contradiction
  | cons v vs =>
    have measure {p q : List ℕ} (e : zs = p ++ v :: q) : zs.idxOf v = p.length := by
      rw [e] at nd ⊢
      have off : v ∉ p := fun h => (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
      rw [List.idxOf_append_of_notMem off,List.idxOf_cons_self,Nat.add_zero]
    obtain ⟨eq,tail⟩ := List.append_inj (one.symm.trans two)
      ((measure one).symm.trans (measure two))
    exact ⟨eq,List.append_cancel_left tail⟩

theorem names {pre post : List SiteData} (job : Work root I J K G u b flip p xs h f src out)
    (cut : spine job.x = pre ++ (job.rows.map Prod.snd ++ post)) :
    job.l = pre.map SiteData.addr ∧ job.right = post.map SiteData.addr := by
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  have ne : ids job.rows ≠ [] := by
    have := job.post.small.1
    simpa [ids] using (List.ne_nil_of_length_pos this)
  exact unique_split (SpineBack.unique live.origin.choose_spec.1) ne job.post.interval
    (by simp only [addresses,cut,List.map_append,ids])

theorem recovery (d : Passage first s y events div initial final work)
    (rows : first.pass.ctx.rows = job.rows)
    {c : Columns} (geo : SpineCore.Geometry τ (painted τ I K) job.x h c)
    (same : (painted τ I K).side (!b) = (painted τ J G).side (!b)) :
    ∃ pre post, job.l = pre.map SiteData.addr ∧ job.right = post.map SiteData.addr ∧
      Fence first.pass.ctx.w job.x c pre post := by
  obtain ⟨pre,post,cut⟩ := job.post.contiguous
  obtain ⟨l,r⟩ := names job cut
  obtain ⟨_,_,_,_,_,ov,_⟩ := job.post.indices
  obtain ⟨_,⟨trace⟩⟩ := traced d
  have rev := geo.bounds (!b)
  rw [Bool.not_not,same] at rev
  obtain ⟨left,right⟩ := action (w:=first.pass.ctx.w) rev trace.action
  refine ⟨pre,post,l,r,left,right,rev,?_,?_,⟨_,?_,slab_tiles first geo same⟩,geo.order⟩
  · change History.plain job.x b ⊆ _
    rw [←ov.streams]
    exact fun _ m => (List.mem_filter.mp m).1
  · intro z m
    change z ∈ History.plain job.x (!b) ∨ z ∈ History.plain job.x b
    simp [←ov.streams,m]
    cases b <;> cases z.polarity <;> simp
  · change spine job.x = pre ++ (first.pass.ctx.rows.map Prod.snd ++ post)
    rw [rows,cut]

end Boundary

end DCH.Unified.Merger.PhysMergerFinal.Finish
