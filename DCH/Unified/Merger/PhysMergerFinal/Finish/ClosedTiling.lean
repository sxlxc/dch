module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClosedInterval
import Mathlib.Tactic

/-! Closed slab endpoints can be read from any old presentation of its nonempty sequence of rows. -/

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

namespace Block
open ArchiveNames Assemble Traversal
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {c : Records q} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}
  {us vs : List SiteData} {a' : Body q c} {name : Name}

theorem old_interval (e : TwoPhaseEngine.Slab τ (frontSource job.post))
    (same : e.rows = job.rows)
    (model : Cross.Model τ (painted τ I K) I job.x (Axis.columns τ (painted τ I K) job.x))
    (fixed : (painted τ I K).side (!b) = (painted τ J G).side (!b)) :
    SpineCore.Interval (Axis.columns τ (painted τ I K) job.x) e.w.faces.p.point.1
      e.w.faces.q.point.1 (job.rows.map Prod.snd) := by
  have fw := model.shape.bounds b
  have bw := model.shape.bounds (!b)
  rw [fixed] at fw
  rw [Bool.not_not,fixed] at bw
  have sub (d) : PhysMergerStep.stream d e.rows ⊆ History.plain job.x (if d then b else !b) := by
    obtain ⟨pre,post,eq⟩ := e.source d
    change History.plain job.x _ = _ at eq
    rw [eq]
    exact fun _ m => List.mem_append_right _ (List.mem_append_left _ m)
  have result := aligned_interval e.w.faces.part.live fw bw (sub false) (sub true) e.aligned
  rw [same] at result
  exact result

theorem Snapshot.slabTiling (sn : Snapshot a' D (a'.currentData us vs rim) name)
    (s : Surface D k q c) (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (closed : ClosedFaces job) :
    SlabTiling q (a'.currentData us vs rim) us vs := by
  obtain ⟨_,logic⟩ := sn.graph s cut
  obtain ⟨_,_,past⟩ := job.post.slab
  have sub (d) : ∀ z ∈ fresh q d, Incident.site (relabel q) z ∈
      History.plain (a'.currentData us vs rim) d := by
    intro z mz
    rw [Body.currentData,Body.nextData,Assemble.plain q c _ _ _ _ _ a'.alloc d (Outlook.outside cut d)]
    exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_append_left _ mz))
  have west := sub (!b)
  have east := sub b
  simp only [fresh,plainSide,Bool.not_eq_self,ite_false,ite_true] at west east
  filter_upwards [q.selected.passages,closed,models past.logical,models_before logic,
    CutList.edit_stationary_iff s.edit] with t runs bounds prev now fixed e same
  obtain ⟨first,d,_⟩ := runs
  have fixed' := (fixed (!b)).mpr rfl
  have one := old_interval e same prev fixed'
  have two := old_interval first.pass.ctx.toSlab first.pass.frontRows prev fixed'
  have ne : job.rows.map Prod.snd ≠ [] := by
    rw [←same]
    simp [List.ne_nil_of_length_pos e.nonempty]
  obtain ⟨l,h⟩ := same_end one two ne
  rw [l,h]
  exact EnclosedSpan.rethread_inner q d (bounds first.pass.ctx.toSlab first.pass.frontRows)
    s.edit s.search s.clean now west east

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
