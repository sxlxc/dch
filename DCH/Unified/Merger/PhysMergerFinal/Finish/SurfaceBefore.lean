module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceClosed
import Mathlib.Tactic

/-! The two projected lane sequences determine the outside rows before the merged spine order is known. -/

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

set_option maxRecDepth 16384
namespace Block
open DisjointCoreCreate Relabel
open ArchiveNames
open Assemble
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {c : Records q} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open Border.Sequence
variable {us vs : List SiteData} {a' : Body q c} {name : Name}

open SpineCore.Init
variable {sites : Slice SiteData}

open Traversal



theorem Surface.on_spine (s : Surface D k q c)
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (model : Cross.Model τ (painted τ J G) J (a'.currentData us vs rim)
      (Axis.columns τ (painted τ J G) (a'.currentData us vs rim))) :
    (slice q us vs).full ⊆ spine (a'.currentData us vs rim) := by
  intro z mz
  have serial : History.plain (a'.currentData us vs rim) z.polarity =
      lane z.polarity (slice q us vs).full := s.serial cut _
  have hit : z ∈ (spine (a'.currentData us vs rim)).filter (fun y => y.polarity == z.polarity) := by
    rw [model.shape.streams,serial]
    exact List.mem_filter.mpr ⟨mz,by simp⟩
  exact (List.mem_filter.mp hit).1

theorem Snapshot.saved_before (sn : Snapshot a' D (a'.currentData us vs rim) name)
    (s : Surface D k q c) (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (closed : ClosedFaces job) :
    SavedColumns q (a'.currentData us vs rim) us vs := by
  obtain ⟨_,logic⟩ := sn.graph s cut
  obtain ⟨_,model⟩ := (models_before logic).exists
  apply save_columns job s.edit cut logic (relabel q) _ closed
  intro z mz
  apply s.on_spine cut model
  rcases List.mem_append.mp mz with l|r
  · exact List.mem_append_left _ (List.mem_map_of_mem l)
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem r))


open PhysMergerStep

def SlabTiling (q : Routed r y events div initial final s a elapsed work)
    (x : Data) (us vs : List SiteData) : Prop :=
  ∀ᶠ t in levels, ∀ e : Slab t (frontSource job.post), e.rows = job.rows →
    SpineCore.Interval (Axis.columns t (painted t J G) x)
      e.w.faces.p.point.1 e.w.faces.q.point.1 (slice q us vs).mid

theorem Snapshot.retiled (sn : Snapshot a' D (a'.currentData us vs rim) name)
    (s : Surface D k q c) (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (closed : ClosedFaces job)
    (bands : SlabTiling q (a'.currentData us vs rim) us vs)
    (head : ∀ z ∈ (slice q us vs).mid.head?, z.polarity = !b) :
    let x := a'.currentData us vs rim
    spine x = (slice q us vs).full ∧ SavedColumns q x us vs ∧ StartColumn job x (slice q us vs) := by
  intro x
  obtain ⟨_,logic⟩ := sn.graph s cut
  obtain ⟨_,_,old⟩ := job.post.slab
  have saved := sn.saved_before s cut closed
  refine ⟨?_,saved,?_⟩
  · obtain ⟨t,ordered,prev,now,fixed,stable,inserted⟩ :=
      (job.ordered.and ((models old.logical).and ((models_before logic).and
        ((CutList.edit_stationary_iff s.edit).and (saved.and bands))))).exists
    obtain ⟨ctx,_,same,_⟩ := ordered
    have fw := prev.shape.bounds b
    have bw := prev.shape.bounds (!b)
    have eq := (fixed (!b)).mpr rfl
    rw [eq] at fw
    rw [Bool.not_not,eq] at bw
    have sub (d) : stream d ctx.rows ⊆ History.plain job.x (if d then b else !b) := by
      obtain ⟨pre,post,eq⟩ := ctx.source d
      change History.plain job.x _ = _ at eq
      rw [eq]
      exact fun _ m => List.mem_append_right _ (List.mem_append_left _ m)
    have tiles := aligned_interval ctx.w.faces.part.live fw bw (sub false) (sub true) ctx.aligned
    rw [same] at tiles
    have ne : job.rows.map Prod.snd ≠ [] := by
      rw [←same]
      simp [List.ne_nil_of_length_pos ctx.nonempty]
    exact order_of_replacement prev now cut ne tiles (inserted ctx.toSlab same) stable
      (fun d => List.Perm.of_eq (s.serial cut d))
  filter_upwards [job.ordered,closed,bands] with t ordered limits inserted
  obtain ⟨ctx,_,same,_⟩ := ordered
  refine ⟨ctx.toSlab,fun z mem => ⟨head _ mem,?_⟩⟩
  have first {c : Columns} {a b : ℝ} {zs : List SiteData} (it : SpineCore.Interval c a b zs)
      (hit : z ∈ zs.head?) : c.lo z = a := by
    cases it with
    | done => cases hit
    | step eq =>
      cases Option.some.inj hit
      exact eq
  have eq := first (inserted ctx.toSlab same) mem
  exact ⟨eq.ge,eq.le.trans (limits ctx.toSlab same).1⟩

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
