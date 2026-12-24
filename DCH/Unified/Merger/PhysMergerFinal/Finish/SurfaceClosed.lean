module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Border.StrictColumns
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceSettlement
import Mathlib.Tactic

/-! Exterior equality columns are preserved on both sides when the edit interval is enclosed. -/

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


open PhysMergerStep

def ClosedFaces (job : Work root I J K G u b flip p xs h f src out) : Prop :=
  ∀ᶠ t in levels, ∀ e : Slab t (frontSource job.post), e.rows = job.rows →
    e.w.faces.p.point.1 ≤ (job.lo.eval t).1 ∧ (job.hi.eval t).1 ≤ e.w.faces.q.point.1

def BufferedFaces (job : Work root I J K G u b flip p xs h f src out)
    (ps qs : List SiteData) : Prop :=
  ∀ᶠ t in levels, ∀ e : Slab t (frontSource job.post), e.rows = job.rows →
    (ps = [] → e.w.faces.p.point.1 ≤ (job.lo.eval t).1) ∧
    (qs = [] → (job.hi.eval t).1 ≤ e.w.faces.q.point.1)

theorem save_extended {ps qs : List SiteData} (job : Work root I J K G u b flip p xs h f src out)
    (legal : PerturbedEdit I K b p xs J G flip)
    (cut : spine job.x = us ++ (ps ++ (job.rows.map Prod.snd ++ (qs ++ vs))))
    (logic : BareLogical x J G name) (links : Links)
    (after : ∀ z ∈ us ++ vs, Incident.site links z ∈ spine x)
    (closed : BufferedFaces job ps qs) :
    ∀ᶠ t in levels, Preserved (Axis.columns t (painted t I K) job.x)
      (Axis.columns t (painted t J G) x) (Incident.site links) (us ++ vs) := by
  obtain ⟨_,_,old⟩ := job.post.slab
  filter_upwards [job.ordered,models old.logical,models_before logic,CutList.edit_stationary_iff legal,
    closed] with t ordered prev now fixed limits z mz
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
  have prior : z ∈ spine job.x := by rw [cut];simp at mz ⊢;tauto
  have width := prev.shape.order.width z prior
  have off := OuterColumns.buffered (ps:=ps) (qs:=qs) tiles (ctx.w.faces.left.trans ctx.w.faces.right) prev.shape.order
    (by rw [same];exact cut) mz
  have edge := limits ctx.toSlab same

  have axis (high : Bool) :
      Pin.column (Axis.columns t (painted t J G) x) high (Incident.site links z) =
      Pin.column (Axis.columns t (painted t I K) job.x) high z := by
    by_cases side : z.polarity = b
    · apply same_axis (view:=ctx.view) (l:=job.lo.eval t) (r:=job.hi.eval t)
        prev now prior (after _ mz) side
      right
      refine ⟨ctx.fr.edit,ctx.fr.left,ctx.fr.right,?_⟩
      have prior' := prev.plain prior side
      have ends := Pin.matches_of_mem prev.cert prev.pad.legal prior'
      rw [eq] at ends
      obtain ⟨p,q,hp,hq⟩ := ends
      have co := bw z prior' p q hp hq
      rcases off with west|east
      · left
        apply le_trans (b:=(Axis.columns t (painted t I K) job.x).hi z) (by cases high;exact width.le;exact le_rfl)
        by_cases h : ps = []
        · exact west.1.trans (edge.1 h)
        exact co.2.le.trans (OuterColumns.left_of_cut ctx.w q (co.2.symm.trans_lt (west.2 h)))
      right
      apply le_trans (b:=(Axis.columns t (painted t I K) job.x).lo z) _ (by cases high;exact le_rfl;exact width.le)
      by_cases h : qs = []
      · exact (edge.2 h).trans east.1
      exact (OuterColumns.right_of_cut ctx.w p ((east.2 h).trans_eq co.1)).trans co.1.ge
    have other : z.polarity = !b := by cases e : z.polarity <;> cases b <;> first | rfl | exact (side e).elim
    exact same_axis (view:=ctx.view) (l:=job.lo.eval t) (r:=job.hi.eval t)
      prev now prior (after _ mz) other (.inl eq)
  exact ⟨axis false,axis true⟩

theorem save_columns (job : Work root I J K G u b flip p xs h f src out)
    (legal : PerturbedEdit I K b p xs J G flip)
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (logic : BareLogical x J G name) (links : Links)
    (after : ∀ z ∈ us ++ vs, Incident.site links z ∈ spine x)
    (closed : ClosedFaces job) :
    ∀ᶠ t in levels, Preserved (Axis.columns t (painted t I K) job.x)
      (Axis.columns t (painted t J G) x) (Incident.site links) (us ++ vs) := by
  apply save_extended (ps:=[]) (qs:=[]) job legal cut logic links after
  filter_upwards [closed] with t h e eq
  exact ⟨fun _ => (h e eq).1,fun _ => (h e eq).2⟩

theorem Snapshot.saved (sn : Snapshot a' D (a'.currentData us vs rim) name)
    (s : Surface D k q c) (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (ord : spine (a'.currentData us vs rim) = (slice q us vs).full)
    (closed : ClosedFaces job) :
    SavedColumns q (a'.currentData us vs rim) us vs := by
  obtain ⟨_,logic⟩ := sn.graph s cut
  apply save_columns job s.edit cut logic (relabel q) _ closed
  intro z mz
  rw [ord,Slice.full,slice]
  rcases List.mem_append.mp mz with l|r
  · exact List.mem_append_left _ (List.mem_map_of_mem l)
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem r))

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
