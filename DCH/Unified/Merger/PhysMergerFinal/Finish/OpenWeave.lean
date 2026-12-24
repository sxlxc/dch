module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenInterior
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClosedInterval
import Mathlib.Tactic

/-! The four possible combinations of open boundaries consume two old cells on each active side. -/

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
open DCH.Merger.Physical.PaperReplace.EqualityIndex Reestablish
variable {S T U : Finset Point} {H : Finset Shortcut} {tab : CandidateTable S}
  {l r : ℝ} {bs : List (SiteBand S T H)}
local notation "B" => SiteBand S T H

open GuardIndex ArchiveWindow
variable {R : Finset Shortcut} {v : Columns} {other : CandidateTable T}
  {sta edit : List SiteData} {x : Data} {tags : Links}

private theorem scan_interval (op : Opposite (K:=R) other bs)
    (edges : SiteBand.Tiling U l r bs)
    (fw : List.Forall₂ (Border.Link τ) (bs.filter isForward) sta)
    (read : Reflects τ S T H sta v)
    (bw : List.Forall₂ (ColumnsFit v) (outside op) edit) :
    ∃ rows, Weaves op sta edit rows ∧ SpineCore.Interval v l r (rows.map Prod.snd) := by
  induction op generalizing l r sta edit with
  | done =>
    cases edges
    cases fw
    cases bw
    exact ⟨[],⟨rfl,rfl,rfl⟩,.done⟩
  | forward p q next ih =>
    cases edges with
    | cons _ _ _ segment =>
      cases fw with
      | @cons _ z _ _ link rem =>
        obtain ⟨rows,⟨ord,west,east⟩,it⟩ := ih segment rem (fun _ m => read _ (.tail _ m)) bw
        obtain ⟨lo,hi⟩ := read z List.mem_cons_self p q link.1 link.2.1
        refine ⟨(false,z)::rows,⟨congrArg (false :: ·) ord,congrArg (z :: ·) west,east⟩,.step lo ?_⟩
        rw [hi]
        exact it
  | reverse e f p q lo hi cells next ih =>
    cases edges with
    | cons _ _ _ segment =>
      change List.Forall₂ (ColumnsFit v) (stored cells ++ outside next) edit at bw
      obtain ⟨block,tail,rfl,al,more⟩ := DisjointCoreTwoPhase.Archive.split_rows bw
      obtain ⟨rows,⟨ord,west,east⟩,it⟩ := ih segment fw read more
      refine ⟨block.map (Prod.mk true) ++ rows,⟨?_,?_,?_⟩,?_⟩
      · simp [TwoPhaseEngine.order,ord,al.length_eq,Function.comp_def,List.map_const']
      · simpa [PhysMergerStep.stream,List.filter_map,Function.comp_def] using west
      · simp [PhysMergerStep.stream,List.filter_map,Function.comp_def] at east ⊢
        exact east
      have seq := stored_interval cells al (ys:=rows.map Prod.snd) (a:=r)
      simp only [SiteEnd.point,lo,hi] at seq
      change SpineCore.Interval v e.point.1 r _
      simpa [Function.comp_def] using seq it

private theorem linked_stationary {rows : List SiteData} {raw : List B}
    (one : List.Forall₂ (Border.Link τ) (raw.filter isForward) rows)
    (two : List.Forall₂ GuardLift.Same rows sta) :
    List.Forall₂ (Border.Link τ) ((interiorBands raw).filter isForward) sta := by
  have eq : (interiorBands raw).filter isForward = raw.filter isForward := by
    rw [interiorBands,List.filter_filter,←Border.fused_link raw]
    exact List.filter_congr (by
      intro x _
      cases x with
      | ordinary a => cases a <;> rfl
      | reversed => rfl)
  rw [eq]
  generalize raw.filter isForward = xs at one ⊢
  induction one generalizing sta with
  | nil => cases two; exact .nil
  | @cons x y _ _ ok _ ih =>
    cases two with
    | cons same more =>
      refine .cons ?_ (ih more)
      cases x with
      | ordinary a =>
        cases a with
        | normal => exact ⟨same.lo ▸ ok.1,same.hi ▸ ok.2.1,same.inner ▸ ok.2.2⟩
        | inverted => exact False.elim ok
      | reversed => exact False.elim ok

open Block Assemble
variable {r₀ : Block.Frame (3+N)}
  (q : Routed r₀ y events div initial final s a elapsed work)
  {f₁ : First a (Finish.middle r₀) elapsed τ}

theorem interior_tiling
    (d : Passage f₁ s y events div initial final work)
    (legal : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div) (old : Boundaries job.x)
    (model : Cross.Model τ (painted τ J G) J x v)
    (lo : ∀ z ∈ q.pass.result.sta, Incident.site (relabel q) z ∈ History.plain x (!b))
    (hi : ∀ z ∈ q.pass.result.edit, Incident.site (relabel q) z ∈ History.plain x b)
    (bands : SiteBand.Tiling U l r (interiorBands (Reverse.bands f₁))) :
    SpineCore.Interval v l r ((q.pass.result.fresh.map Prod.snd).map (Incident.site (relabel q))) := by
  have fw := first_links f₁
  rw [←d.result.stationary] at fw
  obtain ⟨one,two⟩ := q.same_sites d legal search old
  have read := reflects_prior (H:=job.x.family τ b) model lo
  rw [Bool.not_not] at read
  have src := linked_stationary (relink fw d.result.normal.sta_change) one
  have backward : List.Forall₂ (History.Corresponds τ) (outside d.result.op) d.result.edit := by
    rw [←Border.outside_blocks]
    exact (recast_core d.result.weave).linked
  have bw := fit_of_rows (transfer backward two)
    (reflects_prior (H:=job.x.family τ (!b)) model hi)
  obtain ⟨rows,woven,it⟩ := scan_interval d.result.op bands src read bw
  have eq := (weaves q d legal search old).unique woven
  rw [eq]
  exact reindex it (fun _ _ => ⟨rfl,rfl⟩)

end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
