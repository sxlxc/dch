module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationRim
import Mathlib.Tactic

/-! The directory entries of surviving locators are carried across the retagging. Only packet addresses need to be supplied. -/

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

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}

namespace Predict
open CertRefine.PerturbBridge (wrap)
variable (fc : Predict q c ids x tags) {v : Loc} {d : Bool}

private theorem real_point {i : ℕ} (m : v.point ∈ DisjointCore.source J G d)
    (valid : v.base = none ↔ v.virtual = true) (e : i ∈ v.base) : v.point.pt ∈ J.points := by
  have off : v.virtual ≠ true := by intro eq;rw [valid.mpr eq] at e;contradiction
  unfold Loc.virtual at off
  cases d <;> simp only [DisjointCore.source,↓reduceIte,Bool.false_eq_true,wrap,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at m
  all_goals
    rcases m with eq | (eq | (⟨p,mp,eq⟩ | eq)) | eq
    all_goals
      first
      | (rw [← eq];exact Tie.side_in (I:=J) (d:=false) mp)
      | (rw [← eq];exact Tie.side_in (I:=J) (d:=true) mp) | (rw [eq] at off;exact (off rfl).elim)

theorem retained (job : Work root I J K G u b flip p xs h f src out)
    (m : v ∈ job.data.lane d) : v ∈ job.x.all ∨ v ∈ job.vs := by
  by_cases eq : d = b
  · subst d
    obtain ⟨pre,tail,span,now⟩ := job.post.model.span
    rw [now] at m
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with ((m|m)|m)|(m|m)
    · left;apply Indexing.in_all (d:=b);simp [span,m]
    · left;apply Indexing.in_all (d:=b);simp [span,m]
    · exact .inr m
    · left;apply Indexing.in_all (d:=b);simp [span,m]
    left;apply Indexing.in_all (d:=b);simp [span,m]
  have other : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  rw [other, job.post.model.other] at m
  exact Or.inl (Indexing.in_all m)

include fc in
theorem base_rows {k : ℕ} (prior : AtView D root I K u k h job.x p)
    (graph : Graph x c.plan.hull.root base)
    (packet : ∀ v ∈ job.vs, ∀ i ∈ v.base, i = D.base v.point.pt) :
    ∀ v ∈ x.all, ∀ i ∈ v.base, v.point.pt ∈ J.points ∧ i = D.base v.point.pt := by
  obtain ⟨_,_,_,_,_,old,_⟩ := prior.canonical.choose_spec.1
  intro v mv i mi
  obtain ⟨d,m⟩ : ∃ d, v ∈ x.lane d :=
    (List.mem_append.mp mv).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  have src : v.point ∈ DisjointCore.source J G d := by
    rw [←source fc];exact List.mem_map_of_mem m
  constructor
  · obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp m
    exact real_point src ((graph.lanes d).cells j hj).2.1 mi
  rw [fc.projection.lane] at m
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
  rcases retained job mw with keep|fresh
  · exact (old.realBase w keep i mi).2
  exact packet w fresh i mi

end Predict
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
