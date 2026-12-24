module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OrdinaryRay
import Mathlib.Tactic

/-! The retained inner lists and each recorded support point survive the edited lane. -/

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


open DisjointCoreCreate Relabel Refine
namespace ArchiveNames

variable {z : SiteData} {d : Bool} {e : BoundRec} {x x' : Data} {tags : Links}
  {v : Loc} {vs : List Loc} {w : Option Loc} {rt : Option ℕ} {c : Cut}


open Historical Exchange PhysMergerStep
open Launch (oldInner oldOuter edited family)
variable {S V T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable S}
  {view : SpliceView} {l r : SiteEnd S V H} {high : Bool}

open Start.Fixed
open DisjointCoreCreate.Anchors
variable {r' : Block.Frame (3+N)} (q : Block.Routed r' y events div initial final s a elapsed work)
  {line : Line}

theorem retained_span (h : vs.Sublist (job.x.lane d)) (safe : job.a.pivot ∉ vs) :
    vs.Sublist (job.data.lane d) := by
  by_cases db : d = b
  · subst d
    obtain ⟨pre,post,prior,next⟩ := job.post.model.span
    let valid := fun v : Loc => decide (v ≠ job.a.pivot)
    have all : vs.filter valid = vs := List.filter_eq_self.mpr (fun v mv =>
      decide_eq_true (fun eq => safe (eq ▸ mv)))
    have sub := h.filter valid
    have shape : job.x.lane b = (pre ++ [job.lo]) ++ job.a.pivot :: job.hi :: post := by
      simp [prior]
    rw [all,shape,List.filter_append,List.filter_cons_of_neg (by simp [valid])] at sub
    rw [next]
    exact sub.trans (((List.filter_sublist ..).trans (List.sublist_append_left _ _)).append
      (List.filter_sublist ..))
  have other : d = !b := by cases d <;> cases b <;> first | contradiction | rfl
  rw [other,job.post.model.other,←other]
  exact h

theorem retained_origin (away : job.a.pivot.eval τ ∉ edited job τ) (m : v ∈ job.x.lane d)
    (new : v.eval τ ∈ upperVertices ((painted τ J G).side d).toFinset) :
    v ∈ job.data.lane d := by
  by_cases db : d = b
  · subst d
    apply Start.Bridge.retained job m
    intro eq
    subst v
    exact away (upperVertices_subset _ new)
  have other : d = !b := by cases d <;> cases b <;> first | contradiction | rfl
  rw [other,job.post.model.other,←other]
  exact m

include q in
theorem retained_end (edit : PerturbedEdit I K b p xs J G flip)
    (away : job.a.pivot.eval τ ∉ edited job τ) (m : z ∈ job.data.archive d)
    (plain : z.owner = none) (high : Bool) (safe : (boundary z high).vertex ≠ job.a.pivot)
    (ref : EndAt job.x d (boundary z high))
    {e : SiteEnd ((painted τ J G).side d).toFinset ((painted τ J G).side (!d)).toFinset H}
    (cur : (Incident.bound tags (boundary z high)).matches τ high e) :
    EndAt job.data d (boundary z high) := by
  cases e with
  | equality eq =>
    obtain ⟨kind,_,l,ml,adj,_⟩ := cur
    obtain ⟨v,k,both⟩ := ref.resolve_right (fun bad => Kind.noConfusion (kind.symm.trans bad.1))
    refine .inl ⟨Start.Bridge.retained job v safe,k,?_⟩
    intro line mem
    have seen : (Incident.bound tags (boundary z high)).line = some (Incident.line tags line) :=
      Option.map_eq_some_iff.mpr ⟨line,mem,rfl⟩
    cases Option.some.inj (seen.symm.trans ml)
    obtain ⟨a,b,rest⟩ := both line mem
    exact ⟨retained_origin away a adj.1,retained_origin away b adj.2.1,rest⟩
  | selected cert =>
    obtain ⟨kind,_,l,ml,adj,_⟩ := cur
    obtain ⟨k,⟨v,both⟩,exit⟩ := ref.resolve_left
      (fun bad => Kind.noConfusion (kind.symm.trans bad.2.1))
    refine .inr ⟨k,⟨Start.Bridge.retained job v safe,?_⟩,?_⟩
    · intro line mem
      have seen : (Incident.bound tags (boundary z high)).line = some (Incident.line tags line) :=
        Option.map_eq_some_iff.mpr ⟨line,mem,rfl⟩
      cases Option.some.inj (seen.symm.trans ml)
      exact ⟨retained_origin away (both line mem).1 adj.1,
        retained_origin away (both line mem).2 adj.2.1⟩
    intro line mem
    obtain ⟨v,mv,hit⟩ := exit line mem
    refine ⟨v,mv,?_⟩
    by_cases db : d = b
    · subst d
      exact other_ray hit
    have other : d = !b := by cases d <;> cases b <;> first | contradiction | rfl
    subst d
    rw [Bool.not_not] at hit ⊢
    exact stationary_ray q edit m plain k mem hit mv

end ArchiveNames
end DCH.Unified.Merger.PhysMergerFinal.Finish
