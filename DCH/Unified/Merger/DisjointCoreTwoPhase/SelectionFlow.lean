module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Marks
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FuseAll
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

variable {side : Bool}

open Dispatch
namespace Phase

theorem parts (act : Action) (sites : List SiteData) :
    origins (pending act sites) ∪ origins (stored act sites) = origins sites := by
  unfold pending stored
  split <;> simp [origins]

theorem Reach.marked {s t : State} {xs : List SiteData} {b : Queue}
    (h : Reach s xs t b) : ∃ e : Finset Point, e.card ≤ b.picked ∧
      origins b.todo ∪ origins b.done ⊆ origins xs ∪ e := by
  induction h with
  | base => exact ⟨∅,by simp [input],by simp [input,origins]⟩
  | @step a c v z p q l r w tail done tested picked sites spent k _ _ _ out _ ih =>
    obtain ⟨old,cap,inc⟩ := ih
    obtain ⟨fresh,small,add⟩ := new_marks out
    refine ⟨old ∪ fresh,(Finset.card_union_le _ _).trans (Nat.add_le_add cap small),?_⟩
    simp only [next,origins_append]
    rw [show ∀ a b c d : Finset Point, (a ∪ b) ∪ (c ∪ d) = a ∪ c ∪ (b ∪ d) by
      intros;ext;simp;tauto,parts]
    intro u mem
    have first (m : u ∈ origins [z] ∪ (origins tail ∪ origins done)) :
        u ∈ origins xs ∪ (old ∪ fresh) := by
      have prior : u ∈ origins (z::tail) ∪ origins done := by
        simp [origins] at m ⊢;tauto
      have val := inc prior
      simp only [Finset.mem_union] at val ⊢;tauto
    rcases Finset.mem_union.mp mem with y|y
    · rcases Finset.mem_union.mp (add y) with m|m
      · exact first (Finset.mem_union_left _ m)
      exact Finset.mem_union_right _ (Finset.mem_union_right _ m)
    exact first (Finset.mem_union_right _ y)

end Phase

open Phase
namespace Fusion

def names : List Job → Finset Point
  | [] => ∅
  | j::js => (marks j.lo ∪ marks j.hi) ∪ (marks j.revLo ∪ marks j.revHi) ∪ names js

theorem Made.names_eq {f h : Heap} {a b : Word} {xs ys : List SiteData} {js : List Job}
    (m : Made side f a b js h xs ys) : origins xs ∪ origins ys = names js := by
  induction m with
  | nil => simp [origins,names]
  | @cons f a b j js x y g xs ys result _ ih =>
    have lo : x.lo = j.lo := congrArg SiteData.lo result.forward
    have hi : x.hi = j.hi := congrArg SiteData.hi result.forward
    rw [origins,origins,names,lo,hi,result.candidate.1,result.candidate.2.1,← ih]
    ac_rfl

end Fusion

theorem PhaseResult.marks {s t : State} {xs : List SiteData} {b : Phase.Queue}
    {r p k : ℕ} (h : PhaseResult s t xs b r p k) :
    ∃ e : Finset Point, e.card ≤ b.picked ∧ origins b.done ⊆ origins xs ∪ e := by
  simpa [h.empty,origins] using h.visited.marked

end DCH.Unified.Merger.DisjointCoreTwoPhase
