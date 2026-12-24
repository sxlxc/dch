module
public import DCH.Unified.Merger.SpineFront.GuardFacts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

variable {τ : Params} {vs pre tail lane : List Loc} {lo hi : Loc} {k : Shortcut} {c : Cut}

theorem gap_bounds (span : lane = (pre ++ [lo]) ++ vs ++ hi :: tail) (inc : ordered τ lane) :
    ordered τ (lo :: vs) ∧ ordered τ (vs ++ [hi]) ∧
    (∀ x ∈ lo :: vs, abscissa τ x < abscissa τ hi) ∧
    (∀ x ∈ vs ++ [hi], abscissa τ lo < abscissa τ x) ∧
    ∀ x ∈ lane, abscissa τ lo < abscissa τ x → abscissa τ x < abscissa τ hi → x ∈ vs := by
  rw [span] at inc ⊢
  obtain ⟨left,right,cross⟩ := List.pairwise_append.mp inc
  obtain ⟨prefix_,mid,across⟩ := List.pairwise_append.mp left
  obtain ⟨_,_,before⟩ := List.pairwise_append.mp prefix_
  have after := (List.pairwise_cons.mp right).1
  have ml : lo ∈ pre ++ [lo] := by simp
  have mh : hi ∈ hi :: tail := by simp
  refine ⟨List.pairwise_cons.mpr ⟨across _ ml,mid⟩,List.pairwise_append.mpr
    ⟨mid,by simp,fun x m y n => ?_⟩,?_,?_,?_⟩
  · obtain rfl := List.mem_singleton.mp n
    exact cross _ (List.mem_append_right _ m) _ mh
  · intro x m
    apply cross _ _ _ mh
    simp at m ⊢;tauto
  · intro x m
    rcases List.mem_append.mp m with n|n
    · exact across _ ml _ n
    obtain rfl := List.mem_singleton.mp n
    exact cross _ (List.mem_append_left _ ml) _ mh
  intro x m l r
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with ((n|rfl)|n)|rfl|n
  · exact (lt_asymm l (before _ n _ (by simp))).elim
  · exact (lt_irrefl _ l).elim
  · exact n
  · exact (lt_irrefl _ r).elim
  exact (lt_asymm r (after _ n)).elim

theorem west_fence (span : lane = (pre ++ [lo]) ++ vs ++ hi :: tail) (inc : ordered τ lane)
    (off : lo.shortcut ≠ some c.addr) (hit : hi.shortcut = some c.addr)
    (test : ∀ v ∈ lane, v.shortcut = some c.addr ↔ high τ k v) :
    (westGuard lo hi vs).shortcut ≠ some c.addr ∧
      abscissa τ (westGuard lo hi vs) < abscissa τ hi ∧
      Fence τ k lane (westGuard lo hi vs) (· < ·) := by
  obtain ⟨ord,_,bound,_,inside⟩ := gap_bounds span inc
  obtain ⟨m,ne,last⟩ := west_guard (hi:=hi) ord
  have mh : hi ∈ lane := by simp [span]
  refine ⟨ne.elim (fun e => by rw [e]; exact off) (fun e => by rwa [←hit]),
    bound _ m,.inr ⟨_,mh,bound _ m,(test _ mh).mp hit,?_⟩⟩
  intro v mv lt up
  have low : abscissa τ lo ≤ abscissa τ (westGuard lo hi vs) := by
    rcases List.mem_cons.mp m with e|e
    · rw [e]
    exact ((List.pairwise_cons.mp ord).1 _ e).le
  have fresh := inside _ mv (low.trans_lt lt) up
  exact (test _ mv).mp (by
    rw [←hit]
    exact not_not.mp (fun e => lt.not_ge (last _ fresh e)))

theorem east_fence (span : lane = (pre ++ [lo]) ++ vs ++ hi :: tail) (inc : ordered τ lane)
    (off : hi.shortcut ≠ some c.addr) (hit : lo.shortcut = some c.addr)
    (test : ∀ v ∈ lane, v.shortcut = some c.addr ↔ high τ k v) :
    (eastGuard lo hi vs).shortcut ≠ some c.addr ∧
      abscissa τ lo < abscissa τ (eastGuard lo hi vs) ∧
      Fence τ k lane (eastGuard lo hi vs) (· > ·) := by
  obtain ⟨_,ord,_,bound,inside⟩ := gap_bounds span inc
  obtain ⟨m,ne,first⟩ := east_guard (lo:=lo) ord
  have ml : lo ∈ lane := by simp [span]
  refine ⟨ne.elim (fun e => by rw [e]; exact off) (fun e => by rwa [←hit]),
    bound _ m,.inr ⟨_,ml,bound _ m,(test _ ml).mp hit,?_⟩⟩
  intro v mv lt low
  have up : abscissa τ (eastGuard lo hi vs) ≤ abscissa τ hi := by
    rcases List.mem_append.mp m with e|e
    · exact ((List.pairwise_append.mp ord).2.2 _ e _ (by simp)).le
    rw [List.mem_singleton.mp e]
  have fresh := inside _ mv low (lt_of_lt_of_le lt up)
  exact (test _ mv).mp (by
    rw [←hit]
    exact not_not.mp (fun e => lt.not_ge (first _ fresh e)))

end DCH.Unified.Merger.SpineFront
