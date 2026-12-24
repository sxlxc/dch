module
public import DCH.Unified.Merger.SpineFront.PassageList
import Mathlib.Tactic

/-! The removed marked vertex lies strictly between its two original guards. Consequently the new lane still begins and ends outside this run. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open DisjointCoreCreate.Bridge Extract CutList

namespace Passage

variable {τ : Params} {p lo hi l r v w : Loc} {vs pre tail lane old : List Loc}
  {c : Cut} {x : Data} {d : Bool} {J : Inputs}

theorem outer (past : old = pre ++ lo :: p :: hi :: tail)
    (br : Bracket old c l r) (hit : p.shortcut = some c.addr) :
    l ∈ pre ++ [lo] ∧ r ∈ hi :: tail := by
  obtain ⟨τ,inc,run⟩ := br.run.exists
  obtain ⟨ll,rr⟩ := (run p (by simp [past])).mp hit
  have e : old = (pre ++ [lo]) ++ p :: hi :: tail := by simp [past]
  have ord := inc
  rw [e,List.pairwise_append] at ord
  obtain ⟨_,right,across⟩ := ord
  have west := br.left
  have east := br.right
  rw [e] at west east
  constructor
  · refine (List.mem_append.mp west).resolve_right ?_
    intro m
    rcases List.mem_cons.mp m with h|m
    · rw [h] at ll;exact lt_irrefl _ ll
    exact lt_asymm ll ((List.pairwise_cons.mp right).1 _ m)
  have m := (List.mem_append.mp east).resolve_left
    (fun m => lt_asymm rr (across _ m p List.mem_cons_self))
  exact (List.mem_cons.mp m).resolve_left (by intro h;rw [h] at rr;exact lt_irrefl _ rr)

theorem exposed (past : old = pre ++ lo :: p :: hi :: tail)
    (now : lane = (pre ++ [lo]) ++ vs ++ hi :: tail)
    (br : Bracket old c l r) (hit : p.shortcut = some c.addr)
    (found : ∃ z ∈ lane, z.shortcut = some c.addr) :
    (∃ u, On p false lane u) ∧ (∃ u, On p true lane u) := by
  obtain ⟨τ,inc,run⟩ := br.run.exists
  obtain ⟨w,mw,yes⟩ := found
  have atW := yes.trans hit.symm
  constructor
  · obtain ⟨u,a,b,prev,curr⟩ : ∃ u a b, old = u::a ∧ lane = u::b := by
      cases pre with
      | nil => exact ⟨lo,_,_,past,by simpa using now⟩
      | cons v xs => exact ⟨v,_,_,past,now⟩
    have no : u.shortcut ≠ p.shortcut := by
      intro mark
      have small := ((run u (by simp [prev])).mp (mark.trans hit)).1
      have ml := br.left
      rw [prev] at inc ml
      rcases List.mem_cons.mp ml with h|m
      · rw [h] at small;exact lt_irrefl _ small
      exact lt_asymm small ((List.pairwise_cons.mp inc).1 _ m)
    rw [curr] at mw ⊢
    exact first_enter no mw atW
  obtain ⟨u,a,b,prev,curr⟩ : ∃ u a b, old = a ++ [u] ∧ lane = b ++ [u] := by
    cases eq : tail.reverse with
    | nil =>
      have h := List.reverse_eq_nil_iff.mp eq
      exact ⟨hi,pre ++ [lo,p],(pre ++ [lo]) ++ vs,by simp [past,h],by simp [now,h]⟩
    | cons v xs =>
      have h : tail = xs.reverse ++ [v] := by simpa using congrArg List.reverse eq
      exact ⟨v,pre ++ lo :: p :: hi :: xs.reverse,(pre ++ [lo]) ++ vs ++ hi :: xs.reverse,
        by simp [past,h],by simp [now,h]⟩
  have no : u.shortcut ≠ p.shortcut := by
    intro mark
    have small := ((run u (by simp [prev])).mp (mark.trans hit)).2
    have mr := br.right
    rw [prev] at inc mr
    rcases List.mem_append.mp mr with m|m
    · exact lt_asymm small ((List.pairwise_append.mp inc).2.2 _ m _ List.mem_cons_self)
    rw [List.mem_singleton.mp m] at small
    exact lt_irrefl _ small
  rw [curr] at mw ⊢
  exact last_leave no mw atW


end Passage
end DCH.Unified.Merger.SpineFront
