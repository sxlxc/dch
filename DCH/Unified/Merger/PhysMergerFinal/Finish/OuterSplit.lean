module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OuterJoint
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
namespace OwnerPatch
open SpineCore.Init SpineCore.Init.Cross Set
open TieBookWrapper (Row)
variable {x : Data} {root : ℕ} {base g h : Heap} {tab : IncidentTable}
  {I A : Inputs} {K : Finset Point} {name : Name} {τ : Params} {c : Columns}
  {o : OwnerRec} {d high : Bool} {z y : SiteData} {us vs zs : List SiteData}

def band (us ms vs : List SiteData) :=
  us.getLast?.toList ++ ms ++ vs.head?.toList

theorem outside_split {l r ms : List SiteData} (seq : l ++ r = us ++ (ms ++ vs))
    (ne : l ++ r ≠ []) (off : ∀ d z, near d l r = some z → z ∉ band us ms vs) :
    (∃ t, us = l ++ t ∧ t ≠ [] ∧ r = t ++ (ms ++ vs)) ∨
    (∃ t, vs = t ++ r ∧ t ≠ [] ∧ l = us ++ (ms ++ t)) := by
  have left : ∀ z, l.getLast? = some z → z ∉ band us ms vs := off true
  have right : ∀ z, r.head? = some z → z ∉ band us ms vs := off false
  rcases List.append_eq_append_iff.mp seq with ⟨t,e,f⟩|⟨t,e,f⟩
  · by_cases a : t = []
    · subst t
      simp only [List.append_nil,List.nil_append] at e f
      subst us r
      have nil : l.getLast? = none := by
        cases b : l.getLast? with
        | none => rfl
        | some z => exact (left z b (by simp [band,b])).elim
      have hl := List.getLast?_eq_none_iff.mp nil
      subst l
      cases ms with
      | cons z => exact (right z rfl (by simp [band])).elim
      | nil =>
        cases vs with
        | cons z => exact (right z rfl (by simp [band])).elim
        | nil => exact (ne rfl).elim
    exact .inl ⟨t,e,a,f⟩
  rcases List.append_eq_append_iff.mp f with ⟨ys,eq,tail⟩|⟨ys,eq,tail⟩
  · refine .inr ⟨ys,tail,?_,by rw [e,eq]⟩
    intro b
    subst ys
    simp only [List.append_nil,List.nil_append] at eq tail
    subst t vs
    have empty : r.head? = none := by
      cases a : r.head? with
      | none => rfl
      | some z => exact (right _ a (by simp [band,a])).elim
    have hr := List.head?_eq_none_iff.mp empty
    subst r l
    cases a : (us ++ ms).getLast? with
    | none => exact (ne (by rw [List.getLast?_eq_none_iff.mp a];rfl)).elim
    | some z =>
      refine (left _ a ?_).elim
      rw [List.getLast?_append] at a
      cases b : ms.getLast? with
      | none =>
        rw [b,Option.none_or] at a
        simp [band,a]
      | some y =>
        rw [b,Option.some_or] at a
        cases Option.some.inj a
        simp [band,List.mem_of_getLast? b]
  subst l ms r
  cases ys with
  | cons z => exact (right z rfl (by simp [band])).elim
  | nil =>
    cases vs with
    | cons z => exact (right z rfl (by simp [band])).elim
    | nil =>
      have aux : (us ++ t).getLast? ≠ none :=
        fun bad => ne (by rw [List.getLast?_eq_none_iff.mp bad];rfl)
      obtain ⟨z,a⟩ := Option.ne_none_iff_exists'.mp aux
      refine (left _ a ?_).elim
      rw [List.getLast?_append] at a
      cases b : t.getLast? with
      | none =>
        rw [b,Option.none_or] at a
        simp [band,a]
      | some y =>
        rw [b,Option.some_or] at a
        cases Option.some.inj a
        simp [band,List.mem_of_getLast? b]

end OwnerPatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
