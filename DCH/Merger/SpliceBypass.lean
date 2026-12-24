module

public import DCH.Merger.EndBridge
public import DCH.Merger.Splice
import Mathlib.Tactic

/-! # Bypass targets at a replacement splice

The surviving neighbor on the bridge side of a removed endpoint
delimits a whole interval of unchanged incident links. These links,
and the opposite old contact, bound the contact of a new mixed edge.
-/

@[expose] public section
namespace DCH.Merger
open Set

namespace SpliceView.Valid
variable {v : SpliceView} {S S' : Finset Point} (h : v.Valid S S')
include h

theorem before_left_target {t a : Point} (target : v.leftEnd = some t)
    (input : a ∈ S') (before : a.1 < t.1) :
    ∃ n : Neighbors, n.point = a ∧ n.Valid S ∧ n.Valid S' := by
  apply h.unchanged input
  rw [target]
  have sorted : (v.prefixPart ++ t :: (v.fresh ++ v.rightEnd.toList ++ v.suffixPart)).Pairwise
      (fun (p q : Point) => p.1 < q.1) := by
    simpa [SpliceView.newList,target,List.append_assoc] using h.after.increasing
  have after := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1
  intro within
  simp only [Option.toList_some,List.cons_append,List.nil_append,List.mem_cons] at within
  rcases within with eq | mem
  · exact before.ne (congrArg Prod.fst eq)
  · exact before.asymm (after _ (List.mem_append_left _ mem))

theorem after_right_target {t a : Point} (target : v.rightEnd = some t)
    (input : a ∈ S') (after : t.1 < a.1) :
    ∃ n : Neighbors, n.point = a ∧ n.Valid S ∧ n.Valid S' := by
  apply h.unchanged input
  rw [target]
  have sorted : ((v.prefixPart ++ (v.leftEnd.toList ++ v.fresh)) ++ t :: v.suffixPart).Pairwise
      (fun (p q : Point) => p.1 < q.1) := by
    simpa [SpliceView.newList,target,List.append_assoc] using h.after.increasing
  have before := (List.pairwise_append.mp sorted).2.2
  intro within
  simp only [Option.toList_some,List.mem_append,List.mem_singleton] at within
  rcases within with mem | eq
  · exact after.asymm (before _ (List.mem_append_right _ (List.mem_append.mpr mem)) t (by simp))
  · exact after.ne' (congrArg Prod.fst eq)

theorem left_target_bounds {t : Point} (target : v.leftEnd = some t) : t.1 < v.old.1 := by
  have sorted : (v.prefixPart ++ t :: v.old :: (v.rightEnd.toList ++ v.suffixPart)).Pairwise
      (fun (p q : Point) => p.1 < q.1) := by
    simpa [SpliceView.oldList,target,List.append_assoc] using h.before.increasing
  exact (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 _ (by simp)

theorem right_target_bounds {t : Point} (target : v.rightEnd = some t) : v.old.1 < t.1 := by
  have sorted : ((v.prefixPart ++ v.leftEnd.toList) ++ v.old :: t :: v.suffixPart).Pairwise
      (fun (p q : Point) => p.1 < q.1) := by
    simpa [SpliceView.oldList,target,List.append_assoc] using h.before.increasing
  exact (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 _ (by simp)

/-- Orient the target toward the surviving old contact. The new mixed
edge beyond that target cannot run back through the protected arc. -/
theorem left_neighbor_barrier {T : Finset Point} {x t g k : Point}
    (shrink : upperClosure S' ⊆ upperClosure S)
    (old : Adjacent (upperVertices (S ∪ T : Finset Point)) x v.old) (barrier : x ∈ T) (separate : x ∉ S')
    (target : v.leftEnd = some t) (after : x.1 < k.1)
    (fresh : Adjacent (upperVertices (S' ∪ T : Finset Point)) g k) (input : g ∈ S') :
    t.1 ≤ g.1 :=
  deleted_right_target_barrier shrink old barrier separate (h.left_target_bounds target).le after fresh input
    (fun _ ha span => h.before_left_target target ha span.2)

theorem right_neighbor_barrier {T : Finset Point} {x t g k : Point}
    (shrink : upperClosure S' ⊆ upperClosure S)
    (old : Adjacent (upperVertices (S ∪ T : Finset Point)) v.old x) (barrier : x ∈ T) (separate : x ∉ S')
    (target : v.rightEnd = some t) (before : k.1 < x.1)
    (fresh : Adjacent (upperVertices (S' ∪ T : Finset Point)) k g) (input : g ∈ S') :
    g.1 ≤ t.1 :=
  deleted_left_target_barrier shrink old barrier separate (h.right_target_bounds target).le before fresh input
    (fun _ ha span => h.after_right_target target ha span.1)

end SpliceView.Valid
end DCH.Merger
