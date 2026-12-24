module

public import DCH.Merger.StablePartner
import Mathlib.Tactic

/-! # Live input records for the saved bridge bypasses -/

@[expose] public section
namespace DCH.Merger
open Set

namespace SpliceView.Valid
variable {v : SpliceView} {S S' : Finset Point} (h : v.Valid S S')
include h

theorem keeps_input {q : Point} (old : q ∈ S) (survives : q ≠ v.old) : q ∈ S' := by
  apply (h.after.inputs _).mp
  have mem := (h.before.inputs _).mpr old
  simp only [SpliceView.oldList,List.mem_append,List.mem_singleton] at mem
  simp only [SpliceView.newList,List.mem_append]
  tauto

theorem fresh_or_old {q : Point} (now : q ∈ S') : q ∈ v.fresh ∨ q ∈ upperVertices S := by
  have mem := (h.after.inputs _).mpr now
  by_cases fresh : q ∈ v.fresh
  · exact Or.inl fresh
  · apply Or.inr ((h.before.vertices _).mp ?_)
    simp only [SpliceView.newList,List.mem_append] at mem
    simp only [SpliceView.oldList,List.mem_append,List.mem_singleton]
    tauto

theorem absent_right_target (missing : v.rightEnd = none) :
    ∀ q ∈ upperVertices S, q.1 ≤ v.old.1 := by
  intro q hq
  have eq : v.oldList = (v.prefixPart ++ v.leftEnd.toList) ++ [v.old] := by
    simp [SpliceView.oldList,missing,h.right missing]
  have sorted := h.before.increasing
  have mem := (h.before.vertices _).mpr hq
  rw [eq] at sorted mem
  rcases List.mem_append.mp mem with pre | atOld
  · exact ((List.pairwise_append.mp sorted).2.2 _ pre v.old (by simp)).le
  · simp_all

theorem absent_left_target (missing : v.leftEnd = none) :
    ∀ q ∈ upperVertices S, v.old.1 ≤ q.1 := by
  intro q hq
  have eq : v.oldList = v.old :: (v.rightEnd.toList ++ v.suffixPart) := by
    simp [SpliceView.oldList,missing,h.left missing]
  have sorted := h.before.increasing
  have mem := (h.before.vertices _).mpr hq
  rw [eq] at sorted mem
  rcases List.mem_cons.mp mem with eq | post
  · simp_all
  · exact ((List.pairwise_cons.mp sorted).1 _ post).le

theorem old_left_survives {t : Point} (target : v.leftEnd = some t) : t ∈ S' := by
  apply (h.after.inputs _).mp
  simp [SpliceView.newList,target]

theorem old_right_survives {t : Point} (target : v.rightEnd = some t) : t ∈ S' := by
  apply (h.after.inputs _).mp
  simp [SpliceView.newList,target]

end SpliceView.Valid

/-- A deleted input is an old published union vertex. A nontrivial
bypass source strictly below the old bridge therefore survives on the
edited chain, including when its contact was the deleted endpoint. -/
theorem interior_source_survives {S S' T : Finset Point} {v : SpliceView} (h : v.Valid S S')
    (visible : v.old ∈ upperVertices (S ∪ T : Finset Point)) {l r q : Point}
    (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) l r) (source : q ∈ S)
    (between : q.1 ∈ Ioo l.1 r.1) : q ∈ S' := by
  apply h.keeps_input source
  rintro rfl
  exact between.2.not_ge (edge.2.2.2 _ visible between.1)

/-- If an outside input survives strictly under a bridge whose right
contact was removed, its facing predecessor exists. The rule produces
the directed entry, up to the source and target boundary records. -/
theorem deleted_right_covered {S T T' : Finset Point} {v : SpliceView} (h : v.Valid T T') {l a b p : Point}
    (ev : BridgeEvent S T l v.old a b) (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) l v.old)
    (ls : l ∈ S) (oldT : v.old ∈ T) (pv : p ∈ upperVertices T)
    (outside : p ∉ upperClosure S) (span : p.1 ∈ Ioo l.1 v.old.1) :
    ∃ t ∈ T', v.leftEnd=some t ∧
      (p=b ∨ p=t ∨ (RemoveBridges.pairEntry S T v (l,v.old) (a,b) true = some (b,t) ∧
        p.1 ∈ Ioo b.1 t.1)) := by
  cases ht : v.leftEnd with
  | none => exact (span.2.not_ge (h.absent_left_target ht p pv)).elim
  | some t =>
    refine ⟨t,h.old_left_survives ht,rfl,?_⟩
    by_cases src : p=b
    · exact .inl src
    by_cases target : p=t
    · exact .inr (.inl target)
    · exact .inr (.inr (RemoveBridges.deleted_right_entry h ev edge ls oldT ht pv outside span src target))

theorem deleted_left_covered {S T S' : Finset Point} {v : SpliceView} (h : v.Valid S S') {r a b p : Point}
    (ev : BridgeEvent S T v.old r a b) (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) v.old r)
    (oldS : v.old ∈ S) (rt : r ∈ T) (pv : p ∈ upperVertices S)
    (outside : p ∉ upperClosure T) (span : p.1 ∈ Ioo v.old.1 r.1) :
    ∃ t ∈ S', v.rightEnd=some t ∧
      (p=a ∨ p=t ∨ (RemoveBridges.pairEntry S T v (v.old,r) (a,b) false = some (a,t) ∧
        p.1 ∈ Ioo t.1 a.1)) := by
  cases ht : v.rightEnd with
  | none => exact (span.1.not_ge (h.absent_right_target ht p pv)).elim
  | some t =>
    refine ⟨t,h.old_right_survives ht,rfl,?_⟩
    by_cases src : p=a
    · exact .inl src
    by_cases target : p=t
    · exact .inr (.inl target)
    · exact .inr (.inr (RemoveBridges.deleted_left_entry h ev edge oldS rt ht pv outside span src target))

end DCH.Merger
