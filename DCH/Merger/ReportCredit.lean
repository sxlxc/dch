module

public import DCH.Merger.Report
import Mathlib.Tactic

/-! Count input occurrences and released coordinates independently of the
representation used for a merger. Both machine implementations use this bound. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical
open scoped Classical

private theorem visible_nodup (I : Inputs) : I.visible.Nodup :=
  (upperChain_increasing I.points).imp (fun h e => h.ne (congrArg Prod.fst e))

theorem SharedHandle.Creation.visible_length (I : Inputs) :
    I.visible.length ≤ I.left.length + I.right.length := by
  have sub : I.visible.toFinset ⊆ I.points :=
    fun _ p => upperVertices_subset _ (mem_upperChain.mp (List.mem_toFinset.mp p))
  have h := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (visible_nodup I)] at h
  exact h.trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))

namespace PaperReplace

theorem result_count (I : Inputs) (d : Bool) (p : Point) (L : List Point) :
    (I.replace d p L).left.length + (I.replace d p L).right.length ≤
      I.left.length + I.right.length + L.length := by
  have aux (xs : List Point) : (splice p L xs).length ≤ xs.length + L.length := by
    induction xs with
    | nil => simp [splice]
    | cons a xs ih =>
      rw [splice]
      split <;> simp only [List.length_append, List.length_cons] <;> omega
  have := aux (I.side d)
  cases d <;> simp [Inputs.replace, Inputs.side, Inputs.write] at * <;> omega

namespace Direct.Junction

variable {I : Inputs} {d : Bool} {p : Point} {L : List Point}
local notation "J" => I.replace d p L

/-- One unit of credit per input occurrence except for the occurrences
currently represented in the visible chain. -/
def concealed (I : Inputs) := I.left.length + I.right.length - I.visible.length

/-- Newly visible coordinates can be paid for by released credit,
the pivot and the incoming list. -/
theorem released (legal : LegalReplace I d p L) :
    concealed (J) + (I.report (J)).length ≤ concealed I + 1 + L.length := by
  let old := I.visible.toFinset.erase p
  let add := (I.report (J)).toFinset
  have apart : Disjoint old add := by
    refine Finset.disjoint_left.mpr ?_
    intro q h h'
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h')).2
      (List.mem_toFinset.mp (Finset.mem_erase.mp h).2)
  have contained : old ∪ add ⊆ (J).visible.toFinset := by
    intro q h
    apply List.mem_toFinset.mpr
    rcases Finset.mem_union.mp h with h | h
    · exact legal.survivors (List.mem_toFinset.mp (Finset.mem_erase.mp h).2) (Finset.mem_erase.mp h).1
    · exact (List.mem_filter.mp (List.mem_toFinset.mp h)).1
  have hd : (I.report (J)).Nodup := (visible_nodup (J)).filter _
  have keep := Finset.card_le_card contained
  rw [Finset.card_union_of_disjoint apart] at keep
  unfold old add at keep
  rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr legal.exposed),
    List.toFinset_card_of_nodup hd, List.toFinset_card_of_nodup (visible_nodup I),
    List.toFinset_card_of_nodup (visible_nodup (J))] at keep
  have a := result_count I d p L
  have b := SharedHandle.Creation.visible_length (J)
  unfold concealed
  omega

end Direct.Junction
end PaperReplace
end DCH.Merger.Physical
