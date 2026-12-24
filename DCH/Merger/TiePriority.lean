module

public import DCH.Merger.TieCut
import Mathlib.Tactic

/-! Only exposed left records can carry the low bit. If the visible copy is on the other input, a right edit first lowers its left twin. After removal that twin again represents the public coordinate. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


variable {U B E : Finset Mark} {a b c l r : Mark} {u v : ℝ}
  {p q : Point} {R : Finset Point}

variable {H K : Finset Point} {I J : Inputs} {d : Bool} {L : List Point}
  {C : Coding R}

structure Flags (I : Inputs) (H : Finset Point) : Prop where
  active : ∀p∈H,p∈I.left ∧ p∈I.visible ∧ p∉I.right

def prepare (I : Inputs) (H : Finset Point) (d : Bool) (p : Point) :=
  if leader I H p=d then H else insert p H

def retire (K : Finset Point) (d : Bool) (p : Point) := if d then K else K.erase p

theorem Flags.empty (I : Inputs) : Flags I ∅ :=
  ⟨fun _ m => absurd m (Finset.notMem_empty _)⟩

theorem Flags.hidden (ok : Flags I H) (m : p∈I.side d) (diff : leader I H p≠d) :
    d=true ∧ leader I H p=false ∧ p∈I.left ∧ p∈I.right ∧ p∉H := by
  have no : p∈H → p∉I.right := fun h => (ok.active p h).2.2
  cases d <;> simp only [Inputs.side,leader,Bool.false_eq_true,↓reduceIte,
    decide_eq_false_iff_not] at * <;> grind

theorem Flags.target (ok : Flags I H) (m : p∈I.side d) :
    leader I (prepare I H d p) p=d := by
  by_cases eq : leader I H p=d
  · rwa [prepare,ite_eq_left eq]
  obtain ⟨rfl,_,_,right,_⟩ := ok.hidden m eq
  rw [prepare,ite_eq_right eq]
  simp [leader,right]

theorem prepare_other (ne : q≠p) : q∈prepare I H d p ↔ q∈H := by
  unfold prepare
  split <;> simp [ne]

theorem retire_other (ne : q≠p) : q∈retire K d p ↔ q∈K := by
  unfold retire
  split <;> simp [ne]

theorem Flags.in_left (ok : Flags I H) (m : p∈I.side d) :
    ∀q∈prepare I H d p,q∈I.left := by
  intro q mq
  unfold prepare at mq
  split at mq
  · exact (ok.active _ mq).1
  · rename_i diff
    rcases Finset.mem_insert.mp mq with rfl|mq
    · exact (ok.hidden m diff).2.2.1
    · exact (ok.active _ mq).1

theorem Flags.after (ok : Flags I H) (valid : I.Legal) (edit : LegalReplace I d p L)
    (gone : p∉L) :
    Flags (I.replace d p L) (retire (prepare I H d p) d p) := by
  constructor
  intro q mq
  by_cases same : q=p
  · subst q
    cases d
    · simp [retire] at mq
    · have live : p∈I.left := ok.in_left edit.present _ mq
      have left : p∈(I.replace true p L).left := live
      have kept := edit.retained_coordinate (side_in (d:=false) (I:=I.replace true p L) left)
      exact ⟨left,kept.2.1.symm ▸ edit.exposed,erased valid edit gone⟩
  · rw [retire_other same,prepare_other same] at mq
    obtain ⟨left,shown,right⟩ := ok.active q mq
    exact ⟨(holds edit shown same false).mpr left,edit.survivors shown same,
      fun h => right ((holds edit shown same true).mp h)⟩

end DCH.Merger.Tie
