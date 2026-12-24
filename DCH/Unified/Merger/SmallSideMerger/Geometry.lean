module

public import DCH.Unified.Merger.CertRefine
public import DCH.Merger.Machine.SoloGeometry
public import DCH.Merger.Hidden
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)
open scoped Classical


def SmallSide (I : Inputs) : Prop := I.left.length ≤ 1 ∨ I.right.length ≤ 1

def C_sm : ℕ := 512

variable {I : Inputs} {side : Bool} {p : Point} {L : List Point}

theorem short_after (edit : LegalReplace I side p L) (small : (I.side side).length ≤ 1) :
    (I.replace side p L).side side = L ∧ L.length ≤ 1 ∧
      ∀ q ∈ L, q.1 = p.1 ∧ q.2 ≤ p.2 := by
  obtain ⟨xs,ys,h⟩ := List.append_of_mem edit.present
  rw [h,List.length_append,List.length_cons] at small
  have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
  have hy : ys = [] := List.length_eq_zero_iff.mp (by omega)
  have one : I.side side = [p] := by simpa [hx,hy] using h
  exact ⟨by rw [Solo.side_after,one,splice_singleton],edit.singleton_retains_column one⟩

theorem SmallSide.replace (small : SmallSide I) (edit : LegalReplace I side p L) :
    SmallSide (I.replace side p L) := by
  have keep (h : (I.side side).length ≤ 1) :
      ((I.replace side p L).side side).length ≤ 1 := by
    obtain ⟨e,l,_⟩ := short_after edit h
    rwa [e]
  cases side
  · exact small.imp_left keep
  exact small.imp_right keep

theorem size_after (edit : LegalReplace I side p L) :
    let J := I.replace side p L
    J.left.length + J.right.length + 1 = I.left.length + I.right.length + L.length := by
  have len : ∀ xs, p ∈ xs → (splice p L xs).length + 1 = xs.length + L.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro m
      by_cases e : x = p
      · simp [splice,e]; omega
      have := ih ((List.mem_cons.mp m).resolve_left (Ne.symm e))
      simp only [splice,e,ite_false,List.length_cons]
      omega
  have := len _ edit.present
  cases side <;> simp [Inputs.replace,Inputs.write,Inputs.side] at this ⊢ <;> omega

theorem visible_bound (I : Inputs) : I.visible.length ≤ I.left.length + I.right.length := by
  have sub : I.visible.toFinset ⊆ I.points := fun _ m => Tie.visible_point (List.mem_toFinset.mp m)
  rw [← List.toFinset_card_of_nodup (Tie.Book.nodup I)]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))

end DCH.Unified.Merger.SmallSideMerger
