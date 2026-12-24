module

public import DCH.Splitter.ProbeDigits
import Mathlib.Tactic

/-! The scalar replay always narrows a valid interval. Once it enters a bisection it never returns to expansion, even across the switch of color tests. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Replay

def Legal (c : ProtectedColoring n) : Cursor → Prop
  | .grow lo hi z => Valid c lo hi ∧ 0<z
  | .narrow lo hi => Valid c lo hi

theorem Legal.shrink {s : Cursor} (h : Legal c s) (hm : c.Shrinks d) :
    Legal d s := by
  cases s with
  | grow => exact ⟨h.1.shrinks hm,h.2⟩
  | narrow => exact Valid.shrinks h hm

theorem Legal.next {s t : Cursor} (h : Legal c s) (move : step c.inspect s=.next t) :
    Legal c t := by
  cases s with
  | narrow lo hi =>
    rw [Legal] at h
    have chk := probe_spec h (j:=lo+(hi-lo)/2) (by omega) (by have := h.ordered;omega)
    rw [step] at move
    split at move <;> rename_i e <;> first | contradiction | rw [e] at chk;cases move;exact chk.2
  | grow lo hi z =>
    obtain ⟨v,pos⟩ := h
    let j := min hi (lo+z-1)
    have chk := probe_spec v (j:=j) (by unfold j;have := v.ordered;omega) (min_le_left ..)
    rw [step] at move
    split at move
    · contradiction
    · contradiction
    · rename_i e
      change probe c.inspect j=.left at e
      rw [e] at chk
      cases move
      exact chk.2
    · rename_i e
      change probe c.inspect j=.right at e
      rw [e] at chk
      let b := max (j+1) (hi+1-z)
      have chk' := probe_spec chk.2 (j:=b) (le_max_left ..) (by unfold b;have := chk.1;omega)
      dsimp only at move
      split at move
      · contradiction
      · contradiction
      · rename_i g
        change probe c.inspect b=.left at g
        rw [g] at chk'
        cases move
        exact ⟨chk'.2,by omega⟩
      · rename_i g
        change probe c.inspect b=.right at g
        rw [g] at chk'
        cases move
        exact chk'.2

def Stack (s : Cursor) (flags : Option (List ℕ)) :=
  match s,flags with
  | _,none => True
  | .narrow lo hi,some xs => Fits (hi-lo+1) xs
  | .grow ..,some _ => False

theorem midpoint_next {lo hi : ℕ} {q : ℕ} {tail : List ℕ} {r : Cursor}
    (ready : Fits (hi-lo+1) (q::tail)) (legal : Legal c (.narrow lo hi))
    (move : step c.inspect (.narrow lo hi)=.next r) :
    Stack r (some tail) := by
  rw [Legal] at legal
  obtain ⟨_,_,eq,_,left,right⟩ := midpoint legal.ordered ready
  cases eq
  have valid := Legal.next (s:=.narrow lo hi) legal move
  rw [step] at move
  split at move
  · contradiction
  · contradiction
  · cases move
    rw [Legal] at valid
    rw [Stack,show lo+(hi-lo)/2-1-lo+1=(hi-lo)/2 by
      have chk := probe_spec legal (j:=lo+(hi-lo)/2) (by omega) (by have := legal.ordered;omega)
      rw [show probe c.inspect (lo+(hi-lo)/2)=.left by assumption] at chk
      have := chk.1;omega]
    exact left
  · cases move
    rw [Legal] at valid
    rw [Stack,show hi-(lo+(hi-lo)/2+1)+1=hi-lo-(hi-lo)/2 by
      have := valid.ordered;omega]
    exact right

end Replay
end DCH.OracleArray.ProbeTree
