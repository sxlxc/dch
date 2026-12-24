module

public import DCH.Splitter.ProbeReconstruct
import Mathlib.Tactic

/-! The level-linked search can stop at a different selectable row. Bound its work by the ordinal chosen by the recorded algorithm, including searches resumed after overlapping colors. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Interval
open FingerTree
variable {ι : Type} {t : Links ι ℕ} {L : Layout t}


variable {w : Span L} {u v : ProtectedColoring L.n} {i : ℕ}

def Position.peak : Position w u → ℕ
  | .up q _ => q.depth
  | .down d .. => d

theorem Position.shrink_peak (s : Position w u) (h : u.Shrinks v) :
    (s.shrink h).peak=s.peak := by cases s <;> rfl

theorem Position.moves_peak (s : Position w u) : s.moves≤2*s.peak+1 := by
  cases s <;> simp only [moves,peak] <;> omega

def Progress {s : Position w u} (i : ℕ) : Move s → Prop
  | .next z .. => z.peak≤max s.peak (allowance w i)
  | _ => True

theorem progress (s : Position w u) (hit : u.Uncolored i) : Progress i (step s) := by
  cases s with
  | up q hb =>
    rw [step]
    split
    · trivial
    · trivial
    · exact le_max_left ..
    · rename_i r _
      obtain ⟨lo,hi⟩ := r.guards
      exact (r.pay i (lo.trans hit.1.le) ((hit.2.trans hi).trans (Nat.le_succ _))).trans
        (le_max_right ..)
  | down =>
    rw [step]
    split
    · trivial
    · trivial
    · exact le_max_left ..

theorem successful_rounds (s : Position w u) (hit : u.Uncolored i) :
    s.moves+(run s).rounds≤2*max s.peak (allowance w i)+2 := by
  have stage := progress s hit
  rw [run]
  split
  · have := s.moves_peak
    dsimp only
    omega
  · rename_i covered _
    exact (covered i hit).elim
  · rename_i z inc dec eq
    rw [eq,Progress] at stage
    have next := successful_rounds z hit
    dsimp only
    omega
termination_by s.fuel

theorem old_peak {col : ProtectedColoring w.size} {st : State col}
    (held : Replay.ValidHistory st) (s : Position w (w.pad col)) :
    s.peak≤st.moves+2 := by
  have edge := held.2.1.near.terminal held.2.2
  have ord := held.1.order
  have clip (d : ℕ) (small : d≤2^(st.moves+1)) : d.log2+1≤st.moves+2 := by
    by_cases zero : d=0
    · simp [zero]
    · have big : ¬st.moves+2≤d.log2 := by
        intro ge
        have p := (Nat.le_log2 zero).mp ge
        rw [show st.moves+2=st.moves+1+1 by omega,pow_succ] at p
        have : 0<2^(st.moves+1) := by positivity
        omega
      omega
  have lim {a b k : ℕ} (ok : Budget w a b k) (h : ProtectedSearch.Valid (w.pad col) a b) :
      k≤st.moves+2 := by
    have low : a≤w.base+col.beforeBlue.val := h.lower
    have high : w.base+col.redEnd.val≤b := h.upper
    rcases edge with left|right
    · have hh := ok (w.base+col.beforeBlue.val) low (by omega)
      unfold allowance SplitterTree.limit at hh
      exact hh.trans (clip _ (by omega))
    · have hh := ok (w.base+col.redEnd.val+1) (by omega) (by omega)
      unfold allowance SplitterTree.limit at hh
      exact hh.trans (clip _ (by omega))
  cases s with
  | up q hb => exact lim hb q.valid
  | down _ q _ hb => exact lim hb q.bracket

end Interval
end DCH.OracleArray.ProbeTree
