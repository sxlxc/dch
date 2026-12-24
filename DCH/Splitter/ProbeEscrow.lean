module

public import DCH.Splitter.ProbeProgress
import Mathlib.Tactic

/-! A supplementary potential for the represented suspended search. Its input and output vanish on fresh windows. Every actual invocation is funded by the same recorded rounds, independently of the size of the backing index. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Interval
open FingerTree
variable {ι : Type} {t : Links ι ℕ} {L : Layout t}


variable {w : Span L} {col later : ProtectedColoring w.size} {prev now : Bits}
  {st : State col} {i : ℕ}

def HeldCredit (s : Closed w col) (st : State col) := 6000*st.moves-s.position.moves

@[simp] theorem fresh_zero (e : Ends w) :
    HeldCredit (close e) (State.start (Slice.all w.size))=0 := rfl

theorem split_progress (keys : Ranked L) (s : Closed w col) (hm : col.Shrinks later)
    (before : ∀j,prev j=(w.pad col).inspect j)
    (after : ∀j,now j=(w.pad later).inspect j)
    (held : Replay.ValidHistory st) (f : Oracle later) {hit : later.Uncolored i}
    (obs : ((st.shrink hm).query f).reply=.split i hit) :
    ∃leaf k,select s hm prev now=(.split leaf,k) ∧
      L.height leaf=0 ∧ L.start leaf=w.base+i-1 ∧
      k≤HeldCredit s st+6000*((st.shrink hm).query f).rounds := by
  obtain ⟨leaf,k,run,height,rank,bound⟩ := on_split keys s hm before after held f obs
  obtain ⟨positive,lim⟩ := Replay.rank_limit held hm f obs
  exact ⟨leaf,k,run,height,rank,by unfold HeldCredit;omega⟩

theorem pause_progress (s : Closed w col) (hm : col.Shrinks later)
    (prev now : Bits) (held : Replay.ValidHistory st) (f : Oracle later)
    {next : State later} {cover : ∀j,¬later.Uncolored j}
    (obs : ((st.shrink hm).query f).reply=.pause next cover) :
    ∃saved k,select s hm prev now=(.pause saved,k) ∧
      k+HeldCredit saved next≤HeldCredit s st+6000*((st.shrink hm).query f).rounds := by
  obtain ⟨more,k,run,bound⟩ := on_pause s hm prev now cover
  have history := held.saved hm f obs
  have peak := old_peak history more.position
  have moves := more.position.moves_peak
  have oldE := s.energy_add
  have newE := more.energy_add
  have cost := ((st.shrink hm).query f).account
  have pos : 0<((st.shrink hm).query f).rounds := by
    rw [State.query];split <;> dsimp only <;> omega
  rw [obs] at cost
  simp only [State.shrink_moves] at cost
  exact ⟨more,k,run,by unfold HeldCredit;omega⟩

end Interval
end DCH.OracleArray.ProbeTree
