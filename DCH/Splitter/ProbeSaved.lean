module

public import DCH.Splitter.ProbeDeterministic
import Mathlib.Tactic

/-! A constant-size description of the last two-color test suffices to restart a closed search for deterministic tie resolution. The recorded bracket is a proof invariant, and is reconstructed only if an uncolored point is found. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Replay

variable {sl : Slice α} {old col : ProtectedColoring sl.size} {st : State old}

structure Saved (st : State old) where
  test : α → Bool × Bool
  realizes : sl.Realizes test old
  history : ValidHistory st

def fresh (sl : Slice α) : Saved (sl:=sl) sl.close :=
  ⟨fun _ => (true,true),by
    intro i hi
    simp [ProtectedColoring.inspect,Slice.all,hi],initial⟩

variable {hm : old.Shrinks col} {test : α → Bool × Bool} {bits : sl.Realizes test col}

theorem reply_pause {next : State col} {cover : ∀i,¬col.Uncolored i}
    (obs : (sl.query st hm test bits).1=.pause next cover) :
    ((st.shrink hm).query (sl.oracle test col bits)).reply=.pause next cover := by
  unfold Slice.query at obs
  dsimp only at obs
  cases e : ((st.shrink hm).query (sl.oracle test col bits)).reply with
  | split i free => rw [e] at obs;contradiction
  | pause later cov =>
    rw [e] at obs
    obtain rfl := Slice.Answer.pause.inj obs
    rfl

theorem reply_split {i : ℕ} {free : col.Uncolored i}
    (obs : (sl.query st hm test bits).1=.cut i free) :
    ((st.shrink hm).query (sl.oracle test col bits)).reply=.split i free := by
  unfold Slice.query at obs
  dsimp only at obs
  cases e : ((st.shrink hm).query (sl.oracle test col bits)).reply with
  | pause later cov => rw [e] at obs;contradiction
  | split j hit =>
    rw [e] at obs
    obtain rfl := Slice.Answer.cut.inj obs
    rfl

def Saved.update (z : Saved (sl:=sl) st) {next : State col} {cover : ∀i,¬col.Uncolored i}
    (obs : (sl.query st hm test bits).1=.pause next cover) : Saved (sl:=sl) next :=
  ⟨test,bits,z.history.saved hm _ (reply_pause obs)⟩

end Replay
end DCH.OracleArray.ProbeTree
