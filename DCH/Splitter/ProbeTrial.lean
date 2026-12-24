module

public import DCH.Splitter.ProbeReach
import Mathlib.Tactic

/-! A bounded trial replays the last covered coloring and then the new one, using only cached scalar thresholds from the two fringes. Any completed trial returns exactly the deterministic split rank. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Replay

inductive Mode where
  | old (s : Cursor)
  | new (s : Cursor)
  | done (i : ℕ)

def Mode.position : Mode → Cursor
  | .old s | .new s => s
  | .done _ => .grow 0 0 1

def tick (prev now : Bits) : Mode → Mode
  | .old s =>
    match step prev s with
    | .pause => .new s
    | .next t => .old t
    | .found i => .done i
  | .new s =>
    match step now s with
    | .found i => .done i
    | .next t => .new t
    | .pause => .new s
  | .done i => .done i

def trial (prev now : Bits) : ℕ → Mode → Option ℕ
  | 0, .done i => some i
  | 0, _ => none
  | j+1, s => trial prev now j (tick prev now s)

theorem done (prev now : Bits) (j i : ℕ) :
    trial prev now j (.done i)=some i := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

inductive Path (prev now : Bits) : Mode → ℕ → ℕ → Prop
  | final (i) : Path prev now (.done i) 0 i
  | old {s t k i} (move : step prev s=.next t) (rest : Path prev now (.old t) k i) :
      Path prev now (.old s) (k+1) i
  | paused {s k i} (change : step prev s=.pause) (rest : Path prev now (.new s) k i) :
      Path prev now (.old s) (k+1) i
  | new {s t k i} (move : step now s=.next t) (rest : Path prev now (.new t) k i) :
      Path prev now (.new s) (k+1) i
  | hit {s i} (ok : step now s=.found i) : Path prev now (.new s) 1 i

variable {prev now guess guess' : Bits} {s t : Cursor} {k j i : ℕ}

theorem Path.prepend (p : Route prev s t j) (q : Path prev now (.old t) k i) :
    Path prev now (.old s) (j+k) i := by
  induction p generalizing k with
  | initial => rwa [Nat.zero_add]
  | next _ e ih => simpa only [Nat.succ_add,Nat.add_succ] using ih (.old e q)

theorem Path.finish (p : Route now s t j) (q : Path prev now (.new t) k i) :
    Path prev now (.new s) (j+k) i := by
  induction p generalizing k with
  | initial => rwa [Nat.zero_add]
  | next _ e ih => simpa only [Nat.succ_add,Nat.add_succ] using ih (.new e q)

def radius (k : ℕ) := 2^k+1

theorem Path.try {st : Mode} {m : ℕ}
    (p : Path prev now st k i) (near : Near n m st.position)
    (old : Agrees n (radius (m+j)) prev guess)
    (new : Agrees n (radius (m+j)) now guess') :
    trial guess guess' j st=if k≤j then some i else none := by
  induction p generalizing m j with
  | final => simp [done]
  | old e rest ih =>
    cases j with
    | zero => simp [trial]
    | succ j =>
      simp only [Mode.position] at near
      have eq := near.compare old (by unfold radius;gcongr;omega)
      rw [trial,tick,←eq,e]
      rw [show m+(j+1)=m+1+j by omega] at old new
      simpa only [Nat.succ_le_succ_iff] using ih (near.change e) old new
  | @paused s k i e rest ih =>
    cases j with
    | zero => simp [trial]
    | succ j =>
      simp only [Mode.position] at near
      have eq := near.compare old (by unfold radius;gcongr;omega)
      rw [trial,tick,←eq,e]
      rw [show m+(j+1)=m+1+j by omega] at old new
      have bigger : Near n (m+1) s := by
        cases s <;> simp only [Near,pow_succ] at near ⊢ <;> omega
      simpa only [Nat.succ_le_succ_iff] using ih bigger old new
  | new e rest ih =>
    cases j with
    | zero => simp [trial]
    | succ j =>
      simp only [Mode.position] at near
      have eq := near.compare new (by unfold radius;gcongr;omega)
      rw [trial,tick,←eq,e]
      rw [show m+(j+1)=m+1+j by omega] at old new
      simpa only [Nat.succ_le_succ_iff] using ih (near.change e) old new
  | hit e =>
    cases j with
    | zero => simp [trial]
    | succ j =>
      simp only [Mode.position] at near
      have eq := near.compare new (by unfold radius;gcongr;omega)
      rw [trial,tick,←eq,e]
      simp [done]

theorem success {st : State c} (held : ValidHistory st) (hm : c.Shrinks d)
    (f : Oracle d) {hit : d.Uncolored i}
    (obs : ((st.shrink hm).query f).reply=.split i hit) :
    ∃need,Path c.inspect d.inspect (.old (start n)) need i ∧
      need≤2*SplitterTree.limit n i+3 ∧ st.moves≤need := by
  have h := path (st.shrink hm) f
  have fee := ((st.shrink hm).query f).account
  rw [obs,EndsAt,shrink] at h
  rw [obs] at fee
  simp only [State.shrink_moves] at fee
  obtain ⟨r,m,trail,last,total⟩ := h
  exact ⟨_,Path.prepend held.2.1 (Path.paused held.2.2 (Path.finish trail (.hit last))),by omega,
    by omega⟩

end Replay
end DCH.OracleArray.ProbeTree
