module

public import DCH.Splitter.ProbeDynamicInvoke
import Mathlib.Tactic

/-! Control the actual joined pivot, including the branch where the saved bracket is wider than a remaining wing. This bound concerns the deterministic reply, which need not lie in the fresh block in that branch. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

open Replay
variable {n a b k i : ℕ} {s u : Cursor} {c : ProtectedColoring n}

def Local (n a b : ℕ) : Cursor → Prop
  | .grow .. => min a (n-b)<b-a
  | .narrow l r =>
    if b-a≤min a (n-b) then a≤l ∧ r≤b
    else r≤4*(b-a) ∨ n≤l+4*(b-a)

def Reach (n a b i : ℕ) :=
  if b-a≤min a (n-b) then a ≤ i ∧ i≤b+1
  else min i (n+1-i)≤4*(b-a)+1

theorem begun (guard : Valid c a b) : Local n a b (atPos (activateBracket guard)) := by
  unfold activateBracket
  dsimp only
  split <;> rename_i e <;> simp only [State.start,atPos,Local] <;> first | omega | split_ifs; omega

theorem moved (old : Local n a b s) (was : valid n a b s) (ok : Legal c s)
    (move : Replay.step c.inspect s=.next u) : Local n a b u := by
  cases s with
  | narrow l r =>
    have ord : l≤r := Valid.ordered ok
    rw [Local] at old
    rw [Replay.step] at move
    split at move <;> first
      | contradiction
      | cases move;rw [Local];split_ifs at * <;> omega
  | grow l r z =>
    rw [valid] at was
    rw [Local] at old
    rw [Replay.step] at move
    split at move
    · contradiction
    · contradiction
    · cases move;rw [Local];first | omega | split_ifs <;> omega
    dsimp only at move
    split at move <;> first
      | contradiction
      | cases move;rw [Local];first | omega | split_ifs <;> omega

theorem found_near (old : Local n a b s) (was : valid n a b s) (ok : Legal c s)
    (move : Replay.step c.inspect s=.found i) : Reach n a b i := by
  have seen (j : ℕ) (eq : probe c.inspect j=.found i) : i=j ∨ i=j+1 := by
    rw [probe] at eq
    split_ifs at eq <;> cases eq <;> omega
  unfold Reach
  cases s with
  | narrow l r =>
    have ord : l≤r := Valid.ordered ok
    rw [Local] at old
    rw [Replay.step] at move
    split at move <;> rename_i e <;> first
      | contradiction
      | cases move;have := seen _ e;split_ifs at * <;> omega
  | grow l r z =>
    rw [valid] at was
    rw [Local] at old
    rw [Replay.step] at move
    split at move
    · rename_i e;cases move;have := seen _ e;split_ifs <;> omega
    · contradiction
    · contradiction
    dsimp only at move
    split at move <;> rename_i e <;> first
      | contradiction
      | cases move;have := seen _ e;split_ifs <;> omega

theorem along (guard : Valid c a b) (old : Local n a b s) (was : valid n a b s)
    (ok : Legal c s) (path : Route c.inspect s u k) :
    Local n a b u ∧ valid n a b u ∧ Legal c u := by
  induction path with
  | initial => exact ⟨old,was,ok⟩
  | @next u v j _ move ih =>
    obtain ⟨pos,good,safe⟩ := ih
    have br : Valid c (fringe u).1 (fringe u).2 := by
      cases u with
      | grow => exact safe.1
      | narrow => exact safe
    exact ⟨moved pos good safe move,(Junction.advance guard good br move).1,safe.next move⟩

theorem actual (guard : Valid c a b) (st : State c) (old : Local n a b (atPos st))
    (was : valid n a b (atPos st)) (f : Oracle c) :
    match (st.query f).reply with
    | .split i _ => Reach n a b i
    | .pause next _ => Local n a b (atPos next) ∧ valid n a b (atPos next) := by
  have ok : Legal c (atPos st) := by
    have h := bracket st
    have g := positive st
    cases eq : atPos st with
    | grow => rw [eq] at h;exact ⟨h,g _ _ _ eq⟩
    | narrow => rw [eq] at h;exact h
  have route := path st f
  cases e : (st.query f).reply with
  | split i hit =>
    rw [e,EndsAt] at route
    obtain ⟨_,_,trail,done_,_⟩ := route
    obtain ⟨l,r,safe⟩ := along guard old was ok trail
    exact found_near l r safe done_
  | pause next cover =>
    rw [e,EndsAt] at route
    obtain ⟨_,trail,_⟩ := route
    obtain ⟨l,r,_⟩ := along guard old was ok trail
    exact ⟨l,r⟩

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
