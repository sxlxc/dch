module

public import DCH.Merger.Machine.ScanEmission
import Mathlib.Tactic

/-! A successful protected-search round can retain the actual record it just tested, including its handle. No second search for a splitter rank is necessary. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
open OracleArray ProtectedSearch Cslib.Algorithms.Lean
open scoped Classical
variable {n : ℕ} {c : ProtectedColoring n} {α : Type} {i : ℕ}

def atProbe (bits : Bits) (row : ℕ → α) (j : ℕ) : Option α :=
  if bits j=(false,false) then some (row j)
  else if bits (j+1)=(false,false) then some (row (j+1))
  else none

def probed (bits : Bits) (row : ℕ → α) : State c → Option α
  | .grow lo hi stride .. =>
    let j := min hi (lo+stride-1)
    if probe bits j=.right then
      atProbe bits row (max (j+1) (hi+1-stride))
    else atProbe bits row j
  | .narrow lo hi .. => atProbe bits row (lo+(hi-lo)/2)

theorem probe_retains {bits : Bits} {j : ℕ} (observed : probe bits j=.found i) (row : ℕ → α) :
    atProbe bits row j=some (row i) := by
  unfold probe at observed
  dsimp only at observed
  unfold atProbe
  split_ifs at * <;> cases observed <;> rfl

def retained (s : State c) (f : Oracle c) (row : ℕ → α) : OracleArray.State.Step s → Prop
  | .found i .. => probed f.read row s=some (row i)
  | _ => True

theorem step_retains (s : State c) (f : Oracle c) (row : ℕ → α) :
    retained s f row (OracleArray.State.step f s) := by
  cases s with
  | grow =>
    unfold OracleArray.State.step
    simp only
    split
    · rename_i i h
      rw [retained,probed,h,ite_eq_right (by simp)]
      exact probe_retains h row
    · trivial
    · trivial
    · split
      · rename_i i h
        rw [retained,probed,ite_eq_left (by assumption)]
        exact probe_retains h row
      all_goals trivial
  | narrow lo hi k d ok rem width budget =>
    have test := f.test ok (Nat.le_add_right lo ((hi-lo)/2)) (by have := ok.ordered; omega)
    unfold OracleArray.State.step
    simp only
    split
    · rename_i i h
      rw [retained,probed]
      exact probe_retains h row
    · trivial
    all_goals
      rename_i h
      rw [h] at test
      cases d with
      | succ => trivial
      | zero => rw [pow_zero] at width; have := test.1;omega

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
