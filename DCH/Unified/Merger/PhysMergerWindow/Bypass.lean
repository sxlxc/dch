module

public import DCH.Unified.Merger.PhysMergerImpl.Reciprocal
public import DCH.Unified.Merger.PhysMergerImpl.Sweep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Arc
open PointerBridgeSearch SymbolicBridgeSearch
open PhysMergerImpl.Link (Reciprocal disconnect unhook unhook_runs)

def erase (j : Links) (i : ℕ) (d : Bool) :=
  setBypass (disconnect i d j) i d none

def insert (j : Links) (i k : ℕ) :=
  setBypass (setBypass j k false (some i)) i true (some k)

def replace (j : Links) (i k : ℕ) := insert (erase (erase j i true) k false) i k

variable {j : Links} {i k n : ℕ} {d : Bool}

theorem erase_pair (pair : Reciprocal n j) (hi : i < n) : Reciprocal n (erase j i d) := by
  intro x hx b y eq
  have old : j x b = some y := by
    unfold erase disconnect at eq
    cases e : j i d <;> simp only [e,setBypass] at eq <;> split_ifs at eq <;>
      exact eq
  have back := pair x hx b y old
  have skip : ¬ (y = i ∧ (!b) = d) := by
    rintro ⟨rfl,rfl⟩
    simp [erase,disconnect,back,setBypass] at eq
  have skip' : ¬ (x = i ∧ b = d) := by
    rintro ⟨rfl,rfl⟩
    simp [erase,setBypass] at eq
  simp only [erase,setBypass,ite_eq_right skip,disconnect]
  cases e : j i d with
  | none => exact back
  | some t =>
    change (if y = t ∧ (!b) = (!d) then none else j y (!b)) = some x
    split
    · rename_i same
      have bd : b = d := by simpa using congrArg (!·) same.2
      subst d
      rw [← same.1] at e
      have other := pair i hi b y e
      exact (skip' ⟨Option.some.inj (back.symm.trans other),rfl⟩).elim
    exact back

theorem insert_pair (pair : Reciprocal n j) (l : j i true = none) (r : j k false = none) :
    Reciprocal n (insert j i k) := by
  intro x hx b y eq
  cases b
  · by_cases h : x = k
    · subst x; simp [insert,setBypass] at eq; subst y; simp [insert,setBypass]
    simp [insert,setBypass,h] at eq
    have back := pair x hx false y eq
    have ne : y ≠ i := by rintro rfl; simp [l] at back
    simpa [insert,setBypass,ne] using back
  by_cases h : x = i
  · subst x; simp [insert,setBypass] at eq; subst y; simp [insert,setBypass]
  simp [insert,setBypass,h] at eq
  have back := pair x hx true y eq
  have ne : y ≠ k := by rintro rfl; simp [r] at back
  simpa [insert,setBypass,ne] using back

theorem replace_pair (pair : Reciprocal n j) (hi : i < n) (hk : k < n) :
    Reciprocal n (replace j i k) := by
  apply insert_pair (erase_pair (erase_pair pair hi) hk)
  · generalize e : erase j i true = u
    have zero : u i true = none := by rw [← e]; simp [erase,setBypass]
    unfold erase disconnect
    cases u k false <;> simp [setBypass,zero]
  simp [erase,setBypass]

end Arc

end DCH.Unified.Merger.PhysMergerWindow
