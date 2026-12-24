module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekCheck
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseStrip
import Mathlib.Tactic

/-! A symbolic interval independent of the perturbation level. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


open CertRefine.PerturbBridge (cmp)
variable {ll rr : Option Loc} {east : Bool}

/-- Raw columns increase to the east and decrease to the west. -/
def column (east : Bool) (r : ℝ) := if east then r else -r

def thru (east : Bool) (T : Finset Point) (H : Finset Shortcut) (m y : ℝ) :=
  column east m < column east y ∧
    ∀ k ∈ H, m ∈ k.extent (upperClosure T) → y ∉ k.extent (upperClosure T)

/-- The candidate is the first locator beyond the marker and all covering
cuts, or none if this half-line meets no input vertex. -/
structure Answer (east : Bool) (τ : Params) (T : Finset Point) (H : Finset Shortcut)
    (x : ℝ) (lane : List Loc) (candidate : Option Loc) : Prop where
  present : ∀ l ∈ candidate, l ∈ lane
  first : ∀ v ∈ lane, thru east T H x (v.eval τ).1 ↔
    ∃ l ∈ candidate, column east (l.eval τ).1 ≤ column east (v.eval τ).1

def pastLeft (ll : Option Loc) (v : Loc) :=
  ∃ a ∈ ll, cmp a.point v.point ≠ .gt

def upto (rr : Option Loc) (v : Loc) :=
  ∃ b ∈ rr, cmp v.point b.point ≠ .gt

def selection (ll rr : Option Loc) (xs : List Loc) :=
  xs.filter fun v => decide (pastLeft ll v ∧ upto rr v)

theorem compare (l r : Loc) : ∀ᶠ τ in levels,
    cmp l.point r.point ≠ .gt ↔ (l.eval τ).1 ≤ (r.eval τ).1 := by
  filter_upwards [decidePred_sound polyCmpX ![l.point,r.point]] with t sign
  rw [eval_polyCmpX] at sign
  change decidePred polyCmpX ![l.point,r.point] ≠ .gt ↔ _
  rw [ne_eq,(MergerInit.signs sign).2]
  simp [Loc.eval]

def Comparisons (τ : Params) (xs : List Loc) :=
  ∀ l ∈ xs, ∀ r ∈ xs, cmp l.point r.point ≠ .gt ↔ (l.eval τ).1 ≤ (r.eval τ).1

theorem comparisons (xs : List Loc) : ∀ᶠ τ in levels, Comparisons τ xs :=
  (eventually_all_finite xs.finite_toSet).mpr fun l _ =>
    (eventually_all_finite xs.finite_toSet).mpr fun r _ => compare l r

theorem included_iff (a : Answer true τ T H gap.lo.1 xs ll)
    (b : Answer false τ T H gap.hi.1 xs rr) (cs : Comparisons τ xs)
    (m : v ∈ xs) :
    pastLeft ll v ∧ upto rr v ↔ ¬ BlockedLeft gap (v.eval τ).1 ∧ ¬ BlockedRight gap (v.eval τ).1 := by
  have L : pastLeft ll v ↔ thru true T H gap.lo.1 (v.eval τ).1 := by
    rw [a.first _ m,pastLeft]
    apply exists_congr
    intro u
    exact and_congr_right fun mu => cs u (a.present _ mu) _ m
  have R : upto rr v ↔ thru false T H gap.hi.1 (v.eval τ).1 := by
    rw [b.first _ m,upto]
    apply exists_congr
    intro u
    exact and_congr_right fun mu => by simpa [column] using cs _ m u (b.present _ mu)
  rw [L,R]
  simp [thru,column,BlockedLeft,BlockedRight,not_exists]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
