module

public import DCH.Unified.Merger.PointerBridgeSearch.Bypass
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PointerBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch
open PerturbCmp (activePool decidePred polyCmpX predClock)
open scoped Classical

/-- Replace [cut, cut + removed) by a patch of length added. Only indices
in the proof change on the surviving suffix. -/
structure Patch where
  cut : ℕ
  removed : ℕ
  added : ℕ
  repairs : Finset ℕ

namespace Patch

def old (p : Patch) (i : ℕ) :=
  if i < p.cut then i else i - p.added + p.removed

def kept (p : Patch) (i : ℕ) := i < p.cut ∨ p.cut + p.added ≤ i

/-- The repair set lists surviving sources whose actual shortcut words
change, including any shortcuts into the removed interval. -/
structure Splices (p : Patch) (a : ℕ → ℕ) (C : SymSearchChain) (j : Links)
    (b : ℕ → ℕ) (D : SymSearchChain) (k : Links) : Prop where
  fits : p.cut + p.removed ≤ C.length
  length : D.length = C.length - p.removed + p.added
  same : ∀ i < D.length, p.kept i →
    b i = a (p.old i) ∧ (D.node i).point = (C.node (p.old i)).point
  links : ∀ i < D.length, p.kept i → i ∉ p.repairs → ∀ d,
    linkWord b (k i d) = linkWord a (j (p.old i) d)

def touched (p : Patch) (n : ℕ) : Finset ℕ :=
  (Finset.Ico (p.cut-1) (p.cut+p.added+1) ∪ p.repairs).filter (· < n)

theorem touched_bound (p : Patch) (n : ℕ) :
    (p.touched n).card ≤ p.added + 2 + p.repairs.card := by
  refine (Finset.card_filter_le ..).trans ((Finset.card_union_le ..).trans ?_)
  rw [Nat.card_Ico]
  omega

/-- A surviving row needs at most one adjacency edit and the explicitly
requested shortcut edits. New rows get all ten fields. -/
def writesField (p : Patch) (i : ℕ) (f : Fin 10) : Prop :=
  ¬ p.kept i ∨ (i = p.cut+p.added ∧ f = 3) ∨ (i+1 = p.cut ∧ f = 4) ∨
    (i ∈ p.repairs ∧ (f = 5 ∨ f = 6))

variable {p : Patch} {a b : ℕ → ℕ} {C D : SymSearchChain} {j k : Links}
    {i : ℕ} {h : HeapFrame.Rows 10}

theorem Splices.old_lt (sp : p.Splices a C j b D k) (hi : i < D.length) (keep : p.kept i) :
    p.old i < C.length := by
  have := sp.fits
  rw [sp.length] at hi
  unfold kept at keep
  unfold old
  split <;> omega

theorem writes_touched (hi : i < D.length) {f : Fin 10} (w : p.writesField i f) :
    i ∈ p.touched D.length := by
  simp only [touched,Finset.mem_filter,Finset.mem_union,Finset.mem_Ico]
  refine ⟨?_,hi⟩
  rcases w with w|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
  · unfold kept at w; left; omega
  · left; omega
  · left; omega
  · exact .inr e

end Patch

end DCH.Unified.Merger.PointerBridgeSearch
end
