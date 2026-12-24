module

public import DCH.Merger.SiteBoundary
import Mathlib.Tactic

/-! After an inversion scan the incident open splitter is shortened by
popping at its affected end, including the provisional pivot. No record
outside the removed prefix or suffix is inspected beyond the stopping test. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open TreeSplitter

inductive TrimSide | low | high

def TrimSide.ok (side : TrimSide) (cut x : ℝ) : Prop :=
  match side with | .low => cut ≤ x | .high => x ≤ cut

def TrimSide.tip (side : TrimSide) (s : Open ℝ) : Option ℝ :=
  match side with | .low => minimum s | .high => maximum s

def TrimSide.pop (side : TrimSide) (s : Open ℝ) : Open ℝ :=
  match side with | .low => (deleteMin s).2 | .high => (deleteMax s).2

theorem tip_none (side : TrimSide) {s : Open ℝ} (empty : side.tip s = none) :
    s.items = [] := by
  cases side with
  | low => exact List.head?_eq_none_iff.mp ((minimum_spec s).symm.trans empty)
  | high => exact List.getLast?_eq_none_iff.mp ((maximum_spec s).symm.trans empty)

theorem tip_all (side : TrimSide) (cut : ℝ) {s : Open ℝ} {x} (hit : side.tip s = some x)
    (ok : side.ok cut x) : ∀ y ∈ s.items, side.ok cut y := by
  have weak : s.items.Pairwise (· ≤ ·) := s.sorted.imp (fun lt => le_of_lt lt)
  cases side with
  | low =>
    obtain ⟨L,eq⟩ := List.head?_eq_some_iff.mp ((minimum_spec s).symm.trans hit)
    rw [eq] at weak ⊢
    exact fun y hy => ok.trans (weak.rel_head_of_rel_head_head hy le_rfl)
  | high =>
    obtain ⟨L,eq⟩ := List.getLast?_eq_some_iff.mp ((maximum_spec s).symm.trans hit)
    rw [eq] at weak ⊢
    intro y hy
    apply le_trans _ ok
    simpa using weak.rel_getLast_of_rel_getLast_getLast hy le_rfl

theorem tip_pop (side : TrimSide) {s : Open ℝ} {x} (hit : side.tip s = some x) :
    (side.pop s).items.length+1 = s.items.length ∧
      (∀ y, y ∈ s.items ↔ y ∈ (side.pop s).items ∨ y = x) := by
  cases side with
  | low =>
    obtain ⟨L,eq⟩ := List.head?_eq_some_iff.mp ((minimum_spec s).symm.trans hit)
    simp only [TrimSide.pop,(deleteMin_spec s).2,eq,List.tail_cons,List.length_cons,List.mem_cons]
    grind
  | high =>
    obtain ⟨L,eq⟩ := List.getLast?_eq_some_iff.mp ((maximum_spec s).symm.trans hit)
    simp [TrimSide.pop,(deleteMax_spec s).2,eq]

open scoped Classical

def trimSplitter (side : TrimSide) (cut : ℝ) (s : Open ℝ) : Open ℝ × ℕ :=
  match h : side.tip s with
  | none => (s,1)
  | some x =>
    if side.ok cut x then (s,1) else
      let next := trimSplitter side cut (side.pop s)
      (next.1,next.2+1)
termination_by s.items.length
decreasing_by have := (tip_pop side h).1; omega

theorem trimSplitter_spec (side : TrimSide) (cut : ℝ) (s : Open ℝ) :
    let t := (trimSplitter side cut s).1
    let k := (trimSplitter side cut s).2
    k + t.items.length = s.items.length + 1 ∧
      ∀ y, y ∈ t.items ↔ y ∈ s.items ∧ side.ok cut y := by
  rw [trimSplitter]
  split
  next e =>
    simp [tip_none side e]
  next x hit =>
    split
    next good =>
      simp only
      refine ⟨by omega,fun y => ⟨fun hy => ⟨hy,tip_all side cut hit good y hy⟩,And.left⟩⟩
    next bad =>
      obtain ⟨num,mem⟩ := tip_pop side hit
      have ⟨cost,rest⟩ := trimSplitter_spec side cut (side.pop s)
      simp only
      refine ⟨by omega,fun y => ?_⟩
      rw [rest,mem]
      by_cases eq : y = x <;> grind
termination_by s.items.length
decreasing_by omega

end DCH.Merger
