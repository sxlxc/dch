module

public import DCH.Merger.BridgeCredit
import Mathlib.Tactic

/-! # Directional protection in the admissible-window bridge walk

The first test at a forward bypass source jumps to its admissible target.
After an overshoot, a return visit in its strict interior lies on the far
side of the true contact. The reverse orientation uses the same window
update with the inequalities reversed.
-/

@[expose] public section
namespace DCH.Merger

/-- A directed bypass on one of the search chains. The spacing conditions
refer to the other jumps recorded on that same chain. -/
structure DirectedBypass (jump : ℕ → Bool → Option ℕ) where
  start : ℕ
  stop : ℕ
  forward : Bool
  length_pos : if forward then start < stop else stop < start
  source : jump start forward = some stop
  approach : ∀ i z, (if forward then i < start else start < i) →
    jump i forward = some z → (if forward then z ≤ start else start ≤ z)
  return_target : ∀ i z, jump i (!forward) = some z →
    (if forward then z ≤ start ∨ stop ≤ z else z ≤ stop ∨ start ≤ z)

namespace DirectedBypass
variable {jump : ℕ → Bool → Option ℕ}

def Protected (b : DirectedBypass jump) (w : Window) (goal : ℕ) : Prop :=
  if b.forward then
    w.hi ≤ b.start ∨ (w.atIndex ≤ b.start ∧ b.stop < w.hi) ∨
      (b.start < w.lo ∧ b.start < goal ∧ (b.stop ≤ w.atIndex ∨ goal ≤ w.atIndex))
  else
    b.start ≤ w.lo ∨ (b.start ≤ w.atIndex ∧ w.lo ≤ b.stop) ∨
      (w.hi ≤ b.start ∧ goal < b.start ∧ (w.atIndex ≤ b.stop ∨ w.atIndex ≤ goal))

theorem protected_move (b : DirectedBypass jump) {w : Window} {goal : ℕ}
    (h : b.Protected w goal) (current : w.Inside w.atIndex) (contact : w.Inside goal)
    (dir : Bool) (towards : if dir then w.atIndex < goal else goal < w.atIndex) :
    b.Protected (w.move dir (jump w.atIndex dir)) goal := by
  rcases b with ⟨s,t,f,lt,link,approach,returns⟩
  rcases w with ⟨lo,i,hi⟩
  cases f <;> cases dir
  all_goals simp [Protected,Window.Inside,Window.move] at *
  · cases he : jump i false with
    | none => grind
    | some j =>
      have follow := approach i j
      dsimp only
      split_ifs <;> grind
  · cases he : jump i true with
    | none => grind
    | some j =>
      have avoid := returns i j he
      dsimp only
      split_ifs <;> grind
  · cases he : jump i false with
    | none => grind
    | some j =>
      have avoid := returns i j he
      dsimp only
      split_ifs <;> grind
  · cases he : jump i true with
    | none => grind
    | some j =>
      have follow := approach i j
      dsimp only
      split_ifs <;> grind

/-- The true contact lies on or before any visited protected input on a
forward overshoot, and on or after it on a reverse overshoot. -/
theorem inside_after_contact (b : DirectedBypass jump) {w : Window} {goal : ℕ} (h : b.Protected w goal)
    (current : w.Inside w.atIndex) (inside : if b.forward then b.start < w.atIndex ∧ w.atIndex < b.stop
      else b.stop < w.atIndex ∧ w.atIndex < b.start) :
    if b.forward then b.start < goal ∧ goal ≤ w.atIndex else w.atIndex ≤ goal ∧ goal < b.start := by
  cases e : b.forward <;> simp_all [Protected,Window.Inside] <;> omega

/-- Carry a one-chain window invariant through the joint search while the
other endpoint moves independently. -/
theorem search_departures_invariant {U V : Finset Point} (A : SearchChain U) (B : SearchChain V)
    {z : ℝ} (left : ∀ x ∈ U, x.1 < z) (right : ∀ x ∈ V, z < x.1)
    (jumps : Bypasses) (axis : Bool)
    {gi gj : ℕ} {t : ℝ} (goal : BridgeContacts U V (A.node gi).point (B.node gj).point t)
    {fuel : ℕ} {st : SearchPosition} (valid : st.Valid A.length B.length gi gj)
    (inv : Window → Prop) (prop : ℕ → Prop)
    (initial : inv (if axis then st.right else st.left))
    (advance : ∀ w, inv w → w.Inside w.atIndex → w.Inside (if axis then gj else gi) →
      ∀ d : Bool, (if d then w.atIndex < (if axis then gj else gi) else (if axis then gj else gi) < w.atIndex) →
      inv (w.move d (jumps axis w.atIndex d)) ∧ prop w.atIndex)
    {result : SearchResult} (run : bridgeLoop A B z jumps fuel st = some result) :
    ∀ i, (axis,i) ∈ result.departures → prop i := by
  induction fuel generalizing st result with
  | zero => simp [bridgeLoop] at run
  | succ fuel ih =>
    rw [bridgeLoop] at run
    cases step : (direction (A.node st.left.atIndex) (B.node st.right.atIndex) z).step with
    | none =>
      rw [step] at run
      obtain rfl := Option.some.inj run
      simp
    | some d =>
      obtain ⟨side,forward⟩ := d
      rw [step] at run
      cases rest : bridgeLoop A B z jumps fuel (st.move side forward jumps) with
      | none => simp [rest] at run
      | some rr =>
        simp only [rest] at run
        change some ⟨rr.final,st.source side :: rr.departures,rr.tests+1⟩ = some result at run
        replace run := Option.some.inj run
        subst result
        have dir := search_step_towards A B left right goal valid step
        have nv := (st.move_spec valid side forward jumps dir).1
        have protect : inv (if axis then (st.move side forward jumps).right else (st.move side forward jumps).left) := by
          cases axis <;> cases side
          · exact (advance _ initial valid.1 valid.2.1 forward dir).1
          · exact initial
          · exact initial
          · exact (advance _ initial valid.2.2.2.1 valid.2.2.2.2.1 forward dir).1
        intro i mem
        rcases List.mem_cons.mp mem with eq | tail
        · cases axis <;> cases side <;> simp [SearchPosition.source] at eq <;> subst i
          · exact (advance _ initial valid.1 valid.2.1 forward dir).2
          · exact (advance _ initial valid.2.2.2.1 valid.2.2.2.2.1 forward dir).2
        · exact ih nv protect rest _ tail

/-- Departures in the actual directional bridge loop obey the return-walk
bound for either search chain and either bypass orientation. -/
theorem departures_after_contact {U V : Finset Point} (A : SearchChain U) (B : SearchChain V)
    {z : ℝ} (left : ∀ x ∈ U, x.1 < z) (right : ∀ x ∈ V, z < x.1)
    (jumps : Bypasses) (axis : Bool) (b : DirectedBypass (jumps axis))
    {gi gj : ℕ} {t : ℝ} (goal : BridgeContacts U V (A.node gi).point (B.node gj).point t)
    {fuel : ℕ} {st : SearchPosition} (valid : st.Valid A.length B.length gi gj)
    (initial : b.Protected (if axis then st.right else st.left) (if axis then gj else gi))
    {result : SearchResult} (run : bridgeLoop A B z jumps fuel st = some result) :
    ∀ i, (axis,i) ∈ result.departures →
      (if b.forward then b.start < i ∧ i < b.stop else b.stop < i ∧ i < b.start) →
      (if b.forward then b.start < (if axis then gj else gi) ∧ (if axis then gj else gi) < i
        else i < (if axis then gj else gi) ∧ (if axis then gj else gi) < b.start) := by
  let g := if axis then gj else gi
  refine search_departures_invariant A B left right jumps axis goal valid (fun w => b.Protected w g)
    (fun i => (if b.forward then b.start < i ∧ i < b.stop else b.stop < i ∧ i < b.start) →
      (if b.forward then b.start < g ∧ g < i else i < g ∧ g < b.start)) initial ?_ run
  intro w inv cur gt dir towards
  change (if dir then w.atIndex < g else g < w.atIndex) at towards
  refine ⟨b.protected_move inv cur gt dir towards,?_⟩
  intro within
  have weak := b.inside_after_contact inv cur within
  cases f : b.forward <;> cases dir <;> simp_all <;> omega

end DirectedBypass
end DCH.Merger
