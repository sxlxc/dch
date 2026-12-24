module

public import DCH.Merger.BridgeSources
import Mathlib.Tactic

/-! # The first accepted bypass in an executed bridge search

Read the first admissible jump of the existing search recurrence. Every
departure before that jump is strictly between the final contacts. A
run without such a jump has this property throughout.
-/

@[expose] public section
namespace DCH.Merger
open Set

def Window.accepted (w : Window) (dir : Bool) (jump : Option ℕ) : Option ℕ := do
  let j ← jump
  if (if dir then w.atIndex < j ∧ j < w.hi else w.lo ≤ j ∧ j < w.atIndex) then some j else none

theorem Window.ordinary {w : Window} {dir : Bool} {jump : Option ℕ}
    (h : w.accepted dir jump = none) : (w.move dir jump).atIndex =
      if dir then w.atIndex+1 else w.atIndex-1 := by
  cases dir <;> cases jump <;> simp_all [accepted,move]

theorem Window.accepted_lookup {w : Window} {dir : Bool} {jump : Option ℕ} {j : ℕ}
    (h : w.accepted dir jump = some j) : jump = some j := by
  cases dir <;> cases jump <;> simp_all [accepted]

abbrev JumpKey := Bool × ℕ × ℕ

def SearchPosition.window (st : SearchPosition) (axis : Bool) : Window := if axis then st.right else st.left

noncomputable def firstJump {U V : Finset Point} (A : SearchChain U) (B : SearchChain V)
    (z : ℝ) (jumps : Bypasses) : ℕ → SearchPosition → Option JumpKey
  | 0, _ => none
  | fuel+1, st =>
    match (direction (A.node st.left.atIndex) (B.node st.right.atIndex) z).step with
    | none => none
    | some (axis,dir) =>
      let w := st.window axis
      match w.accepted dir (jumps axis w.atIndex dir) with
      | some j => some (axis,w.atIndex,j)
      | none => firstJump A B z jumps fuel (st.move axis dir jumps)

def SearchPosition.Facing (st : SearchPosition) (gi gj : ℕ) : Prop :=
  gi ≤ st.left.atIndex ∧ st.right.atIndex ≤ gj

theorem SearchPosition.ordinary_facing {st : SearchPosition} {gi gj : ℕ} (facing : st.Facing gi gj)
    (jumps : Bypasses) (side dir : Bool)
    (towards : if side then (if dir then st.right.atIndex < gj else gj < st.right.atIndex)
      else (if dir then st.left.atIndex < gi else gi < st.left.atIndex))
    (ordinary : (st.window side).accepted dir (jumps side (st.window side).atIndex dir) = none) :
    (st.move side dir jumps).Facing gi gj := by
  have eq := Window.ordinary ordinary
  cases side <;> cases dir <;> simp_all [Facing,window,move] <;> omega

def inputAt {U V : Finset Point} (A : SearchChain U) (B : SearchChain V) (k : Bool × ℕ) : Point :=
  if k.1 then (B.node k.2).point else (A.node k.2).point

theorem source_between_contacts {U V : Finset Point} (A : SearchChain U) (B : SearchChain V)
    {z : ℝ} (left : ∀ x ∈ U, x.1 < z) (right : ∀ x ∈ V, z < x.1)
    {gi gj : ℕ} {st : SearchPosition} (valid : st.Valid A.length B.length gi gj)
    (facing : st.Facing gi gj) (side dir : Bool)
    (towards : if side then (if dir then st.right.atIndex < gj else gj < st.right.atIndex)
      else (if dir then st.left.atIndex < gi else gi < st.left.atIndex)) :
    (inputAt A B (st.source side)).1 ∈ Ioo (A.node gi).point.1 (B.node gj).point.1 := by
  obtain ⟨ai,ag,an,bi,bg,bn⟩ := valid
  have ai' := ai.2.trans_le an
  have ag' := ag.2.trans_le an
  have bi' := bi.2.trans_le bn
  have bg' := bg.2.trans_le bn
  have sep (i) (ih : i < A.length) (j) (jh : j < B.length) :=
    (left _ (upperVertices_subset _ (A.valid i ih).vertex)).trans
      (right _ (upperVertices_subset _ (B.valid j jh).vertex))
  obtain ⟨fa,fb⟩ := facing
  cases side
  · exact ⟨(A.ordered gi ag' _ ai').mp (by cases dir <;> simp_all; omega),sep _ ai' _ bg'⟩
  · exact ⟨sep _ ag' _ bi',(B.ordered _ bi' gj bg').mp (by cases dir <;> simp_all; omega)⟩

/-- The first jumped-from input is in the open final span and the actual
lookup contained its target. When there is no accepted jump, the entire
departure list lies in that same open span. -/
theorem firstJump_spec {U V : Finset Point} (A : SearchChain U) (B : SearchChain V)
    {z : ℝ} (left : ∀ x ∈ U, x.1 < z) (right : ∀ x ∈ V, z < x.1)
    (jumps : Bypasses) {gi gj : ℕ} {t : ℝ}
    (goal : BridgeContacts U V (A.node gi).point (B.node gj).point t)
    {fuel : ℕ} {st : SearchPosition} (valid : st.Valid A.length B.length gi gj)
    (facing : st.Facing gi gj) {res : SearchResult} (run : bridgeLoop A B z jumps fuel st = some res) :
    match firstJump A B z jumps fuel st with
    | some (axis,i,j) => (inputAt A B (axis,i)).1 ∈ Ioo (A.node gi).point.1 (B.node gj).point.1 ∧
        ∃ dir, jumps axis i dir = some j
    | none => ∀ k ∈ res.departures, (inputAt A B k).1 ∈ Ioo (A.node gi).point.1 (B.node gj).point.1 := by
  induction fuel generalizing st res with
  | zero => simp [bridgeLoop] at run
  | succ fuel ih =>
    rw [bridgeLoop] at run
    rw [firstJump]
    cases step : (direction (A.node st.left.atIndex) (B.node st.right.atIndex) z).step with
    | none =>
      rw [step] at run
      obtain rfl := Option.some.inj run
      simp
    | some p =>
      obtain ⟨axis,dir⟩ := p
      rw [step] at run
      cases tail : bridgeLoop A B z jumps fuel (st.move axis dir jumps) with
      | none => simp [tail] at run
      | some rr =>
        simp only [tail] at run
        change some ⟨rr.final,st.source axis::rr.departures,rr.tests+1⟩ = some res at run
        obtain rfl := Option.some.inj run
        have towards := search_step_towards A B left right goal valid step
        have atSrc := source_between_contacts A B left right valid facing axis dir towards
        dsimp only
        cases accept : (st.window axis).accepted dir (jumps axis (st.window axis).atIndex dir) with
        | some j =>
          exact ⟨by cases axis <;> exact atSrc,dir,Window.accepted_lookup accept⟩
        | none =>
          have later := ih (st.move_spec valid axis dir jumps towards).1
            (st.ordinary_facing facing jumps axis dir towards accept) tail
          cases fj : firstJump A B z jumps fuel (st.move axis dir jumps) with
          | some j => simpa only [fj] using later
          | none =>
            rw [fj] at later
            intro k hk
            rcases List.mem_cons.mp hk with rfl | hm
            · exact atSrc
            · exact later _ hm

end DCH.Merger
