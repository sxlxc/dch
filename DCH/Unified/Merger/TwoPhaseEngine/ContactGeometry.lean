module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactScan
public import DCH.Unified.Merger.TwoPhaseEngine.PivotTest
public import DCH.Unified.Merger.TwoPhaseEngine.ReverseAim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open Filter

def axis (east : Bool) (x : ℝ) := if east then x else -x
def col (east : Bool) (τ : Params) (a : Loc) := axis east (a.eval τ).1
def height (east : Bool) (τ : Params) (a b : Loc) (x : ℝ) :=
  edgeHeight (a.eval τ) (b.eval τ) (axis east x)

variable {a b c d : Loc} {xs ys : List Loc}

structure Signs (τ : Params) (xs ys : List Loc) : Prop where
  ends : ∀ b ∈ xs, ∀ d ∈ ys, Exact.XSign true (Exact.point b) τ d
  first : ∀ b ∈ xs, ∀ c ∈ ys, ∀ d ∈ ys, Exact.SideSign true (Exact.point b) τ c d
  second : ∀ d ∈ ys, ∀ a ∈ xs, ∀ b ∈ xs, Exact.SideSign true (Exact.point d) τ a b

theorem signs (xs ys : List Loc) : ∀ᶠ τ in levels, Signs τ xs ys := by
  filter_upwards [Wing.pivot_signs xs ys,Wing.pivot_sides xs ys,Wing.pivot_sides ys xs]
    with τ x l r using ⟨x,l,r⟩

theorem nearer (e : Bool) (sg : Exact.XSign true (Exact.point b) τ d) :
    bit e ⟨a,b,c,d⟩ none = true ↔ col e τ b ≤ col e τ d := by
  change Perturb.HasSign (decidePred polyCmpX ![b.point,d.point])
    ((b.eval τ).1 - (d.eval τ).1) at sg
  rw [bit,accepts_sign sg]
  cases e <;> simp [col,axis,sub_nonneg]

theorem determinant (gap : col east τ a < col east τ b) :
    axis east (orientReal (a.eval τ) (b.eval τ) (c.eval τ)) =
      (col east τ b - col east τ a) * ((c.eval τ).2 - height east τ a b (col east τ c)) := by
  cases east <;> simp [col,height,axis,edgeHeight,edgeSlope,orientReal] at gap ⊢
  · field_simp [(sub_neg.mpr gap).ne];ring
  field_simp [(sub_pos.mpr gap).ne'];ring

theorem tip (gap : col east τ a < col east τ b) :
    height east τ a b (col east τ b) = (b.eval τ).2 := by
  cases east <;> simp [col,height,axis,edgeHeight,edgeSlope] at gap ⊢
  · field_simp [(sub_neg.mpr gap).ne];ring
  field_simp [(sub_pos.mpr gap).ne'];ring

theorem first_above (ab : col east τ a < col east τ b) (cd : col east τ c < col east τ d)
    (sg : Exact.SideSign true (Exact.point b) τ c d) :
    bit east ⟨a,b,c,d⟩ (some true) = true ↔
      height east τ c d (col east τ b) ≤ height east τ a b (col east τ b) := by
  change Perturb.HasSign (decidePred polyOrient ![c.point,d.point,b.point])
    (orientReal (c.eval τ) (d.eval τ) (b.eval τ)) at sg
  rw [bit,accepts_sign sg,tip ab]
  conv_rhs => rw [←sub_nonneg,←mul_nonneg_iff_of_pos_left (sub_pos.mpr cd),←determinant cd]
  cases east <;> simp [axis]

theorem second_above (ab : col east τ a < col east τ b) (cd : col east τ c < col east τ d)
    (sg : Exact.SideSign true (Exact.point d) τ a b) :
    bit east ⟨a,b,c,d⟩ (some false) = true ↔
      height east τ c d (col east τ d) ≤ height east τ a b (col east τ d) := by
  change Perturb.HasSign (decidePred polyOrient ![a.point,b.point,d.point])
    (orientReal (a.eval τ) (b.eval τ) (d.eval τ)) at sg
  rw [bit,accepts_sign sg,tip cd]
  conv_rhs => rw [←sub_nonpos,←mul_le_mul_iff_right₀ (sub_pos.mpr ab),mul_zero,←determinant ab]
  cases east <;> simp [axis]

end DCH.Unified.Merger.TwoPhaseEngine.Contact
