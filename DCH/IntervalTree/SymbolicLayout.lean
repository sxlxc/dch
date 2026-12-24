module

public import DCH.IntervalTree.LimitGeometry
public import DCH.IntervalTree.SymbolicHistory
public import DCH.IntervalTree.AddressQuery
import Mathlib.Tactic

/-! The moving geometric tree is the layout of the actual addressed
symbolic store. Its finite limiting separators are computed directly
from original input points and the permanent sentinel values. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic
open Perturb Envelope Filter BTree Set
open scoped Topology Classical

def Leaf.base : Leaf→ℝ
  | .zero => 0
  | .bottom => -1
  | .top => 1
  | .crossing e => finite (edgeSlope e.left e.right)

theorem Leaf.at_zero (a : Leaf) (tag : Point→ℕ) : a.value tag 0=a.base := by
  cases a with
  | bottom | top => rfl
  | zero => simp [value,base,atom,Atom.value,finite]
  | crossing e => simp [value,base,atom,HistoricalKey.Edge.value,lift]

theorem Leaf.converges (a : Leaf) (tag : Point→ℕ) : Tendsto (a.value tag) PositiveLimit (𝓝 a.base) := by
  cases a with
  | zero =>
    have eq : Leaf.zero.value tag = fun _ => 0 := funext fun η => by simp [value,atom,Atom.value,finite]
    rw [eq];exact tendsto_const_nhds
  | top | bottom => exact tendsto_const_nhds
  | crossing e =>
    have slope : Tendsto (e.value tag) PositiveLimit (𝓝 (edgeSlope e.left e.right)) :=
      ((lift_height_tendsto (serialError_tendsto tag e.right)).sub
        (lift_height_tendsto (serialError_tendsto tag e.left))).div_const _
    have f : Continuous finite := continuous_id.div (continuous_const.add continuous_abs) (fun y => by positivity)
    have eq : (Leaf.crossing e).value tag = finite ∘ e.value tag := funext fun η => crossing_value e tag η
    rw [eq];exact f.continuousAt.tendsto.comp slope

theorem Leaf.limits (a : Leaf) : -1≤a.base ∧ a.base≤1 := by
  cases a with
  | zero | bottom | top => norm_num [base]
  | crossing e => exact ⟨(finite_range _).1.le,(finite_range _).2.le⟩

theorem Leaf.lower_limit (a : Leaf) (h : a.base = -1) : a=.bottom := by
  cases a with
  | zero | bottom | top => norm_num [base] at *
  | crossing e => exact ((finite_range _).1.ne' h).elim

theorem Leaf.upper_limit (a : Leaf) (h : a.base = 1) : a=.top := by
  cases a with
  | zero | bottom | top => norm_num [base] at *
  | crossing e => exact ((finite_range _).2.ne h).elim

def Leaf.center (a b : Leaf) := decode ((a.base+b.base)/2)

def movingCut (tag : Point→ℕ) (a b : Leaf) : MovingCut where
  atZero := a.center b
  moving η := decode ((a.value tag η+b.value tag η)/2)
  tends := by
    let x := (a.base+b.base)/2
    have lim := ((a.converges tag).add (b.converges tag)).div_const (2:ℝ)
    rcases eq_or_ne x (-1) with lo|lo
    · have ⟨ha,hb⟩ : a.base = -1 ∧ b.base = -1 := by dsimp [x] at lo;constructor <;> linarith [a.limits.1,b.limits.1]
      obtain rfl := a.lower_limit ha;obtain rfl := b.lower_limit hb;exact tendsto_const_nhds
    rcases eq_or_ne x 1 with hi|hi
    · have ⟨ha,hb⟩ : a.base=1 ∧ b.base=1 := by dsimp [x] at hi;constructor <;> linarith [a.limits.2,b.limits.2]
      obtain rfl := a.upper_limit ha;obtain rfl := b.upper_limit hb;exact tendsto_const_nhds
    have interior : -1<x ∧ x<1 := by
      refine ⟨lt_of_le_of_ne ?_ (Ne.symm lo),lt_of_le_of_ne ?_ hi⟩ <;> dsimp [x] <;> linarith [a.limits.1,b.limits.1,a.limits.2,b.limits.2]
    have nz : 1-|x|≠0 := by linarith [(abs_lt.mpr interior)]
    exact lim.div (tendsto_const_nhds.sub lim.abs) nz

def Page.moving {α} (tag : Point→ℕ) (child : α→MovingIndex) : Page α→MovingIndex
  | .tip i => child i.data
  | .fork _ _ a b l r => .cut (movingCut tag a b) (l.moving tag child) (r.moving tag child)

def movingTree (tag : Point→ℕ) (bucket : ℕ→Finset Point) : (h : ℕ) → Tree h → MovingIndex
  | 0,t => .bucket (bucket t.1) .stop
  | h+1,t => .bucket (bucket t.1) (t.2.dir.moving tag (movingTree tag bucket h))

def Root.moving (tag : Point→ℕ) (bucket : ℕ→Finset Point) : Root→MovingIndex
  | .empty => .stop
  | .live h t => movingTree tag bucket h t

private theorem page_specialize {α β} (p : Page α) (tag : Point→ℕ) (child : α→MovingIndex) (v : Point→Point) (η : ℝ)
    (f : α→β) (rc : Child β→Route ℕ) (sets : ℕ→Finset Point)
    (h : ∀ a : Item α, (child a.data).specialize v η=(decoded (rc (a.real f tag η)).layout).materialize sets) :
    (p.moving tag child).specialize v η=
      (decoded ((p.real f tag η).page.route rc).layout).materialize sets := by
  induction p with
  | tip a => exact h a
  | fork _ _ a b l r il ir => exact congrArg₂ (Index.cut _) il ir

theorem Root.layout_specialize (root : Root) (tag : Point→ℕ) (bucket : ℕ→Finset Point) (η : ℝ) (v : Point→Point) :
    (root.moving tag bucket).specialize v η=
    (decoded (root.real tag η).layout).materialize (fun u => (bucket u).image v) := by
  cases root with
  | empty => rfl
  | live h t =>
    induction h with
    | zero => rfl
    | succ h ih =>
      apply congrArg (Index.bucket _)
      exact page_specialize t.2.dir tag (movingTree tag bucket h) v η (realTree tag η h) (fun c => Addressed.route h c.data)
        (fun u => (bucket u).image v) (fun a => ih a.data)

private theorem page_nominal {α β} (p : Page α) (tag : Point→ℕ) (child : α→MovingIndex)
    (f : α→β) (rc : Child β→Route ℕ) (sets : ℕ→Finset Point)
    (h : ∀ a : Item α, (child a.data).nominal=(decoded (rc (a.real f tag 0)).layout).materialize sets) :
    (p.moving tag child).nominal=(decoded ((p.real f tag 0).page.route rc).layout).materialize sets := by
  induction p with
  | tip a => exact h a
  | fork _ _ a b l r il ir =>
    change Index.cut _ _ _ = Index.cut (decode ((a.value tag 0+b.value tag 0)/2)) _ _
    rw [a.at_zero,b.at_zero];exact congrArg₂ (Index.cut _) il ir

theorem Root.layout_nominal (root : Root) (tag : Point→ℕ) (bucket : ℕ→Finset Point) :
    (root.moving tag bucket).nominal=(decoded (root.real tag 0).layout).materialize bucket := by
  cases root with
  | empty => rfl
  | live h t =>
    induction h with
    | zero => rfl
    | succ h ih =>
      apply congrArg (Index.bucket _)
      exact page_nominal t.2.dir tag (movingTree tag bucket h) (realTree tag 0 h) (fun c => Addressed.route h c.data)
        bucket (fun a => ih a.data)

end DCH.IntervalTree.Sentinels.Symbolic
