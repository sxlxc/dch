module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Surface
import Mathlib.Tactic

/-! Two distinct supporting lines make even a historical crossing an extreme point. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Ribbon
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open TieBookWrapper (Heap)
open ColumnRay Wing
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {x : Data} {sd : Bool} {f : Heap} {τ : Params} {S T : Finset Point} {H : Finset Shortcut}
  {a b c d : Loc} {k j : Cut}

variable {A B C D P Q : Point} {R : Set Point}

private theorem on_support (sup : ∀ q ∈ R, q.2 ≤ edgeHeight A B q.1)
    (eq : P.2 = edgeHeight A B P.1)
    {u v : Point} (l : u ∈ R) (r : v ∈ R) (inside : P ∈ openSegment ℝ u v) :
    u.2 = edgeHeight A B u.1 := by
  obtain ⟨p,q,hp,hq,one,h⟩ := inside
  have e1 : p*u.1 + q*v.1 = P.1 := congrArg Prod.fst h
  have e2 : p*u.2 + q*v.2 = P.2 := congrArg Prod.snd h
  rw [←e1,←e2] at eq
  have sum : p*(edgeHeight A B u.1-u.2)+q*(edgeHeight A B v.1-v.2) = 0 := by
    unfold edgeHeight at eq ⊢
    linear_combination (A.2-edgeSlope A B*A.1)*one - eq
  refine le_antisymm (sup _ l) (le_of_not_gt fun bad => ?_)
  exact (add_pos_of_pos_of_nonneg (mul_pos hp (sub_pos.mpr bad))
    (mul_nonneg hq.le (sub_nonneg.mpr (sup _ r)))).ne' sum

theorem corner (mem : P ∈ R)
    (raw : ∀ q ∈ R, q.2 ≤ edgeHeight A B q.1)
    (cut : ∀ q ∈ R, q.2 ≤ edgeHeight C D q.1)
    (one : P.2 = lineYAt A B P.1) (two : P.2 = lineYAt C D P.1)
    (ord : A.1 < B.1) (ord₂ : C.1 < D.1) (den : (homMeet A B C D).2.2 ≠ 0) : P ∈ R.extremePoints ℝ := by
  rw [lineYAt_eq_edgeHeight] at one two
  have diff : edgeSlope A B ≠ edgeSlope C D := by
    intro same
    unfold edgeSlope at same
    rw [div_eq_div_iff (sub_ne_zero.mpr ord.ne') (sub_ne_zero.mpr ord₂.ne')] at same
    apply den
    simp only [homMeet,homCross,homLine]
    linear_combination -same
  refine ⟨mem,?_⟩
  intro u l v r inside
  have left := on_support raw one l r inside
  have right := on_support cut two l r inside
  have zero : (edgeSlope A B - edgeSlope C D)*(u.1-P.1) = 0 := by
    unfold edgeHeight at one two left right
    linear_combination one - two - left + right
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr diff))
  exact Prod.ext eq (left.trans ((congrArg (edgeHeight A B) eq).trans one.symm))

structure Face (T : Finset Point) (H : Finset Shortcut) (A B P Q : Point) : Prop where
  left : P ∈ ClippedChain T H
  right : Q ∈ ClippedChain T H
  width : P.1 ≤ Q.1
  first : P.2 = lineYAt A B P.1
  last : Q.2 = lineYAt A B Q.1
  bound : ∀ q ∈ clippedRegion (upperClosure T) H, q.2 ≤ edgeHeight A B q.1

theorem Face.height (face : Face T H A B P Q) (z : ℝ) (in_ : z ∈ Icc P.1 Q.1) :
    roof (UpperChain (discretize T H)) z = lineYAt A B z := by
  let R := clippedRegion (upperClosure T) H
  let m := edgeSlope A B
  let c := A.2 - m*A.1
  have eq (z : ℝ) : m*z + c = edgeHeight A B z := by
    unfold edgeHeight m c
    ring
  have on_ (q : Point) (mem : q ∈ R) (h : q.2 = lineYAt A B q.1) :
      q.1 ∈ lineDomain R m c := by
    rw [lineYAt_eq_edgeHeight] at h
    change (q.1,m*q.1+c) ∈ R
    rw [eq,←h]
    exact mem
  have convex := lineDomain_convex (convex_clippedRegion (convex_upperClosure T) H) m c
  have hit : (z,m*z+c) ∈ R := convex.ordConnected.out
    (on_ P face.left.1 face.first) (on_ Q face.right.1 face.last) in_
  rw [eq] at hit
  rw [lineYAt_eq_edgeHeight]
  unfold R at hit
  rw [←discretize_exact] at hit
  obtain ⟨span,le⟩ := closure_iff_roof.mp hit
  refine le_antisymm (face.bound (z,_) ?_) le
  rw [←discretize_exact]
  exact closure_iff_roof.mpr ⟨span,le_rfl⟩

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
