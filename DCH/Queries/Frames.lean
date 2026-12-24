module

public import DCH.Queries.UpperFace
public import DCH.Geometry.Tangents
import Mathlib.Tactic

/-! Four fixed coordinate frames suffice for support queries, including
vertical contacts in the original coordinates. All four preserve orientation. -/

@[expose] public section
noncomputable section
namespace DCH
open Set Envelope

inductive Frame | east | north | west | south
  deriving DecidableEq

def Frame.all : List Frame := [.east,.north,.west,.south]

@[simp] theorem Frame.mem_all (k : Frame) : k ∈ all := by cases k <;> simp [all]

def Frame.apply : Frame → Point → Point
  | .east,p => p
  | .north,p => (-p.2,p.1)
  | .west,p => (-p.1,-p.2)
  | .south,p => (p.2,-p.1)

def Frame.inverse : Frame → Frame
  | .east => .east
  | .north => .south
  | .west => .west
  | .south => .north

@[simp] theorem Frame.inverse_inverse (k : Frame) : k.inverse.inverse = k := by cases k <;> rfl

@[simp] theorem Frame.cancel (k : Frame) (p : Point) : k.inverse.apply (k.apply p) = p := by
  cases k <;> simp [apply,inverse]

@[simp] theorem Frame.cancel' (k : Frame) (p : Point) : k.apply (k.inverse.apply p) = p := by
  simpa only [inverse_inverse] using k.inverse.cancel p

theorem Frame.inj (k : Frame) : Function.Injective k.apply :=
  Function.LeftInverse.injective k.cancel

def Frame.linear (k : Frame) : Point →ₗ[ℝ] Point where
  toFun := k.apply
  map_add' p q := by cases k <;> ext <;> simp [apply] <;> ring
  map_smul' a p := by cases k <;> ext <;> simp [apply]

theorem Frame.turn (k : Frame) (q a z : Point) :
    DCH.turn (k.apply q) (k.apply a) (k.apply z) = DCH.turn q a z := by
  cases k <;> dsimp [DCH.turn,apply] <;> ring

theorem Frame.hull (k : Frame) (S : Finset Point) :
    convexHull ℝ ((S.image k.apply : Finset Point) : Set Point) = k.apply '' convexHull ℝ (S : Set Point) := by
  rw [Finset.coe_image]
  exact (k.linear.toAffineMap.image_convexHull (S : Set Point)).symm

theorem Frame.segment_image (k : Frame) (a b : Point) :
    segment ℝ (k.apply a) (k.apply b) = k.apply '' segment ℝ a b :=
  (image_segment ℝ k.linear.toAffineMap a b).symm

def Frame.face (k : Frame) (f : Face) : Face := ⟨k.apply f.a,k.apply f.b⟩

theorem Frame.contact (k : Frame) {S : Finset Point} {q a : Point} {c : Bool} {f : Face}
    (h : Contact (convexHull ℝ (S : Set Point)) q a c f) :
    Contact (convexHull ℝ ((S.image k.apply : Finset Point) : Set Point))
      (k.apply q) (k.apply a) c (k.face f) := by
  rw [hull]
  refine ⟨fun he => h.1 (k.inj he),k.segment_image f.a f.b ▸ mem_image_of_mem _ h.2.1,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    simpa only [k.turn] using h.2.2.1 z hz
  · change _ = segment ℝ (k.apply f.a) (k.apply f.b)
    rw [k.segment_image,← h.2.2.2]
    ext p
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,eq⟩
      exact ⟨z,⟨hz,(k.turn q a z).symm.trans (show DCH.turn (k.apply q) (k.apply a) (k.apply z) = 0 from eq)⟩,rfl⟩
    · rintro ⟨z,⟨hz,eq⟩,rfl⟩
      exact ⟨mem_image_of_mem _ hz,(k.turn q a z).trans eq⟩

/-- Choose an orientation-preserving chart in which the vertical support
search looks down on the specified side of a directed line. -/
theorem Frame.choose {q a : Point} (ne : q ≠ a) (c : Bool) :
    ∃ k : Frame, (k.apply a).1 ≠ (k.apply q).1 ∧
      decide ((k.apply a).1 < (k.apply q).1) = c := by
  rcases lt_trichotomy a.1 q.1 with lt | eq | gt
  · cases c
    · exact ⟨.west,neg_injective.ne lt.ne,by simp [apply,lt.not_gt]⟩
    · exact ⟨.east,lt.ne,by simp [apply,lt]⟩
  · have ny : a.2 ≠ q.2 := fun h => ne (Prod.ext eq h).symm
    rcases lt_or_gt_of_ne ny with lt | gt
    · cases c
      · exact ⟨.north,neg_injective.ne ny,by simp [apply,lt.not_gt]⟩
      · exact ⟨.south,ny,by simp [apply,lt]⟩
    · cases c
      · exact ⟨.south,ny,by simp [apply,gt.not_gt]⟩
      · exact ⟨.north,neg_injective.ne ny,by simp [apply,gt]⟩
  · cases c
    · exact ⟨.east,gt.ne',by simp [apply,gt.not_gt]⟩
    · exact ⟨.west,neg_injective.ne gt.ne',by simp [apply,gt]⟩

def OnSide (S : Finset Point) (q a : Point) (c : Bool) : Prop :=
  ∀ z ∈ S, if c then 0 ≤ turn q a z else turn q a z ≤ 0

theorem OnSide.frame {S q a c} (h : OnSide S q a c) (k : Frame) :
    OnSide (S.image k.apply) (k.apply q) (k.apply a) c := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
  simpa only [k.turn] using h p hp

theorem dual_eq_edgeSlope {q a : Point} (ne : a.1 ≠ q.1) :
    dual a (edgeSlope q a) = dual q (edgeSlope q a) := by
  unfold dual edgeSlope
  field_simp [sub_ne_zero.mpr ne]
  ring

theorem OnSide.endpoint {S : Finset Point} {q a : Point} (ha : a ∈ S)
    (ne : a.1 ≠ q.1) (side : OnSide S q a (decide (a.1 < q.1))) :
    let t := edgeSlope q a
    dual a t = dual q t ∧
      (IsGreatest (activity S q) t ∨ IsLeast (activity S q) t) := by
  let t := edgeSlope q a
  have eq := dual_eq_edgeSlope ne
  have ht : t ∈ activity S q := by
    intro z hz
    have le := side z hz
    rw [dual_tie_turn eq] at le
    by_cases lt : a.1 < q.1
    · simp [lt] at le
      by_contra! bad
      exact (not_lt_of_ge le) (mul_neg_of_neg_of_pos (sub_neg.mpr lt) (sub_pos.mpr bad))
    · simp [lt] at le
      by_contra! bad
      exact le.not_gt (mul_pos (sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt lt) ne.symm)) (sub_pos.mpr bad))
  refine ⟨eq,?_⟩
  rcases lt_or_gt_of_ne ne with lt | gt
  · left
    have lower := (dual_le_right lt t).mp eq.le
    exact ⟨ht,fun u hu => ((dual_le_left lt u).mp (hu a ha)).trans lower⟩
  · right
    exact ⟨ht,fun u hu => (dual_le_right gt u).mp (hu a ha)⟩

end DCH
