module

public import DCH.Merger.Machine.BridgeGapOwners

/-! A roof edit cannot change the facing endpoint of a surviving mixed
edge at an unchanged interior equality. Shrinking two-sided support at
an interior contact forces the two supporting lines to coincide. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set Overlay
open scoped Classical

theorem common_support {S T : Finset Point} {a b c d : Point} {x : ℝ}
    (shrink : upperClosure T⊆upperClosure S) (old : Adjacent (upperVertices S) a b)
    (now : Adjacent (upperVertices T) c d) (inside : x∈Ioo c.1 d.1)
    (same : edgeHeight a b x=edgeHeight c d x) :
    edgeSlope a b=edgeSlope c d ∧ ∀y,edgeHeight a b y=edgeHeight c d y := by
  have left := upperEdge_support old c (shrink (subset_upperClosure _ (upperVertices_subset _ now.1)))
  have right := upperEdge_support old d (shrink (subset_upperClosure _ (upperVertices_subset _ now.2.1)))
  have dh : d.2=edgeHeight c d d.1 := by
    unfold edgeHeight edgeSlope;field_simp [sub_ne_zero.mpr now.2.2.1.ne'];ring
  rw [dh] at right
  unfold edgeHeight at same left right
  have eq : edgeSlope a b=edgeSlope c d := by
    rcases lt_trichotomy (edgeSlope a b) (edgeSlope c d) with lt|eq|gt
    · nlinarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr inside.2)]
    · exact eq
    · nlinarith [mul_pos (sub_pos.mpr gt) (sub_pos.mpr inside.1)]
  refine ⟨eq,fun y => ?_⟩
  rw [eq] at same
  unfold edgeHeight;rw [eq];linarith

theorem common_faces {S T : Finset Point} {a b c d : Point} {x : ℝ}
    (shrink : upperClosure T⊆upperClosure S) (gp : NoThreeCollinear T)
    (old : Adjacent (upperVertices S) a b) (now : Adjacent (upperVertices T) c d)
    (was : x∈Ioo a.1 b.1) (inside : x∈Ioo c.1 d.1) (same : edgeHeight a b x=edgeHeight c d x) :
    (a∈T → a=c) ∧ (b∈T → b=d) := by
  have lines := (common_support shrink old now inside same).2
  have recover (v : Point) (m : v∈T) (h : v.2=edgeHeight c d v.1) : c=v ∨ d=v := by
    have pt : OnLine (joinLine c d) v := by unfold OnLine joinLine dual;unfold edgeHeight at h;linarith
    rcases gp _ c (upperVertices_subset _ now.1) d (upperVertices_subset _ now.2.1) v m
      (onLine_join_left ..) (onLine_join_right now.2.2.1.ne) pt with cd|cv|dv
    · exact (now.2.2.1.ne (congrArg Prod.fst cd)).elim
    · exact .inl cv
    · exact .inr dv
  constructor
  · intro m;have h : a.2=edgeHeight c d a.1 := (by simp [edgeHeight] : a.2=edgeHeight a b a.1).trans (lines a.1)
    exact ((recover _ m h).resolve_right (fun eq => (was.1.trans inside.2).ne (congrArg Prod.fst eq.symm))).symm
  · intro m;have bh : b.2=edgeHeight a b b.1 := by unfold edgeHeight edgeSlope;field_simp [sub_ne_zero.mpr old.2.2.1.ne'];ring
    exact ((recover _ m (bh.trans (lines b.1))).resolve_left (fun eq => (inside.1.trans was.2).ne (congrArg Prod.fst eq))).symm

end DCH.Merger.Physical.BridgeCode
