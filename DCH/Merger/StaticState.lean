module

public import DCH.Merger.SelectedState
public import DCH.Merger.GapCut
public import DCH.Merger.LocalEquality
import Mathlib.Tactic

/-! # Static merger geometry before the first shortcut pass

The union vertices, all equality pieces, and the two maximal point-certificate
families are built from the two input lists. The witnesses of correctness can
be recovered from the concrete selected records.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Overlay
open scoped Classical

structure StaticState where
  visible : List Point
  equalities : List EqualityPiece
  leftSelected : List Selected
  rightSelected : List Selected

def createStatic (A B : List Point) : Option StaticState × ℕ :=
  let (vertices,scan) := staticUnion A B
  let (contacts,tests) := equalities A B
  let (left,wl) := initializeSelected A B
  let (right,wr) := initializeSelected B A
  (do return ⟨vertices,contacts,←left,←right⟩,
    scan+tests+wl+wr)

def StaticState.Correct (s : StaticState) (I : Inputs) : Prop :=
  s.visible = I.visible ∧
  (∀ p, (∃ c ∈ s.equalities, c.On p) ↔ p ∈ upperHull I.left.toFinset ∧ p ∈ upperHull I.right.toFinset) ∧
  (∃ a : List (PointCertificate I.left.toFinset I.right.toFinset ∅),
    PointCertificate.Maximal a.toFinset ∧ s.leftSelected = a.map Selected.ofCertificate) ∧
  (∃ b : List (PointCertificate I.right.toFinset I.left.toFinset ∅),
    PointCertificate.Maximal b.toFinset ∧ s.rightSelected = b.map Selected.ofCertificate)

theorem createStatic_correct (I : Inputs) (h : I.Legal) :
    ∃ s, (createStatic I.left I.right).1 = some s ∧ s.Correct I ∧
      (createStatic I.left I.right).2+s.visible.length ≤ 26*(I.left.length+I.right.length)+4 := by
  have sortedA : I.left.Pairwise (fun a b => a.1 ≤ b.1) := by
    rw [h.1]; exact (upperChain_increasing _).imp fun lt => lt.le
  have sortedB : I.right.Pairwise (fun a b => a.1 ≤ b.1) := by
    rw [h.2]; exact (upperChain_increasing _).imp fun lt => lt.le
  have uni := staticUnion_correct I.left I.right sortedA sortedB
  have hcost := staticUnion_linear I.left I.right
  have eq (p : Point) := equalities_correct I.left.toFinset I.right.toFinset p
  rw [←h.1,←h.2] at eq
  have eqCost := (equalities_linear I.left I.right).2
  obtain ⟨left,lmax,hleft,lc⟩ := initializeSelected_correct h
  have rev : (Inputs.mk I.right I.left).Legal := ⟨h.2,h.1⟩
  obtain ⟨right,rmax,hright,rc⟩ := initializeSelected_correct rev
  let st : StaticState := ⟨(staticUnion I.left I.right).1,(equalities I.left I.right).1,
    left.map Selected.ofCertificate,right.map Selected.ofCertificate⟩
  refine ⟨st,?_,⟨uni,eq,⟨left,lmax,rfl⟩,⟨right,rmax,rfl⟩⟩,?_⟩
  · simp [createStatic,hleft,hright,st]
  · change (staticUnion I.left I.right).2+(equalities I.left I.right).2+
      (initializeSelected I.left I.right).2+(initializeSelected I.right I.left).2+
      (staticUnion I.left I.right).1.length ≤ _
    omega

end DCH.Merger
