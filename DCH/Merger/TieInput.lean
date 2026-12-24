module

public import DCH.Merger.TieCoding
public import DCH.Merger.SpliceLocality
import Mathlib.Tactic

/-! Label a side by its source and a one-bit priority. The subset records the low-priority left cells. The public coordinate and side are payload fields of a labeled record. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


variable {U B E : Finset Mark} {a b c l r : Mark} {u v : ℝ}
  {p q : Point} {R : Finset Point}

variable {H K : Finset Point} {I J : Inputs} {d : Bool} {L : List Point}
  {C : Coding R}

def mark (H : Finset Point) (d : Bool) (p : Point) : Mark :=
  ⟨p,if d then .right else if p∈H then .low else .high⟩

@[simp] theorem mark_pt (H : Finset Point) (d : Bool) (p : Point) : (mark H d p).pt=p := rfl
@[simp] theorem mark_x (H : Finset Point) (d : Bool) (p : Point) : (mark H d p).x=p.1 := rfl
@[simp] theorem mark_side (H : Finset Point) (d : Bool) (p : Point) : (mark H d p).side=d := by
  cases d <;> by_cases h : p∈H <;> simp [Mark.side,mark,Level.side,h]

def onSide (I : Inputs) (H : Finset Point) (d : Bool) :=
  (I.side d).toFinset.image (mark H d)
def marks (I : Inputs) (H : Finset Point) := onSide I H false∪onSide I H true

def leader (I : Inputs) (H : Finset Point) (p : Point) : Bool :=
  decide (p∈I.right ∧ (p∉I.left ∨ p∈H))
def key (I : Inputs) (H : Finset Point) (p : Point) := mark H (leader I H p) p

def Coding.cell (C : Coding R) (H : Finset Point) (d : Bool) := C.send ∘ mark H d
def Coding.paint (C : Coding R) (H : Finset Point) (I : Inputs) : Inputs :=
  ⟨I.left.map (C.cell H false),I.right.map (C.cell H true)⟩
def Coding.top (C : Coding R) (I : Inputs) (H : Finset Point) := C.send ∘ key I H

theorem side_in (m : p∈I.side d) : p∈I.points := by
  cases d
  · exact Finset.mem_union_left _ (List.mem_toFinset.mpr m)
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr m)

theorem side_cases (m : p∈I.points) : ∃d,p∈I.side d := by
  rcases Finset.mem_union.mp m with h|h
  · exact ⟨false,List.mem_toFinset.mp h⟩
  · exact ⟨true,List.mem_toFinset.mp h⟩

theorem on_mem (H : Finset Point) (m : p∈I.side d) : mark H d p∈onSide I H d :=
  Finset.mem_image_of_mem _ (List.mem_toFinset.mpr m)

theorem on_marks (I : Inputs) (H : Finset Point) (d : Bool) : onSide I H d⊆marks I H := by
  cases d
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

theorem mem_marks : a∈marks I H ↔ a.pt∈I.side a.side ∧ a=mark H a.side a.pt := by
  constructor
  · intro ha
    rcases Finset.mem_union.mp ha with h|h <;>
      obtain ⟨p,m,rfl⟩ := Finset.mem_image.mp h <;>
      simp only [mark_side,mark_pt,List.mem_toFinset] at * <;> exact ⟨m,trivial⟩
  · rintro ⟨m,eq⟩
    exact eq.symm ▸ on_marks _ _ _ (on_mem H m)

theorem points (I : Inputs) (H : Finset Point) : (marks I H).image Mark.pt=I.points := by
  ext p
  constructor
  · intro m
    obtain ⟨a,h,rfl⟩ := Finset.mem_image.mp m
    exact side_in (mem_marks.mp h).1
  · intro m
    obtain ⟨d,md⟩ := side_cases m
    exact Finset.mem_image.mpr ⟨_,on_marks _ _ _ (on_mem H md),rfl⟩

theorem within (H : Finset Point) (sub : I.points⊆R) : marks I H⊆pool R := by
  intro a m
  exact mem_pool.mpr (sub (side_in (mem_marks.mp m).1))

theorem Coding.side (C : Coding R) (I : Inputs) (H : Finset Point) (d : Bool) :
    (C.paint H I).side d=(I.side d).map (C.cell H d) := by cases d <;> rfl

theorem Coding.rows (C : Coding R) (I : Inputs) (H : Finset Point) (d : Bool) :
    ((C.paint H I).side d).toFinset=(onSide I H d).image C.send := by
  rw [C.side,onSide,Finset.image_image]
  ext q
  simp [cell]

theorem Coding.all (C : Coding R) (I : Inputs) (H : Finset Point) :
    (C.paint H I).points=(marks I H).image C.send := by
  rw [marks,Finset.image_union,←C.rows,←C.rows]
  rfl

end DCH.Merger.Tie
