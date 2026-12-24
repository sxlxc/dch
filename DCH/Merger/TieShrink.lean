module

public import DCH.Merger.TieVisible
import Mathlib.Tactic

/-! Transport a shrinking update by taking the union of the old and new side. Every coded upper vertex of that union already has an old record of at least its priority. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


variable {U B E : Finset Mark} {a b c l r : Mark} {u v : ℝ}
  {p q : Point} {R : Finset Point}

variable {H K : Finset Point} {I J : Inputs} {d : Bool} {L : List Point}
  {C : Coding R}

theorem Coding.shrink (C : Coding R) (one : B⊆pool R) (two : E⊆pool R)
    (outer : Bracketed (B∪E))
    (shrinks : upperClosure (E.image Mark.pt) ⊆ upperClosure (B.image Mark.pt))
    (priority : ∀a∈E,a.pt∈B.image Mark.pt → ∃b∈B,b.pt=a.pt ∧ a.score≤b.score) :
    upperClosure (E.image C.send) ⊆ upperClosure (B.image C.send) := by
  have same : upperClosure ((B∪E).image Mark.pt)=upperClosure (B.image Mark.pt) := by
    rw [Finset.image_union]
    refine (upperClosure_min ?_).antisymm (upperClosure_mono Finset.subset_union_left)
    intro p m
    rcases Finset.mem_union.mp m with l|r
    · exact subset_upperClosure _ l
    · exact shrinks (subset_upperClosure _ r)
  have old : upperVertices ((B∪E).image C.send)⊆B.image C.send := by
    intro q shown
    obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp (upperVertices_subset _ shown)
    refine Finset.mem_image_of_mem _ ?_
    obtain ⟨pt,best⟩ := (C.reveal _ (Finset.union_subset one two) outer _ m).mp shown
    have prior : a.pt∈upperVertices (B.image Mark.pt) := by
      unfold upperVertices at *
      rwa [same] at pt
    rcases Finset.mem_union.mp m with before|now
    · exact before
    obtain ⟨b,mb,eq,ge⟩ := priority _ now (upperVertices_subset _ prior)
    have e := Mark.ext_score eq (le_antisymm (best _ (Finset.mem_union_left E mb) eq) ge)
    exact e ▸ mb
  calc
    _ ⊆ upperClosure ((B∪E).image C.send) :=
      upperClosure_mono (Finset.image_subset_image Finset.subset_union_right)
    _ = upperClosure (upperVertices ((B∪E).image C.send)) := (upperClosure_upperVertices _).symm
    _ ⊆ _ := upperClosure_mono old

theorem on_side (ha : a∈onSide I H d) : a.side=d := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
  exact mark_side ..

theorem Coding.shrink_side (C : Coding R) (one : I.points⊆R) (two : J.points⊆R)
    (shrinks : upperClosure (J.side d).toFinset ⊆ upperClosure (I.side d).toFinset)
    (low : ∀p∈J.side d,p∈I.side d → p∈H → p∈K) :
    upperClosure ((C.paint K J).side d).toFinset ⊆ upperClosure ((C.paint H I).side d).toFinset := by
  rw [C.rows,C.rows]
  have span : ∀a∈onSide I H d∪onSide J K d,a.side=d := by
    intro a m
    exact (Finset.mem_union.mp m).elim on_side on_side
  refine C.shrink ((on_marks _ _ _).trans (within H one)) ((on_marks _ _ _).trans (within K two))
    (fun a m b n _ diff => absurd ((span b n).trans (span a m).symm) diff) ?_ ?_
  · rwa [on_points,on_points]
  · intro a ma mp
    obtain ⟨p,m,rfl⟩ := Finset.mem_image.mp ma
    rw [on_points,mark_pt,List.mem_toFinset] at mp
    refine ⟨_,on_mem H mp,rfl,?_⟩
    have mono := low p (List.mem_toFinset.mp m) mp
    cases d <;> by_cases h : p∈H <;> by_cases k : p∈K <;>
      norm_num [Mark.score,mark,Level.score,h,k] at *

end DCH.Merger.Tie
