module
public import DCH.Merger.SpliceLocality
import Mathlib.Tactic

/-! A geometric test for the guard update at a clipped pivot.

A shortcut initially spans two live vertices. Deleting one endpoint and
then replacing a different, clipped vertex forces its left guard to move.
Both public edits are legal and the line stays effective. This concerns
retaining that shortcut across the edits. It makes no claim that a
particular implementation selects it or keeps it during renewal. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront.HistoricalCut
open DCH.Merger
open scoped Classical

def west : Point := (-6,-18)
def left : Point := (-4,-8)
def pivot : Point := (0,0)
def right : Point := (4,-8)
def east : Point := (6,-18)
def low : Point := (-3,-10)
def high : Point := (1,-4)

def initial : Inputs := ⟨[],[west,left,pivot,right,east]⟩
def middle : Inputs := ⟨[],[west,pivot,right,east]⟩
def final : Inputs := ⟨[],[west,low,high,right,east]⟩

def cut : Shortcut := ⟨left,right,by norm_num [left,right]⟩

private theorem canonical {xs : List Point}
    (inc : xs.Pairwise (fun p q => p.1 < q.1))
    (supports : ∀ p ∈ xs, ∃ s t : ℝ, s ≠ t ∧
      (∀ q ∈ xs, dual p s ≤ dual q s) ∧ (∀ q ∈ xs, dual p t ≤ dual q t)) :
    xs = UpperChain xs.toFinset := by
  refine BaseChain.canonical ⟨inc,fun p => ⟨fun m => ?_,fun hv => ?_⟩,by simp⟩
  · obtain ⟨s,t,diff,u,v⟩ := supports p m
    exact upperVertex_of_two_supports (subset_upperClosure _ (List.mem_toFinset.mpr m)) diff
      (fun q mq => u q (List.mem_toFinset.mp mq)) (fun q mq => v q (List.mem_toFinset.mp mq))
  exact List.mem_toFinset.mp (upperVertices_subset _ hv)

private theorem empty : ([] : List Point) = UpperChain [].toFinset :=
  canonical (by simp) (by simp)

theorem initial_legal : initial.Legal := by
  refine ⟨empty,canonical (by norm_num [initial,west,left,pivot,right,east]) ?_⟩
  intro p m
  simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · refine ⟨6,5,by norm_num,?_⟩
    norm_num [initial,west,left,pivot,right,east,dual]
  · refine ⟨5,2,by norm_num,?_⟩
    norm_num [initial,west,left,pivot,right,east,dual]
  · refine ⟨2,-2,by norm_num,?_⟩
    norm_num [initial,west,left,pivot,right,east,dual]
  · refine ⟨-2,-5,by norm_num,?_⟩
    norm_num [initial,west,left,pivot,right,east,dual]
  refine ⟨-5,-6,by norm_num,?_⟩
  norm_num [initial,west,left,pivot,right,east,dual]

theorem middle_legal : middle.Legal := by
  refine ⟨empty,canonical (by norm_num [middle,west,pivot,right,east]) ?_⟩
  intro p m
  simp only [middle,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · refine ⟨4,3,by norm_num,?_⟩
    norm_num [middle,west,pivot,right,east,dual]
  · refine ⟨3,-2,by norm_num,?_⟩
    norm_num [middle,west,pivot,right,east,dual]
  · refine ⟨-2,-5,by norm_num,?_⟩
    norm_num [middle,west,pivot,right,east,dual]
  refine ⟨-5,-6,by norm_num,?_⟩
  norm_num [middle,west,pivot,right,east,dual]

theorem final_legal : final.Legal := by
  refine ⟨empty,canonical (by norm_num [final,west,low,high,right,east]) ?_⟩
  intro p m
  simp only [final,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · refine ⟨4,3,by norm_num,?_⟩
    norm_num [final,west,low,high,right,east,dual]
  · refine ⟨5/2,2,by norm_num,?_⟩
    norm_num [final,west,low,high,right,east,dual]
  · refine ⟨1,-1,by norm_num,?_⟩
    norm_num [final,west,low,high,right,east,dual]
  · refine ⟨-2,-5,by norm_num,?_⟩
    norm_num [final,west,low,high,right,east,dual]
  refine ⟨-5,-6,by norm_num,?_⟩
  norm_num [final,west,low,high,right,east,dual]

theorem first : initial.replace true left [] = middle := by
  norm_num [initial,middle,Inputs.replace,Inputs.side,Inputs.write,splice,west,left]

theorem second : middle.replace true pivot [low,high] = final := by
  norm_num [middle,final,Inputs.replace,Inputs.side,Inputs.write,splice,west,pivot]

theorem deletion : LegalReplace initial true left [] := by
  refine ⟨by simp [Inputs.side,initial],?_,by rw [first];exact middle_legal,?_⟩
  · have eq : initial.visible = initial.right := by
      rw [Inputs.visible,Inputs.points,show initial.left = [] from rfl,List.toFinset_nil,
        Finset.empty_union,←initial_legal.2]
    rw [eq];simp [initial]
  rw [first]
  apply upperClosure_mono
  intro p hp
  simp [middle,initial,Inputs.side] at hp ⊢
  tauto

theorem replacement : LegalReplace middle true pivot [low,high] := by
  refine ⟨by simp [Inputs.side,middle],?_,by rw [second];exact final_legal,?_⟩
  · have eq : middle.visible = middle.right := by
      rw [Inputs.visible,Inputs.points,show middle.left = [] from rfl,List.toFinset_nil,
        Finset.empty_union,←middle_legal.2]
    rw [eq];simp [middle]
  rw [second]
  apply upperClosure_min
  intro p hp
  simp [final,Inputs.side] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact subset_upperClosure _ (by simp [middle,Inputs.side])
  · apply below_chord_mem (l:=west) (r:=pivot) <;>
      norm_num [middle,Inputs.side,west,pivot,low,Set.mem_Icc,edgeHeight,edgeSlope]
  · apply below_chord_mem (l:=pivot) (r:=right) <;>
      norm_num [middle,Inputs.side,pivot,right,high,Set.mem_Icc,edgeHeight,edgeSlope]
  · exact subset_upperClosure _ (by simp [middle,Inputs.side])
  exact subset_upperClosure _ (by simp [middle,Inputs.side])

/-- The geometric part of a bracket, evaluated on the actual input. -/
def Brackets (I : Inputs) (a b : Point) :=
  a ∈ I.right ∧ b ∈ I.right ∧ ∀ q ∈ I.right,
    cut.height q.1 < q.2 ↔ q.1 ∈ Set.Ioo a.1 b.1

theorem effective :
    cut.effective initial.right.toFinset ∧ cut.effective middle.right.toFinset ∧
    cut.effective final.right.toFinset := by
  refine ⟨⟨pivot,?_,?_⟩,⟨pivot,?_,?_⟩,⟨high,?_,?_⟩⟩
  · rw [←mem_upperChain,←initial_legal.2];simp [initial]
  · norm_num [cut,left,right,pivot,Shortcut.height,edgeSlope]
  · rw [←mem_upperChain,←middle_legal.2];simp [middle]
  · norm_num [cut,left,right,pivot,Shortcut.height,edgeSlope]
  · rw [←mem_upperChain,←final_legal.2];simp [final]
  norm_num [cut,left,right,high,Shortcut.height,edgeSlope]

theorem moved_guard :
    Brackets initial left right ∧ Brackets middle west right ∧ Brackets final low right ∧
    (∀ b, ¬ Brackets final west b) := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [Brackets,initial,west,left,right,east,pivot,cut,Shortcut.height,edgeSlope,Set.mem_Ioo]
  · norm_num [Brackets,middle,west,left,right,east,pivot,cut,Shortcut.height,edgeSlope,Set.mem_Ioo]
  · norm_num [Brackets,final,west,left,right,east,high,low,cut,Shortcut.height,edgeSlope,Set.mem_Ioo]
  rintro b ⟨_,_,test⟩
  have bound := ((test high (by simp [final])).mp
    (by norm_num [high,cut,left,right,Shortcut.height,edgeSlope])).2
  have impossible := (test low (by simp [final])).mpr ⟨by norm_num [west,low],
    lt_trans (by norm_num [low,high] : low.1 < high.1) bound⟩
  norm_num [low,cut,left,right,Shortcut.height,edgeSlope] at impossible

/-- Effectiveness alone does not force the whole packet above the line. -/
theorem partial_packet :
    cut.height pivot.1 < pivot.2 ∧
    ¬ (∀ q ∈ [low,high], cut.height q.1 < q.2) := by
  norm_num [cut,left,right,pivot,high,low,Shortcut.height,edgeSlope]

/-- Two legal edits with one unchanged effective shortcut. The second
edit needs a guard inside the packet, even though the pivot was clipped. -/
theorem counterexample :
    initial.Legal ∧ initial.replace true left [] = middle ∧
    LegalReplace initial true left [] ∧ middle.replace true pivot [low,high] = final ∧
    LegalReplace middle true pivot [low,high] ∧
    cut.effective initial.right.toFinset ∧ cut.effective middle.right.toFinset ∧
    cut.effective final.right.toFinset ∧
    cut.height pivot.1 < pivot.2 ∧ ¬ (∀ q ∈ [low,high], cut.height q.1 < q.2) ∧
    Brackets initial left right ∧ Brackets middle west right ∧ Brackets final low right ∧
    (∀ b, ¬ Brackets final west b) :=
  ⟨initial_legal,first,deletion,second,replacement,effective.1,effective.2.1,effective.2.2,
    partial_packet.1,partial_packet.2,moved_guard⟩

end DCH.Unified.Merger.SpineFront.HistoricalCut
