module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanPreserve
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open Set
variable {T : Finset Point} {a b c d z : Point}

theorem support_chord (chord : a.1 < b.1) (ha : a ∈ upperClosure T)
    (hb : b ∈ upperClosure T) (inside : z ∈ segment ℝ a b)
    (strict : z.1 ∈ Ioo a.1 b.1) (support : Adjacent (upperVertices T) c d)
    (top : z.2 = edgeHeight c d z.1) :
    ∀ x, edgeHeight a b x = edgeHeight c d x := by
  have left := upperEdge_support support _ ha
  have right := upperEdge_support support _ hb
  obtain ⟨u,v,hu,hv,one,eq⟩ := inside
  have first : u*a.1 + v*b.1 = z.1 := congrArg Prod.fst eq
  have second : u*a.2 + v*b.2 = z.2 := congrArg Prod.snd eq
  have pos : 0 < u := by
    refine hu.lt_of_ne ?_
    rintro h
    rw [←h,zero_add] at one
    rw [←h,one,zero_mul,zero_add,one_mul] at first
    exact strict.2.ne first.symm
  have pos' : 0 < v := by
    refine hv.lt_of_ne ?_
    rintro h
    rw [←h,add_zero] at one
    rw [←h,one,zero_mul,add_zero,one_mul] at first
    exact strict.1.ne first
  have value : u * (edgeHeight c d a.1 - a.2) + v * (edgeHeight c d b.1 - b.2) = 0 := by
    rw [←first,←second] at top
    unfold edgeHeight at top ⊢
    linear_combination (c.2 - edgeSlope c d * c.1) * one - top
  have l : edgeHeight c d a.1 = a.2 := by
    refine le_antisymm (le_of_not_gt fun bad => ?_) left
    exact (add_pos_of_pos_of_nonneg (mul_pos pos (sub_pos.mpr bad))
      (mul_nonneg hv (sub_nonneg.mpr right))).ne' value
  rw [l,sub_self,mul_zero,zero_add] at value
  have r := sub_eq_zero.mp ((mul_eq_zero.mp value).resolve_left pos'.ne')
  have slope : edgeSlope a b = edgeSlope c d := by
    rw [edgeSlope,div_eq_iff (sub_pos.mpr chord).ne']
    unfold edgeHeight at l r
    linarith
  intro x
  unfold edgeHeight at l ⊢
  rw [slope]
  linarith

theorem support_ends (chord : a.1 < b.1) (ha : a ∈ upperVertices T)
    (hb : b ∈ upperVertices T) (inside : z ∈ segment ℝ a b)
    (strict : z.1 ∈ Ioo a.1 b.1) (support : Adjacent (upperVertices T) c d)
    (top : z.2 = edgeHeight c d z.1) :
    ∀ x, edgeHeight a b x = edgeHeight c d x :=
  support_chord chord ha.1 hb.1 inside strict support top

theorem adjacent_of_front (ha : a ∈ upperVertices T) (hb : b ∈ upperVertices T)
    (inside : z ∈ segment ℝ a b) (strict : z.1 ∈ Ioo a.1 b.1)
    (front : z ∈ upperHull T) : Adjacent (upperVertices T) a b := by
  have lt := strict.1.trans strict.2
  obtain ⟨c,d,edge,_,_,low,high⟩ := exists_adjacent_transition ha hb lt
    (fun p => p.1 ≤ z.1) (fun p => z.1 < p.1) strict.1.le strict.2.not_ge
    (fun _ _ _ => le_or_gt _ _)
  have span : InnerSpan (UpperChain T) z.1 :=
    ⟨⟨_,mem_upperChain.mpr ha,strict.1⟩,_,mem_upperChain.mpr hb,strict.2⟩
  have mem := (isClosed_upperClosure T).closure_eq ▸ front.1
  have top := (closure_iff_roof.mp mem).2.antisymm
    (le_of_not_gt fun below => front.2 (interior_iff_roof.mpr ⟨span,below⟩))
  rw [edge_roof edge ⟨low,high.le⟩] at top
  refine ⟨ha,hb,lt,fun w hw left => le_of_not_gt fun right => ?_⟩
  have above := upperVertex_strictly_above_chord hw ha.1 hb.1 left right
  rw [support_ends lt ha hb inside strict edge top] at above
  exact above.not_ge (upperEdge_support edge w hw.1)

end DCH.Unified.Merger.TwoPhaseEngine.Contact
