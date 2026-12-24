module

public import DCH.Merger.MarkerCuts
public import DCH.Merger.ClippedPieces
import Mathlib.Tactic

/-! # Strict vertices after cutting through original outer vertices

For separated cuts through original vertices, the strict vertices of the
clipped region are precisely the original strict vertices that survive.
-/

@[expose] public section
noncomputable section
namespace DCH
open Set
open scoped Classical

theorem extreme_of_strict_cuts {B : Set Point} (convex : Convex ℝ B) {H : Finset Shortcut} {p : Point}
    (hp : p ∈ (clippedRegion B H).extremePoints ℝ) (strict : ∀ s ∈ H, p.2 < s.height p.1) :
    p ∈ B.extremePoints ℝ := by
  have orig := (mem_clippedRegion.mp hp.1).1
  refine ⟨orig,?_⟩
  intro a ha b hb hseg
  let f (q : Point) (t : ℝ) := (1-t) • p + t • q
  have cts (q : Point) : Continuous (f q) := by unfold f; fun_prop
  let V := {t : ℝ | ∀ s ∈ H, (f a t).2 < s.height (f a t).1 ∧ (f b t).2 < s.height (f b t).1}
  have isOpenV : IsOpen V := by
    have v_eq : V = (⋂ s ∈ H, {t | (f a t).2 < s.height (f a t).1 ∧ (f b t).2 < s.height (f b t).1}) := by ext; simp [V]
    rw [v_eq]
    exact isOpen_biInter_finset (fun s _ => (isOpen_lt (cts a).snd (s.continuous_height.comp (cts a).fst)).inter
      (isOpen_lt (cts b).snd (s.continuous_height.comp (cts b).fst)))
  have h₀ : 0 ∈ V := by
    intro s hs
    simpa only [f,sub_zero,one_smul,zero_smul,add_zero,and_self] using strict s hs
  obtain ⟨ε,he,hball⟩ := Metric.isOpen_iff.mp isOpenV 0 h₀
  let t := min (ε/2) (1/2)
  have pos : 0 < t := lt_min (by linarith) (by norm_num)
  have one : t ≤ 1 := (min_le_right ..).trans (by norm_num)
  have ht : t ∈ V := hball (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos pos]
    exact (min_le_left ..).trans_lt (by linarith))
  have crop (q : Point) (hq : q ∈ B) : f q t ∈ B :=
    convex orig hq (sub_nonneg.mpr one) pos.le (sub_add_cancel _ _)
  have ca : f a t ∈ clippedRegion B H :=
    mem_clippedRegion.mpr ⟨crop _ ha,fun s hs => (ht s hs).1.le⟩
  have cb : f b t ∈ clippedRegion B H :=
    mem_clippedRegion.mpr ⟨crop _ hb,fun s hs => (ht s hs).2.le⟩
  obtain ⟨u,v,hu,hv,hs,ev⟩ := hseg
  have id₁ := congrArg Prod.fst ev
  have id₂ := congrArg Prod.snd ev
  change u*a.1+v*b.1=p.1 at id₁
  change u*a.2+v*b.2=p.2 at id₂
  have narrow : p ∈ openSegment ℝ (f a t) (f b t) := by
    refine ⟨u,v,hu,hv,hs,Prod.ext ?_ ?_⟩
    · change u*((1-t)*p.1+t*a.1)+v*((1-t)*p.1+t*b.1)=p.1
      linear_combination (1-t)*p.1*hs + t*id₁
    · change u*((1-t)*p.2+t*a.2)+v*((1-t)*p.2+t*b.2)=p.2
      linear_combination (1-t)*p.2*hs + t*id₂
  have eq := hp.2 ca cb narrow
  have l := congrArg Prod.fst eq
  have r := congrArg Prod.snd eq
  change (1-t)*p.1+t*a.1=p.1 at l
  change (1-t)*p.2+t*a.2=p.2 at r
  apply Prod.ext
  · exact (mul_right_inj' pos.ne').mp (by linarith : t*a.1=t*p.1)
  · exact (mul_right_inj' pos.ne').mp (by linarith : t*a.2=t*p.2)

/-- All strict vertices of a region cut by disjoint original-vertex chords
are inherited from the original upper chain. -/
theorem clippedChain_of_vertex_cuts {T : Finset Point} {H : Finset Shortcut}
    (ends : ∀ s ∈ H, s.left ∈ upperVertices T ∧ s.right ∈ upperVertices T)
    (disj : (H : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T))) :
    ClippedChain T H = upperVertices T ∩ clippedRegion (upperClosure T) H := by
  ext p
  constructor
  · intro hp
    refine ⟨?_,hp.1⟩
    by_cases strict : ∀ s ∈ H, p.2 < s.height p.1
    · exact extreme_of_strict_cuts (convex_upperClosure T) hp strict
    push Not at strict
    obtain ⟨s,hs,h⟩ := strict
    have act := h.antisymm ((mem_clippedRegion.mp hp.1).2 s hs)
    have hl := (ends s hs).1
    have hr := (ends s hs).2
    have extent := s.extent_of_vertices hl hr
    have surv := s.extent_survives hs disj
    have dom : p.1 ∈ s.extent (upperClosure T) := by
      change (p.1,s.height p.1) ∈ upperClosure T
      rw [act]
      exact (mem_clippedRegion.mp hp.1).1
    rw [extent] at dom
    have left : s.height s.left.1 = s.left.2 := by simp [Shortcut.height]
    have right : s.height s.right.1 = s.right.2 := by
      simp [Shortcut.height,edgeSlope,div_mul_cancel₀ _ (sub_ne_zero.mpr s.ordered.ne')]
    by_cases leq : p.1 = s.left.1
    · have eq : p = s.left := Prod.ext leq (by rw [← act,leq,left])
      exact eq ▸ hl
    by_cases req : p.1 = s.right.1
    · have eq : p = s.right := Prod.ext req (by rw [← act,req,right])
      exact eq ▸ hr
    have al : s.left.1 ∈ s.extent (clippedRegion (upperClosure T) H) := by rw [surv,extent]; exact ⟨le_rfl,s.ordered.le⟩
    have ar : s.right.1 ∈ s.extent (clippedRegion (upperClosure T) H) := by rw [surv,extent]; exact ⟨s.ordered.le,le_rfl⟩
    change (s.left.1,s.height s.left.1) ∈ clippedRegion (upperClosure T) H at al
    change (s.right.1,s.height s.right.1) ∈ clippedRegion (upperClosure T) H at ar
    rw [left] at al
    rw [right] at ar
    have seg := mem_openSegment_of_edgeHeight (lt_of_le_of_ne dom.1 (Ne.symm leq))
      (lt_of_le_of_ne dom.2 req) act.symm
    exact (leq (congrArg Prod.fst (hp.2 al ar seg).symm)).elim
  · rintro ⟨orig,surv⟩
    exact ⟨surv,fun _ ha _ hb seg => orig.2 (mem_clippedRegion.mp ha).1 (mem_clippedRegion.mp hb).1 seg⟩

namespace MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {M : Finset (MarkerGap S T H)}

/-- The clipped chain has at most two vertices strictly inside each supplied
gap, including those in which no shortcut was necessary. -/
theorem clippedVertices_sparse (disj : (M : Set (MarkerGap S T H)).PairwiseDisjoint slab)
    {m : MarkerGap S T H} (hm : m ∈ M) :
    ∃ L : List Point, L.length ≤ 2 ∧ ∀ p, p ∈ L ↔ p ∈ ClippedChain T (family M) ∧ p.1 ∈ m.slab := by
  let L := m.vertices.filter fun p => decide (p ∈ clippedRegion (upperClosure T) (family M))
  refine ⟨L,family_sparse hm,?_⟩
  have endpts (s : Shortcut) (hs : s ∈ family M) : s.left ∈ upperVertices T ∧ s.right ∈ upperVertices T := by
    obtain ⟨_,_,g,_,_,rfl⟩ := family_certified hs
    exact ⟨g.leftVertex,g.rightVertex⟩
  intro p
  rw [clippedChain_of_vertex_cuts endpts (family_disjoint disj)]
  simp only [L,List.mem_filter,mem_vertices,decide_eq_true_eq,mem_inter_iff]
  tauto

end MarkerGap
end DCH
