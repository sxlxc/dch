module

public import DCH.Merger.MarkerDensity
import Mathlib.Tactic

/-! Permit a surviving selected site's origin to lie before or after its
facing ray exit. Only the small number of old markers encountered in
these exterior wings affects the packet array size. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.SpliceView
open Set Overlay
open scoped Classical

theorem extended_columns_on {A : Set ℝ} {T U : Finset Point} {v : SpliceView} {H : Finset Shortcut} {E : Finset Point}
    (hv : v.Valid T U) (a : AnchorOwners v) (owners : a.Correct H) (shrinks : upperClosure U⊆upperClosure T)
    (dis : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) (spacing : SpacedOn T H E A)
    {p q l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (regionL : Ioo p.1 l.1 ⊆ A) (regionR : Ioo r.1 q.1 ⊆ A)
    (leftP : ∃ z∈E, z.1≤p.1) (rightL : ∃ z∈E, l.1≤z.1) (leftR : ∃ z∈E, z.1≤r.1) (rightQ : ∃ z∈E, q.1≤z.1) :
    openColumns (UpperChain (discretize U H)) p.1 q.1 ≤ 6*(v.fresh.length+2)+8+5*(markerCount E p.1 l.1+markerCount E r.1 q.1) := by
  let xs := UpperChain (discretize U H)
  have sort := upperChain_increasing (discretize U H)
  have nd : xs.Nodup := sort.imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  have old (z : Point) (mem : z∈xs) (off : v.Outside z.1) : z∈ClippedChain T H := by
    apply (hv.outside_vertex H off).mpr
    simpa only [ClippedChain,upperVertices,discretize_exact] using mem_upperChain.mp mem
  let lo := xs.filter fun z => decide (z.1∈Ioo p.1 l.1)
  let mid := xs.filter fun z => decide (z.1∈Icc l.1 r.1)
  let hi := xs.filter fun z => decide (z.1∈Ioo r.1 q.1)
  have wing (ys : List Point) {x y : ℝ} (sortY : ys.Pairwise fun a b => a.1<b.1)
      (range : ∀ z∈ys, z.1∈Ioo x y) (vert : ∀ z∈ys, z∈ClippedChain T H)
      (left : ∃ z∈E, z.1≤x) (right : ∃ z∈E, y≤z.1) (region : Ioo x y ⊆ A) :=
    marker_density_on spacing ys region sortY range vert left right
  have loData (z : Point) (h : z∈lo) : z∈xs ∧ z.1∈Ioo p.1 l.1 := by simpa only [lo,List.mem_filter,decide_eq_true_eq] using h
  have hiData (z : Point) (h : z∈hi) : z∈xs ∧ z.1∈Ioo r.1 q.1 := by simpa only [hi,List.mem_filter,decide_eq_true_eq] using h
  have smallL := wing lo (sort.filter _) (fun z h => (loData z h).2)
    (fun z h => old z (loData z h).1 (.inl ⟨l,left,(loData z h).2.2⟩)) leftP rightL regionL
  have smallR := wing hi (sort.filter _) (fun z h => (hiData z h).2)
    (fun z h => old z (hiData z h).1 (.inr ⟨r,right,(hiData z h).2.1⟩)) leftR rightQ regionR
  obtain ⟨central,capacity⟩ := a.columns owners hv shrinks dis
  have cut : mid.length≤a.array.1.length := list_size (nd.filter _) (fun z hz => by
    obtain ⟨mem,range⟩ : z∈xs ∧ z.1∈Icc l.1 r.1 := by simpa [mid] using hz
    exact central z mem (anchor_spans left right range))
  let full := xs.filter fun z => decide (z.1∈Ioo p.1 q.1)
  have total : full.length≤(lo++mid++hi).length := list_size (nd.filter _) (fun z hz => by
    obtain ⟨mem,bounds⟩ : z∈xs ∧ z.1∈Ioo p.1 q.1 := by simpa [full] using hz
    by_cases L : z.1<l.1
    · exact List.mem_append_left _ (List.mem_append_left _ (by simpa [lo] using And.intro mem ⟨bounds.1,L⟩))
    · by_cases R : r.1<z.1
      · exact List.mem_append_right _ (by simpa [hi] using And.intro mem ⟨R,bounds.2⟩)
      · exact List.mem_append_left _ (List.mem_append_right _ (by simpa [mid] using And.intro mem ⟨le_of_not_gt L,le_of_not_gt R⟩)))
  have count : openColumns xs p.1 q.1=full.length := List.countP_eq_length_filter
  simp only [List.length_append] at total
  rw [show UpperChain (discretize U H)=xs from rfl,count]
  omega

theorem extended_columns {T U : Finset Point} {v : SpliceView} {H : Finset Shortcut} {E : Finset Point}
    (hv : v.Valid T U) (a : AnchorOwners v) (owners : a.Correct H) (shrinks : upperClosure U⊆upperClosure T)
    (dis : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) (spacing : Spaced T H E)
    {p q l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (leftP : ∃ z∈E, z.1≤p.1) (rightL : ∃ z∈E, l.1≤z.1) (leftR : ∃ z∈E, z.1≤r.1) (rightQ : ∃ z∈E, q.1≤z.1) :
    openColumns (UpperChain (discretize U H)) p.1 q.1 ≤ 6*(v.fresh.length+2)+8+5*(markerCount E p.1 l.1+markerCount E r.1 q.1) :=
  extended_columns_on (A:=Set.univ) hv a owners shrinks dis spacing.on left right
    (Set.subset_univ _) (Set.subset_univ _) leftP rightL leftR rightQ

end DCH.Merger.SpliceView
