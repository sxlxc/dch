module

public import DCH.Merger.ExteriorTiling
import Mathlib.Tactic

/-! Use the actual outer tips and a maximal list of point certificates to
shorten a containing outer chain, including both unbounded end streaks.
The physical tips used to bound the finite scans are excluded from the
reported equality/ray witnesses. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Exterior
open Set Overlay MarkerGap
open scoped Classical
variable {S T : Finset Point}
local notation "C" => PointCertificate S T ∅
local notation "G" => MarkerGap S T ∅
local notation "B" => clippedRegion (upperClosure T) (∅ : Finset Shortcut)

theorem segment_column {a b q : Point} (le : a.1 ≤ b.1) (h : q ∈ segment ℝ a b) : q.1 ∈ Icc a.1 b.1 := by
  obtain ⟨u,v,hu,hv,e,rfl⟩ := h
  change a.1 ≤ u*a.1+v*b.1 ∧ u*a.1+v*b.1 ≤ b.1
  constructor
  · calc
      a.1 = u*a.1+v*a.1 := by rw [←add_mul,e,one_mul]
      _ ≤ _ := by gcongr
  · calc
      _ ≤ u*b.1+v*b.1 := by gcongr
      _ = b.1 := by rw [←add_mul,e,one_mul]

/-- Run the finite chain scan on a proved tiling. The only geometric
inputs to the algorithm are the columns, the original outer chain, and
the visible marker coordinates. -/
theorem scan_tiling {l r : Point} (V : List Selected) (gs : List G)
    (tile : ColumnTiling l.1 r.1 (gapColumns l.1 r.1 V))
    (coords : gs.map (fun g => (g.lo.1,g.hi.1))=gapColumns l.1 r.1 V)
    (front : ∀ q ∈ streakMarkers l r V, q ∈ frontier B) :
    let run := MarkerGap.scan (gapColumns l.1 r.1 V) (UpperChain T)
    let K := run.1.toFinset
    run.2 ≤ 2*(UpperChain T).length+3*(2*V.length+1) ∧
    (∀ k ∈ K, k.effective T ∧ k.Local (upperClosure S) (upperClosure T)) ∧
    (K : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)) ∧
    ∀ (ab bc cd de : SupportedEdge (clippedRegion (upperClosure T) K)), ab.b=bc.a → bc.b=cd.a → cd.b=de.a →
      bc.a ∈ ClippedChain T K → bc.b ∈ ClippedChain T K → cd.b ∈ ClippedChain T K →
      l.1 ≤ bc.a.1 → cd.b.1 ≤ r.1 →
      ∃ q ∈ streakMarkers l r V, q ∈ segment ℝ bc.a bc.b ∨ q ∈ segment ℝ cd.a cd.b := by
  have ord := List.pairwise_map.mp (coords ▸ tile.ordered)
  have width (g : G) (hg : g ∈ gs) : g.lo.1 ≤ g.hi.1 :=
    (tile.member (coords ▸ List.mem_map_of_mem (f:=fun j : G => (j.lo.1,j.hi.1)) hg)).2.1
  have result := scan_correct gs ord width
  rw [coords] at result
  have len : gs.length=2*V.length+1 := (List.length_map (fun g : G => (g.lo.1,g.hi.1))).symm.trans
    ((congrArg List.length coords).trans (gapColumns_length ..))
  dsimp only
  rw [result.1]
  have sep := disjoint_of_ordered ord
  let E := streakMarkers l r V
  have ends := streakMarkers_ends l r V
  have cover := tile.covers E ends (fun _ hg => coords ▸ hg)
  have marker (q : Point) (hq : q ∈ E) : q ∈ frontier (clippedRegion (upperClosure T) (family gs.toFinset)) := by
    have ep := (ends q.1).mp ⟨q,hq,rfl⟩
    have keep := frontier_at_marker (M:=gs.toFinset) (front q hq) (by
      intro g hg
      exact outside_gap tile.ordered (fun c hc => (tile.member hc).2.1) ep
        (coords ▸ List.mem_map_of_mem (f:=fun j : G => (j.lo.1,j.hi.1)) (List.mem_toFinset.mp hg)))
    simpa using keep
  exact ⟨len ▸ result.2,fun _ h => family_local h,family_disjoint sep,fun ab bc cd de c d e b1 b2 b3 left right =>
    four_segments cover sep marker ab bc cd de c d e b1 b2 b3 ⟨l,by simp [E,streakMarkers],left⟩ ⟨r,by simp [E,streakMarkers],right⟩⟩

def shorten (A outer : List Point) : Option (List Selected × List Shortcut) × ℕ :=
  let (records,k) := initializeSelected A outer
  match records,endpoint outer true,endpoint outer false with
  | some V,some l,some r =>
    let run := MarkerGap.scan (gapColumns l.1 r.1 V) outer
    (some (V,run.1),k+outer.length+4+2*V.length+run.2)
  | _,_,_ => (none,k+outer.length+4)

theorem shorten_enclosed {A B' : List Point} (legal : (Inputs.mk A B').Legal) (nonempty : A ≠ [])
    (inside : ∀ z ∈ A, z ∈ interior (upperClosure B'.toFinset)) :
    ∃ V K, (shorten A B').1=some (V,K) ∧ (shorten A B').2 ≤ 34*(A.length+B'.length)+8 ∧
      (∃ Q : List (PointCertificate A.toFinset B'.toFinset ∅), PointCertificate.Maximal Q.toFinset ∧ V=Q.map Selected.ofCertificate) ∧
      (∀ k ∈ K, k.effective B'.toFinset ∧ k.Local (upperClosure A.toFinset) (upperClosure B'.toFinset)) ∧
      (K.toFinset : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure B'.toFinset)) ∧
      ∀ (ab bc cd de : SupportedEdge (clippedRegion (upperClosure B'.toFinset) K.toFinset)), ab.b=bc.a → bc.b=cd.a → cd.b=de.a →
        bc.a ∈ ClippedChain B'.toFinset K.toFinset → bc.b ∈ ClippedChain B'.toFinset K.toFinset → cd.b ∈ ClippedChain B'.toFinset K.toFinset →
        ∃ s ∈ V, (s.left ∈ segment ℝ bc.a bc.b ∨ s.left ∈ segment ℝ cd.a cd.b) ∨
          (s.right ∈ segment ℝ bc.a bc.b ∨ s.right ∈ segment ℝ cd.a cd.b) := by
  let S := A.toFinset
  let T := B'.toFinset
  have ha : A=UpperChain S := legal.1
  have hb : B'=UpperChain T := legal.2
  let u := A.head nonempty
  have um := A.head_mem nonempty
  have inn := (interior_iff_roof.mp (inside u um)).1
  obtain ⟨_,x,hx,_⟩ := inn
  change x ∈ UpperChain T at hx
  have bne : B' ≠ [] := List.ne_nil_of_mem (show x ∈ B' from hb ▸ hx)
  let l := B'.head bne
  let r := B'.getLast bne
  have endL : endpoint B' true=some l := List.head?_eq_some_head bne
  have endR : endpoint B' false=some r := List.getLast?_eq_some_getLast bne
  have lc : endpoint (UpperChain T) true=some l := hb ▸ endL
  have rc : endpoint (UpperChain T) false=some r := hb ▸ endR
  have uc : endpoint (UpperChain S) true=some u := ha ▸ (List.head?_eq_some_head nonempty : A.head?=some u)
  have vc : endpoint (UpperChain S) false=some (A.getLast nonempty) := ha ▸ (List.getLast?_eq_some_getLast nonempty)
  obtain ⟨Q,maxim,sel,w,sort,len⟩ := initializeSelected_full legal
  let V := Q.map Selected.ofCertificate
  obtain ⟨tile,gs,coords⟩ := enclosed_tiling Q maxim sort lc rc uc vc (fun z hz => by
    simpa [clippedRegion] using inside z (ha ▸ mem_upperChain.mpr hz))
  have front (q : Point) (hq : q ∈ streakMarkers l r V) : q ∈ frontier (clippedRegion (upperClosure T) ∅) := by
    simp only [streakMarkers,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,List.mem_toFinset,List.mem_map,V] at hq
    rcases hq with ((rfl|rfl)|⟨_,⟨c,_,rfl⟩,rfl⟩)|⟨_,⟨c,_,rfl⟩,rfl⟩
    exacts [tip_front ((endpoint_spec ..).mp lc).1,tip_front ((endpoint_spec ..).mp rc).1,c.leftExit,c.rightExit]
  have ⟨cost,local_,dis,spacing⟩ := scan_tiling V gs tile coords front
  rw [←hb] at cost local_ dis spacing
  let run := MarkerGap.scan (gapColumns l.1 r.1 V) B'
  have eq : (shorten A B').1=some (V,run.1) := by simp [shorten,sel,endL,endR,run,V]
  have time : (shorten A B').2 ≤ 34*(A.length+B'.length)+8 := by
    simp only [shorten,sel,endL,endR]
    change (initializeSelected A B').2+B'.length+4+2*V.length+run.2 ≤ _
    change run.2 ≤ _ at cost
    have n : V.length ≤ A.length := by simpa [V] using len
    omega
  refine ⟨V,run.1,eq,time,⟨Q,maxim,rfl⟩,fun _ h => local_ _ (List.mem_toFinset.mpr h),dis,?_⟩
  intro ab bc cd de e1 e2 e3 j1 j2 j3
  have bounds (q : Point) (mem : q ∈ clippedRegion (upperClosure T) run.1.toFinset) : l.1 ≤ q.1 ∧ q.1 ≤ r.1 := by
    obtain ⟨⟨a,ha,al⟩,b,hb,br⟩ := (closure_iff_roof.mp mem.1).1
    exact ⟨(((endpoint_spec ..).mp lc).2 a (upperVertices_subset _ (mem_upperChain.mp ha))).trans al,
      br.trans (((endpoint_spec ..).mp rc).2 b (upperVertices_subset _ (mem_upperChain.mp hb)))⟩
  have low := ((bounds ab.a ab.leftMem).1.trans_lt ab.ordered).trans_eq (congrArg Prod.fst e1)
  have high := (congrArg Prod.fst e3).trans_lt (de.ordered.trans_le (bounds de.b de.rightMem).2)
  obtain ⟨q,hq,hits⟩ := spacing ab bc cd de e1 e2 e3 j1 j2 j3 low.le high.le
  have left : l.1 < q.1 ∧ q.1 < r.1 := by
    rcases hits with h|h
    · have m := segment_column bc.ordered.le h
      exact ⟨low.trans_le m.1,m.2.trans_lt ((congrArg Prod.fst e2).trans_lt (cd.ordered.trans high))⟩
    · have m := segment_column cd.ordered.le h
      exact ⟨((low.trans bc.ordered).trans_eq (congrArg Prod.fst e2)).trans_le m.1,m.2.trans_lt high⟩
  simp only [streakMarkers,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,List.mem_toFinset,List.mem_map] at hq
  rcases hq with ((rfl|rfl)|⟨s,hs,rfl⟩)|⟨s,hs,rfl⟩
  · exact left.1.false.elim
  · exact left.2.false.elim
  · exact ⟨s,hs,.inl hits⟩
  · exact ⟨s,hs,.inr hits⟩

end DCH.Merger.Exterior
