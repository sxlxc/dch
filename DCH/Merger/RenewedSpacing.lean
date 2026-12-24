module

public import DCH.Merger.GuardedCuts
import Mathlib.Tactic

/-! # Spacing of a restored shortcut family

A retained cut enters a marker gap from one of its ends. With clipped
vertices on both sides inside the gap, a vertex cannot belong to such a
cut. Three such interior vertices would force an effective new shortcut
to remove the middle one.
-/

@[expose] public section
noncomputable section
namespace DCH
open Set
open scoped Classical

private theorem clipped_top {T : Finset Point} {K : Finset Shortcut} {p : Point}
    (hp : p ∈ ClippedChain T K) {y : ℝ} (hy : (p.1,y) ∈ clippedRegion (upperClosure T) K) : y ≤ p.2 := by
  by_contra! lt
  have low : (p.1,2*p.2-y) ∈ clippedRegion (upperClosure T) K := clipped_below hp.1 rfl (by linarith)
  have seg : p ∈ openSegment ℝ (p.1,y) (p.1,2*p.2-y) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext <;> simp <;> ring
  exact lt.ne' (congrArg Prod.snd (hp.2 hy low seg))

/-- A strict clipped vertex cannot occur in the open interior of the
surviving face of a shortcut, including shortcuts with moved endpoints. -/
theorem Shortcut.no_vertex_between {T : Finset Point} {K : Finset Shortcut}
    {s : Shortcut} (hs : s ∈ K) (disj : (K : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T)))
    {p : Point} (hp : p ∈ ClippedChain T K) {x y : ℝ}
    (hx : x ∈ s.extent (upperClosure T)) (hy : y ∈ s.extent (upperClosure T))
    (before : x < p.1) (after : p.1 < y) : False := by
  have surv := s.extent_survives hs disj
  rw [← surv] at hx hy
  let a : Point := (x,s.height x)
  let b : Point := (y,s.height y)
  have va : a ∈ clippedRegion (upperClosure T) K := hx
  have vb : b ∈ clippedRegion (upperClosure T) K := hy
  have ltxy := before.trans after
  have slope : edgeSlope a b = edgeSlope s.left s.right := by
    dsimp [edgeSlope,a,b,Shortcut.height]
    field_simp [(sub_ne_zero.mpr ltxy.ne'),(sub_ne_zero.mpr s.ordered.ne')]
    ring
  have he (z : ℝ) : edgeHeight a b z = s.height z := by
    unfold edgeHeight
    rw [slope]
    dsimp [a,Shortcut.height]
    ring
  let u : Point := (p.1,s.height p.1)
  have us : u ∈ openSegment ℝ a b := mem_openSegment_of_edgeHeight before after (he _).symm
  have vu := (convex_clippedRegion (convex_upperClosure T) K).segment_subset va vb (openSegment_subset_segment ℝ _ _ us)
  have eq := (clipped_top hp vu).antisymm ((mem_clippedRegion.mp hp.1).2 _ hs)
  have same : u = p := Prod.ext rfl eq
  exact before.ne (congrArg Prod.fst (hp.2 va vb (same ▸ us)))

namespace MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {G : Finset (MarkerGap S T H)} {E : Finset Point}

private theorem unguarded_middle {m : MarkerGap S T H}
    (markers : ∀ q ∈ E, q.1 ∉ m.slab)
    (disj : (renewed G E : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T)))
    {a b c : Point} (va : a ∈ ClippedChain T (renewed G E)) (vc : c ∈ ClippedChain T (renewed G E))
    (ab : a.1 < b.1) (bc : b.1 < c.1) (left : m.lo.1 < a.1) (right : c.1 < m.hi.1) :
    ∀ k ∈ guarded T H E, b.1 ∉ k.extent (upperClosure T) := by
  intro k hk hit
  obtain ⟨_,q,qE,hq⟩ := Finset.mem_filter.mp hk
  have member : k ∈ renewed G E := Finset.mem_union_left _ hk
  rcases le_or_gt q.1 m.lo.1 with before | before
  · exact k.no_vertex_between member disj va hq hit (before.trans_lt left) ab
  · have after : m.hi.1 ≤ q.1 := le_of_not_gt (fun lt => markers q qE ⟨before,lt⟩)
    exact k.no_vertex_between member disj vc hit hq bc (right.trans_le after)

private theorem original_away_from_guards
    (disj : (renewed G E : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T)))
    {p : Point} (hp : p ∈ ClippedChain T (renewed G E))
    (safe : ∀ k ∈ guarded T H E, p.1 ∉ k.extent (upperClosure T)) : p ∈ upperVertices T := by
  let R := guarded T H E
  let N := G.biUnion (fun m => (m.guardedCut R).toFinset)
  have sub : N ⊆ renewed G E := Finset.subset_union_right
  have endpts (k : Shortcut) (hk : k ∈ N) : k.left ∈ upperVertices T ∧ k.right ∈ upperVertices T := by
    obtain ⟨m,_,hh⟩ := Finset.mem_biUnion.mp hk
    have eq : cutRun (m.eligible R) = some k := by simpa [guardedCut] using hh
    have order : (m.eligible R).Pairwise (fun a b => a.1 < b.1) := ((upperChain_increasing T).filter _).filter _
    have defn := cutRun_bounds _ order
    rw [eq] at defn
    exact ⟨(mem_vertices.mp (List.mem_filter.mp defn.left).1).1,(mem_vertices.mp (List.mem_filter.mp defn.right).1).1⟩
  have commute : clippedRegion (clippedRegion (upperClosure T) N) R = clippedRegion (upperClosure T) (renewed G E) := by
    ext v
    simp only [mem_clippedRegion,renewed,Finset.mem_union,N,R]
    grind
  have strict (k : Shortcut) (hk : k ∈ R) : p.2 < k.height p.1 := by
    by_contra! h
    obtain ⟨y,hy,yin⟩ := (mem_clippedRegion.mp hp.1).1
    exact safe k hk ⟨y,h.trans hy,yin⟩
  have extp := extreme_of_strict_cuts (convex_clippedRegion (convex_upperClosure T) N) (commute ▸ hp) strict
  change p ∈ ClippedChain T N at extp
  rw [clippedChain_of_vertex_cuts endpts (fun _ ha _ hb ne => disj (sub ha) (sub hb) ne)] at extp
  exact extp.1

/-- Five strict vertices cannot all lie in an open gap after shortcut
renewal. This includes both cutting points of the retained boundary shortcuts. -/
theorem renewed_gap_spacing {m : MarkerGap S T H} (hm : m ∈ G)
    (disj : (renewed G E : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T)))
    (outside : ∀ q ∈ E, q.1 ∉ m.slab) {a b c d e : Point}
    (va : a ∈ ClippedChain T (renewed G E)) (vb : b ∈ ClippedChain T (renewed G E))
    (vc : c ∈ ClippedChain T (renewed G E)) (vd : d ∈ ClippedChain T (renewed G E))
    (ve : e ∈ ClippedChain T (renewed G E))
    (ab : a.1 < b.1) (bc : b.1 < c.1) (cd : c.1 < d.1) (de : d.1 < e.1) :
    ¬ (m.lo.1 < a.1 ∧ e.1 < m.hi.1) := by
  rintro ⟨lo,hi⟩
  let R := guarded T H E
  have mem {p : Point} (hp : p ∈ ClippedChain T (renewed G E)) (l : a.1 < p.1) (r : p.1 < e.1) :
      p ∈ m.eligible R := by
    have safe := unguarded_middle outside disj va ve l r lo hi
    refine List.mem_filter.mpr ⟨mem_vertices.mpr ⟨original_away_from_guards disj hp safe,lo.trans l,r.trans hi⟩,?_⟩
    exact decide_eq_true safe
  have hb := mem vb ab ((bc.trans cd).trans de)
  have hc := mem vc (ab.trans bc) (cd.trans de)
  have hd := mem vd ((ab.trans bc).trans cd) de
  have props := guardedCut_spec m E outside
  change (match m.guardedCut R with | none => _ | some _ => _) at props
  cases eq : m.guardedCut R with
  | none =>
    rw [eq] at props
    have nd : ({b,c,d} : Finset Point).card = 3 := by
      have h₁ : b ≠ c := fun h => bc.ne (congrArg Prod.fst h)
      have h₂ : b ≠ d := fun h => (bc.trans cd).ne (congrArg Prod.fst h)
      have h₃ : c ≠ d := fun h => cd.ne (congrArg Prod.fst h)
      simp [h₁,h₂,h₃]
    have subset : ({b,c,d} : Finset Point) ⊆ (m.eligible R).toFinset := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,List.mem_toFinset]
      exact ⟨hb,hc,hd⟩
    have bound := (Finset.card_le_card subset).trans (List.toFinset_card_le _)
    change (m.eligible R).length ≤ 2 at props
    omega
  | some k =>
    rw [eq] at props
    have defn := props.1
    have vleft := (mem_vertices.mp (List.mem_filter.mp defn.left).1).1
    have vright := (mem_vertices.mp (List.mem_filter.mp defn.right).1).1
    have hmid := (mem_vertices.mp (List.mem_filter.mp hc).1).1
    have member : k ∈ renewed G E := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m,hm,by simpa using eq⟩)
    have above := (k.cut_vertices vleft vright hmid).mpr
      ⟨(defn.bounds b hb).1.trans_lt bc,cd.trans_le (defn.bounds d hd).2⟩
    exact above (mem_clippedRegion.mpr ⟨(mem_clippedRegion.mp vc.1).1,by simpa using (mem_clippedRegion.mp vc.1).2 k member⟩)

/-- Four consecutive edges between bounding markers straddle a marked column
after deleting unlinked old shortcuts and repairing each adjacent marker gap. -/
theorem renewed_four_columns (covers : Covers G E)
    (disj : (renewed G E : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T)))
    (outside : ∀ m ∈ G, ∀ q ∈ E, q.1 ∉ m.slab) {a b c d e : Point}
    (va : a ∈ ClippedChain T (renewed G E)) (vb : b ∈ ClippedChain T (renewed G E))
    (vc : c ∈ ClippedChain T (renewed G E)) (vd : d ∈ ClippedChain T (renewed G E))
    (ve : e ∈ ClippedChain T (renewed G E))
    (ab : a.1 < b.1) (bc : b.1 < c.1) (cd : c.1 < d.1) (de : d.1 < e.1)
    (left : ∃ l ∈ E, l.1 ≤ a.1) (right : ∃ r ∈ E, e.1 ≤ r.1) :
    ∃ q ∈ E, q.1 ∈ Icc a.1 e.1 := by
  by_contra! miss
  obtain ⟨l,hl,hmax⟩ := (E.filter (fun q => q.1 ≤ a.1)).exists_max_image Prod.fst
    (Finset.filter_nonempty_iff.mpr left)
  obtain ⟨r,hr,hmin⟩ := (E.filter (fun q => e.1 ≤ q.1)).exists_min_image Prod.fst
    (Finset.filter_nonempty_iff.mpr right)
  obtain ⟨hl,la⟩ := Finset.mem_filter.mp hl
  obtain ⟨hr,er⟩ := Finset.mem_filter.mp hr
  have ae := ((ab.trans bc).trans cd).trans de
  have lo : l.1 < a.1 := lt_of_le_of_ne la (fun eq => miss l hl ⟨eq.ge,eq ▸ ae.le⟩)
  have hi : e.1 < r.1 := lt_of_le_of_ne er (fun eq => miss r hr ⟨eq ▸ ae.le,eq.ge⟩)
  have adj (q : Point) (hq : q ∈ E) (bt : q.1 ∈ Ioo l.1 r.1) : False := by
    by_cases le : q.1 ≤ a.1
    · exact bt.1.not_ge (hmax q (Finset.mem_filter.mpr ⟨hq,le⟩))
    by_cases ge : e.1 ≤ q.1
    · exact bt.2.not_ge (hmin q (Finset.mem_filter.mpr ⟨hq,ge⟩))
    exact miss q hq ⟨le_of_not_ge le,le_of_not_ge ge⟩
  obtain ⟨m,hm,ml,mr⟩ := covers _ hl _ hr ((lo.trans ae).trans hi) adj
  exact renewed_gap_spacing hm disj (outside m hm) va vb vc vd ve ab bc cd de ⟨ml ▸ lo,mr ▸ hi⟩

end MarkerGap
end DCH
