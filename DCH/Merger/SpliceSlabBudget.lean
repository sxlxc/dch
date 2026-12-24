module

public import DCH.Merger.SpliceColumnCore
public import DCH.Merger.RenewedSpacing
public import DCH.Merger.EventWork
import Mathlib.Tactic

/-! The first-phase split array extends from the nearest surviving
old marker on the left of the edit to the first one on the right.
Aggressive old spacing bounds both untouched parts by four columns
apiece. The central part is bounded by the caller's actual splice. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.SpliceView
open Set Overlay
open scoped Classical

def Spaced (S : Finset Point) (H : Finset Shortcut) (E : Finset Point) : Prop :=
  ∀ a∈ClippedChain S H, ∀ b∈ClippedChain S H, ∀ c∈ClippedChain S H, ∀ d∈ClippedChain S H, ∀ e∈ClippedChain S H,
    a.1<b.1 → b.1<c.1 → c.1<d.1 → d.1<e.1 → (∃ z∈E, z.1≤a.1) → (∃ z∈E, e.1≤z.1) → ∃ z∈E, z.1∈Icc a.1 e.1

theorem renewed_spaced {S T : Finset Point} {H : Finset Shortcut} {G : Finset (MarkerGap S T H)} {E : Finset Point}
    (covers : MarkerGap.Covers G E)
    (disjoint : (MarkerGap.renewed G E : Set Shortcut).PairwiseDisjoint (fun h => h.extent (upperClosure T)))
    (outside : ∀ m∈G, ∀ z∈E, z.1∉m.slab) : Spaced T (MarkerGap.renewed G E) E := by
  intro a va b vb c vc d vd e ve ab bc cd de left right
  exact MarkerGap.renewed_four_columns covers disjoint outside va vb vc vd ve ab bc cd de left right

theorem length_le_four {Q : List Point} (sort : Q.Pairwise fun a b => a.1<b.1)
    (no : ∀ a∈Q, ∀ b∈Q, ∀ c∈Q, ∀ d∈Q, ∀ e∈Q, a.1<b.1 → b.1<c.1 → c.1<d.1 → d.1<e.1 → False) : Q.length≤4 := by
  by_contra! lt
  have h (i : ℕ) (hi : i≤4) : i<Q.length := by omega
  have inc (i j : ℕ) (le : i<j) (j4 : j≤4) : (Q[i]'(h i (by omega))).1 < (Q[j]'(h j j4)).1 :=
    List.pairwise_iff_getElem.mp sort i j _ _ le
  exact no Q[0] (List.getElem_mem _) Q[1] (List.getElem_mem _) Q[2] (List.getElem_mem _) Q[3] (List.getElem_mem _) Q[4] (List.getElem_mem _)
    (inc 0 1 (by decide) (by decide)) (inc 1 2 (by decide) (by decide)) (inc 2 3 (by decide) (by decide)) (inc 3 4 (by decide) (by decide))

theorem wing_bound {S : Finset Point} {H : Finset Shortcut} {E : Finset Point} (spacing : Spaced S H E) (xs : List Point)
    (sort : xs.Pairwise fun a b => a.1<b.1) {lo hi : ℝ}
    (stable : ∀ x∈xs, x.1∈Ioo lo hi → x∈ClippedChain S H)
    (left : ∃ z∈E, z.1≤lo) (right : ∃ z∈E, hi≤z.1) (none_ : ∀ z∈E, z.1∉Ioo lo hi) :
    (xs.filter fun x => decide (x.1∈Ioo lo hi)).length≤4 := by
  let Q := xs.filter fun x => decide (x.1∈Ioo lo hi)
  have inQ (z : Point) (hz : z∈Q) : z∈xs ∧ z.1∈Ioo lo hi := by simpa [Q] using hz
  apply length_le_four (sort.filter _)
  intro a ha b hb c hc d hd e he ab bc cd de
  have mt (z : Point) (h : z∈Q) := stable z (inQ z h).1 (inQ z h).2
  obtain ⟨l,hl,ll⟩ := left
  obtain ⟨r,hr,rr⟩ := right
  obtain ⟨z,hz,between⟩ := spacing a (mt a ha) b (mt b hb) c (mt c hc) d (mt d hd) e (mt e he) ab bc cd de
    ⟨l,hl,ll.trans (inQ a ha).2.1.le⟩ ⟨r,hr,(inQ e he).2.2.le.trans rr⟩
  exact none_ z hz ⟨(inQ a ha).2.1.trans_le between.1,between.2.trans_lt (inQ e he).2.2⟩

theorem list_size {xs ys : List Point} (nd : xs.Nodup) (sub : xs⊆ys) : xs.length≤ys.length := by
  rw [←List.toFinset_card_of_nodup nd]
  exact (Finset.card_le_card (fun _ h => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp h)))).trans (List.toFinset_card_le _)

theorem slab_columns {T U : Finset Point} {v : SpliceView} {H : Finset Shortcut} {E : Finset Point}
    (hv : v.Valid T U) (a : AnchorOwners v) (owners : a.Correct H) (shrinks : upperClosure U⊆upperClosure T)
    (dis : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) (spacing : Spaced T H E)
    {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (leftMark : ∃ z∈E, z.1≤l.1) (rightMark : ∃ z∈E, r.1≤z.1) :
    ∃ p∈E, ∃ q∈E, p.1≤l.1 ∧ r.1≤q.1 ∧
      (∀ z∈E, z.1≤l.1 → z.1≤p.1) ∧ (∀ z∈E, r.1≤z.1 → q.1≤z.1) ∧
      openColumns (UpperChain (discretize U H)) p.1 q.1≤6*(v.fresh.length+2)+8 := by
  obtain ⟨p,prior,before⟩ := (E.filter fun z : Point => z.1≤l.1).exists_max_image Prod.fst (Finset.filter_nonempty_iff.mpr leftMark)
  obtain ⟨q,after_,past⟩ := (E.filter fun z : Point => r.1≤z.1).exists_min_image Prod.fst (Finset.filter_nonempty_iff.mpr rightMark)
  obtain ⟨pm,pl⟩ := Finset.mem_filter.mp prior
  obtain ⟨qm,rq⟩ := Finset.mem_filter.mp after_
  have max_ (z : Point) (mem : z∈E) (ok : z.1≤l.1) := before z (Finset.mem_filter.mpr ⟨mem,ok⟩)
  have min_ (z : Point) (mem : z∈E) (ok : r.1≤z.1) := past z (Finset.mem_filter.mpr ⟨mem,ok⟩)
  refine ⟨p,pm,q,qm,pl,rq,max_,min_,?_⟩
  let xs := UpperChain (discretize U H)
  have sort := upperChain_increasing (discretize U H)
  have nd : xs.Nodup := sort.imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  have lr : l.1<r.1 := by
    have pair := hv.before.increasing
    simp only [oldList,left,right,Option.toList_some,List.append_assoc,List.singleton_append] at pair
    exact (List.pairwise_cons.mp (List.pairwise_append.mp pair).2.1).1 r (by simp)
  have old (z : Point) (mem : z∈xs) (off : v.Outside z.1) : z∈ClippedChain T H := by
    apply (hv.outside_vertex H off).mpr
    simpa only [ClippedChain,upperVertices,discretize_exact] using mem_upperChain.mp mem
  let lo := xs.filter fun z => decide (z.1∈Ioo p.1 l.1)
  let mid := xs.filter fun z => decide (z.1∈Icc l.1 r.1)
  let hi := xs.filter fun z => decide (z.1∈Ioo r.1 q.1)
  have smallL : lo.length≤4 := wing_bound spacing xs sort (fun z mem range => old z mem (.inl ⟨l,left,range.2⟩))
    ⟨p,pm,le_rfl⟩ ⟨q,qm,lr.le.trans rq⟩ (fun z mem hb => hb.1.not_ge (max_ _ mem hb.2.le))
  have smallR : hi.length≤4 := wing_bound spacing xs sort (fun z mem range => old z mem (.inr ⟨r,right,range.1⟩))
    ⟨p,pm,pl.trans lr.le⟩ ⟨q,qm,le_rfl⟩ (fun z mem hb => hb.2.not_ge (min_ _ mem hb.1.le))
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

end DCH.Merger.SpliceView
