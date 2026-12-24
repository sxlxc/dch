module

public import DCH.Merger.RenewedSpacing
import Mathlib.Tactic

/-! # Recovering adjacent shortcut gaps from equality and selected markers

Coincident marker abscissae are deduplicated. Adjacent columns have disjoint
open slabs and contain no protected marker. Between selected origins in an
interior streak the gap witnesses follow from maximality.
-/

@[expose] public section
noncomputable section
namespace DCH.MarkerGap
open Set
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut}

/-- A single witness per pair of consecutive distinct columns suffices even
when several recorded markers lie on the same vertical side. -/
theorem assemble (E : Finset Point)
    (witness : ∀ p ∈ E, ∀ q ∈ E, p.1 < q.1 → (∀ t ∈ E, t.1 ∉ Ioo p.1 q.1) →
      ∃ m : MarkerGap S T H, m.lo.1 = p.1 ∧ m.hi.1 = q.1) :
    ∃ G : Finset (MarkerGap S T H), Covers G E ∧ (G : Set (MarkerGap S T H)).PairwiseDisjoint slab ∧
      ∀ m ∈ G, ∀ q ∈ E, q.1 ∉ m.slab := by
  let X := E.image Prod.fst
  let P := (X.product X).filter (fun w => w.1 < w.2 ∧ ∀ z ∈ X, z ∉ Ioo w.1 w.2)
  have data (i : {w // w ∈ P}) : (i.val.1 ∈ X ∧ i.val.2 ∈ X) ∧
      i.val.1 < i.val.2 ∧ ∀ z ∈ X, z ∉ Ioo i.val.1 i.val.2 := by
    obtain ⟨w,h⟩ := Finset.mem_filter.mp i.property
    exact ⟨Finset.mem_product.mp w,h⟩
  have has (i : {w // w ∈ P}) : ∃ m : MarkerGap S T H, m.lo.1 = i.val.1 ∧ m.hi.1 = i.val.2 := by
    obtain ⟨⟨ha,hb⟩,ord,adj⟩ := data i
    obtain ⟨p,hp,pe⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,qe⟩ := Finset.mem_image.mp hb
    rw [←pe,←qe] at ord adj ⊢
    exact witness p hp q hq ord (fun t ht => adj _ (Finset.mem_image_of_mem _ ht))
  let f (i : {w // w ∈ P}) := (has i).choose
  have bounds (i : {w // w ∈ P}) : (f i).lo.1 = i.val.1 ∧ (f i).hi.1 = i.val.2 := (has i).choose_spec
  let G := P.attach.image f
  refine ⟨G,?_,?_,?_⟩
  · intro p hp q hq lt adj
    have pos : (p.1,q.1) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(show p.1 ∈ X from Finset.mem_image_of_mem Prod.fst (a := p) hp),
        (show q.1 ∈ X from Finset.mem_image_of_mem Prod.fst (a := q) hq)⟩,lt,by
        intro z hz
        obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
        exact adj _ ht⟩
    let i : {w // w ∈ P} := ⟨_,pos⟩
    exact ⟨_,Finset.mem_image_of_mem f (Finset.mem_attach _ i),bounds i⟩
  · intro a ha b hb ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    refine Set.disjoint_left.mpr (fun x hx hy => ?_)
    rw [slab,(bounds i).1,(bounds i).2] at hx
    rw [slab,(bounds j).1,(bounds j).2] at hy
    obtain ⟨⟨il,ir⟩,_,ia⟩ := data i
    obtain ⟨⟨jl,jr⟩,_,ja⟩ := data j
    have l : i.val.1 = j.val.1 := le_antisymm
      (le_of_not_gt (fun lt => ja _ il ⟨lt,hx.1.trans hy.2⟩))
      (le_of_not_gt (fun lt => ia _ jl ⟨lt,hy.1.trans hx.2⟩))
    have r : i.val.2 = j.val.2 := le_antisymm
      (le_of_not_gt (fun lt => ia _ jr ⟨hx.1.trans hy.2,lt⟩))
      (le_of_not_gt (fun lt => ja _ ir ⟨hy.1.trans hx.2,lt⟩))
    exact ne (congrArg f (Subtype.ext (Prod.ext l r)))
  · intro m hm q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    rw [slab,(bounds i).1,(bounds i).2]
    exact (data i).2.2 _ (Finset.mem_image_of_mem _ hq)

local notation "C" => PointCertificate S T H

def selectedMarkers (D : Finset C) : Finset Point := D.image PointCertificate.left ∪ D.image PointCertificate.right

private theorem mem_selectedMarkers {D : Finset C} {p : Point} :
    p ∈ selectedMarkers D ↔ ∃ c ∈ D, p = c.left ∨ p = c.right := by
  simp only [selectedMarkers,Finset.mem_union,Finset.mem_image]
  grind

theorem ordered_exits {Q : Finset C} (maximal : PointCertificate.Maximal Q)
    {p q : C} (hp : p ∈ Q) (hq : q ∈ Q) (lt : p.origin.1 < q.origin.1) : p.right.1 < q.left.1 := by
  by_contra! touch
  have L := p.left_exit_mono q lt
  have R := q.origin_mem.1.trans q.origin_mem.2
  exact Set.disjoint_left.mp (maximal.1 hp hq (fun e => lt.ne (congrArg (fun c : C => c.origin.1) e)))
    (show q.left.1 ∈ p.interval from ⟨L,touch⟩) (show q.left.1 ∈ q.interval from ⟨le_rfl,R⟩)

/-- Inside a single streak, a contiguous block of selected records provides
every certificate between its outer ray markers. The construction needs
only the interior test on inner vertices between selected origins. -/
theorem selected_core {Q D : Finset C} (maximal : PointCertificate.Maximal Q) (included : D ⊆ Q)
    (block : ∀ p ∈ D, ∀ q ∈ D, ∀ k ∈ Q, p.origin.1 < k.origin.1 → k.origin.1 < q.origin.1 → k ∈ D)
    (inside : ∀ p ∈ D, ∀ q ∈ D, ∀ v ∈ upperVertices S, v.1 ∈ Icc p.origin.1 q.origin.1 →
      v ∈ interior (clippedRegion (upperClosure T) H)) :
    ∃ G : Finset (MarkerGap S T H), Covers G (selectedMarkers D) ∧
      (G : Set (MarkerGap S T H)).PairwiseDisjoint slab ∧
      ∀ m ∈ G, ∀ q ∈ selectedMarkers D, q.1 ∉ m.slab := by
  apply assemble
  intro u hu v hv lt adj
  obtain ⟨p,hp,pu⟩ := mem_selectedMarkers.mp hu
  obtain ⟨q,hq,qv⟩ := mem_selectedMarkers.mp hv
  have inP : u.1 ∈ p.interval := by
    rcases pu with rfl | rfl
    · exact ⟨le_rfl,p.origin_mem.1.trans p.origin_mem.2⟩
    · exact ⟨p.origin_mem.1.trans p.origin_mem.2,le_rfl⟩
  have inQ : v.1 ∈ q.interval := by
    rcases qv with rfl | rfl
    · exact ⟨le_rfl,q.origin_mem.1.trans q.origin_mem.2⟩
    · exact ⟨q.origin_mem.1.trans q.origin_mem.2,le_rfl⟩
  by_cases same : p = q
  · subst q
    refine ⟨⟨p.left,p.right,.point p⟩,?_,?_⟩
    · rcases pu with rfl | rfl
      · rfl
      · exact (lt.not_ge inQ.2).elim
    · rcases qv with rfl | rfl
      · exact (lt.not_ge inP.1).elim
      · rfl
  have originNe := PointCertificate.distinct_x maximal.1 (included hp) (included hq) same
  have pq : p.origin.1 < q.origin.1 := lt_of_not_ge (fun bad =>
    (ordered_exits maximal (included hq) (included hp) (lt_of_le_of_ne bad (Ne.symm originNe))).not_ge
      ((inP.1.trans lt.le).trans inQ.2))
  have sep := ordered_exits maximal (included hp) (included hq) pq
  have hitP : p.right ∈ selectedMarkers D := mem_selectedMarkers.mpr ⟨p,hp,.inr rfl⟩
  have leftHit (k : C) (hk : k ∈ D) : k.left ∈ selectedMarkers D := mem_selectedMarkers.mpr ⟨k,hk,.inl rfl⟩
  have ru : p.right.1 = u.1 := (le_of_not_gt (fun a => adj _ hitP ⟨a,sep.trans_le inQ.1⟩)).antisymm inP.2
  have lv : q.left.1 = v.1 := inQ.1.antisymm (le_of_not_gt (fun a => adj _ (leftHit q hq) ⟨inP.2.trans_lt sep,a⟩))
  have neighbors (k : C) (hk : k ∈ Q) : k.origin.1 ≤ p.origin.1 ∨ q.origin.1 ≤ k.origin.1 := by
    by_contra! h
    have kd := block p hp q hq k hk h.1 h.2
    have pk := ordered_exits maximal (included hp) hk h.1
    have kq := ordered_exits maximal hk (included hq) h.2
    exact adj _ (leftHit k kd) ⟨ru ▸ pk,lv ▸ (k.origin_mem.1.trans k.origin_mem.2).trans_lt kq⟩
  obtain ⟨g⟩ := maximalFamily_ordinaryGap Q maximal p q (included hp) (included hq) pq neighbors (inside _ hp _ hq)
  exact ⟨⟨p.right,q.left,.tangent p q g⟩,ru,lv⟩

end DCH.MarkerGap
