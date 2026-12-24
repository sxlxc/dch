module

public import DCH.Merger.InitialRealArray
public import DCH.Merger.ProtectedExits
import Mathlib.Tactic

/-! The complete selected stream computed before initial clipping
retains its strict order, both exact numerical exit coordinates and its
maximality after all ordinary-band shortcuts have been installed. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay MarkerGap
open scoped Classical
variable {S T : Finset Point}
local notation "C" => PointCertificate S T ∅

theorem retained_list (Q : List C) (maximal : PointCertificate.Maximal Q.toFinset)
    (sorted : Q.Pairwise (fun a b => a.origin.1<b.origin.1)) (gs : List (MarkerGap S T ∅))
    (markers : ∀ c ∈ Q.toFinset, ∀ m ∈ gs.toFinset, c.left.1 ∉ m.slab ∧ c.right.1 ∉ m.slab) :
    ∃ L : List (PointCertificate S T (family gs.toFinset)), PointCertificate.Maximal L.toFinset ∧
      L.Pairwise (fun a b => a.origin.1<b.origin.1) ∧ L.map Selected.ofCertificate=Q.map Selected.ofCertificate := by
  let V := Q.map Selected.ofCertificate
  obtain ⟨keep,kept,maxim⟩ := preserve_selected maximal (by simp) markers
  let L := Q.attach.map (fun v => keep ⟨v.val,List.mem_toFinset.mpr v.property⟩)
  have setEq : L.toFinset=Q.toFinset.attach.image keep := by
    ext v
    constructor
    · intro h
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
    · intro h
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨u.val,List.mem_toFinset.mp u.property⟩,List.mem_attach ..,rfl⟩)
  have order : L.Pairwise (fun a b => a.origin.1<b.origin.1) := by
    apply List.pairwise_map.mpr
    have sorted' : Q.attach.Pairwise (fun a b => a.val.origin.1<b.val.origin.1) := by
      apply (List.pairwise_map (f:=Subtype.val) (R:=fun (a b : C) => a.origin.1<b.origin.1)).mp
      rw [List.attach_map_subtype_val]; exact sorted
    exact sorted'.imp (fun {a b} h => by simpa only [(kept ⟨a.val,_⟩).1,(kept ⟨b.val,_⟩).1] using h)
  have same : L.map Selected.ofCertificate=V := by
    rw [show L=Q.attach.map _ from rfl,List.map_map]
    change _=Q.map Selected.ofCertificate
    conv_rhs => rw [←List.attach_map_val (l:=Q) (f:=Selected.ofCertificate)]
    apply List.map_congr_left
    intro u _
    obtain ⟨a,b,c⟩ := kept ⟨u.val,List.mem_toFinset.mpr u.property⟩
    simp only [Function.comp_apply,Selected.ofCertificate,a,b,c]
  have endp : ∃ ls : List (PointCertificate S T (∅ ∪ family gs.toFinset)),
    PointCertificate.Maximal ls.toFinset ∧ ls.Pairwise (fun a b => a.origin.1<b.origin.1) ∧ ls.map Selected.ofCertificate=V :=
    ⟨L,setEq ▸ maxim,order,same⟩
  rw [Finset.empty_union] at endp
  exact endp


theorem sweep_retained (B : List ColumnBand) (Q : List C) (maximal : PointCertificate.Maximal Q.toFinset)
    (sorted : Q.Pairwise (fun p q => p.origin.1<q.origin.1)) (ordered : B.Pairwise (fun p q => p.2≤q.1))
    (bands : ∀ b ∈ B, Ordinary (S:=S) (T:=T) (H:=∅) b) :
    let V := Q.map Selected.ofCertificate
    let K := (sweepShortcuts B V (UpperChain T)).1.toFinset
    ∃ L : List (PointCertificate S T K), PointCertificate.Maximal L.toFinset ∧ L.Pairwise (fun p q => p.origin.1<q.origin.1) ∧
      L.map Selected.ofCertificate=V := by
  let V := Q.map Selected.ofCertificate
  let f := fun b : ColumnBand => gapColumns b.1 b.2 (V.filter (inBand b))
  obtain ⟨gs,cut,map,ord,_⟩ := sweepShortcuts_correct B Q maximal sorted ordered bands
  have wd (b : ColumnBand) (hb : b ∈ B) : b.1≤b.2 := by obtain ⟨p,q,rfl,h,_⟩ := bands b hb; exact h.le
  have flat := selectBands_eq B V ordered wd (List.pairwise_map.mpr sorted)
  change (selectBands B V).1=B.flatMap f at flat
  have allCols := map.trans flat
  have markers (c : C) (hc : c∈Q.toFinset) (m : MarkerGap S T ∅) (hm : m∈gs.toFinset) : c.left.1 ∉ m.slab ∧ c.right.1 ∉ m.slab := by
    have col : (m.lo.1,m.hi.1) ∈ B.flatMap f := allCols ▸ List.mem_map_of_mem (List.mem_toFinset.mp hm)
    obtain ⟨b,hb,within⟩ := List.mem_flatMap.mp col
    obtain ⟨p,q,rfl,lt,inside⟩ := bands b hb
    let band : ColumnBand := (p.point.1,q.point.1)
    let records := V.filter (inBand band)
    have tile := (scan_streak maximal sorted p q lt inside).1
    have ext := tile.member within
    have left : p.point.1 ≤ m.lo.1 := ext.1
    have right : m.hi.1 ≤ q.point.1 := ext.2.2
    rcases lt_trichotomy c.origin.1 p.point.1 with le|eq|after
    · have out := (c.exits_at_equality p.inner p.facing).1 le
      exact ⟨fun h => (c.origin_mem.1.trans (c.origin_mem.2.trans (out.trans left))).not_gt h.1,
        fun h => (out.trans left).not_gt h.1⟩
    · exact (p.no_vertex c.rays.vertex eq).elim
    rcases lt_trichotomy c.origin.1 q.point.1 with before|eq|later
    · have present : Selected.ofCertificate c ∈ records := List.mem_filter.mpr
        ⟨List.mem_map_of_mem (List.mem_toFinset.mp hc),by exact decide_eq_true ⟨after,before⟩⟩
      have no (x : ℝ) (h : AtEnd (f band) x) : x∉m.slab :=
        outside_gap tile.ordered (fun g hg => (tile.member hg).2.1) h within
      exact ⟨no _ ((gapColumns_ends _ _ records _).mpr (.inr (.inr ⟨_,present,.inl rfl⟩))),
        no _ ((gapColumns_ends _ _ records _).mpr (.inr (.inr ⟨_,present,.inr rfl⟩)))⟩
    · exact (q.no_vertex c.rays.vertex eq).elim
    · have out := (c.exits_at_equality q.inner q.facing).2 later
      exact ⟨fun h => (right.trans out).not_gt h.2,fun h => (right.trans (out.trans (c.origin_mem.1.trans c.origin_mem.2))).not_gt h.2⟩
  dsimp only
  rw [cut]
  exact retained_list Q maximal sorted gs markers

end DCH.Merger
