module

public import DCH.Merger.InteriorPacketRepair
import Mathlib.Tactic

/-! The previous exit in one direction is the next exit in reflected
horizontal order. Count the old marker columns between its owner and the
edited packet, allowing an equality at the same column as a ray exit. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.GuardIndex
open Set Overlay
open scoped Classical
variable {S V : Finset Point} {G : Finset Shortcut}
local notation "C" => PointCertificate S V G
local notation "E" => EdgeEquality S V G
local notation "End" => SiteEnd S V G

def ends (Q : Finset C) (X : Finset E) : Finset End := Q.image .selected∪X.image .equality

def fields (Q : Finset C) (X : Finset E) : Finset Point := MarkerGap.selectedMarkers Q∪X.image EdgeEquality.point

def key (rev : Bool) (x : ℝ) : ℝ := if rev then -x else x

def face (rev : Bool) (p : End) := if rev then p.toLeft else p.toRight

def back (rev : Bool) (c : C) := if rev then c.right else c.left

theorem key_inj (d : Bool) : Function.Injective (key d) := by cases d <;> simp [key,Function.Injective]

theorem extent (d : Bool) (c : C) (x : ℝ) :
    key d x∈Icc (key d (back d c).1) (key d (face d (.selected c)).1) ↔ x∈c.interval := by
  cases d <;> simp [key,back,face,SiteEnd.toLeft,SiteEnd.toRight,PointCertificate.interval,and_comm]

theorem strict_extent (d : Bool) (c : C) (x : ℝ) :
    key d x∈Ioo (key d (back d c).1) (key d (face d (.selected c)).1) ↔ x∈Ioo c.left.1 c.right.1 := by
  cases d <;> simp [key,back,face,SiteEnd.toLeft,SiteEnd.toRight,and_comm]

theorem at_origin (d : Bool) (c : C) : key d (back d c).1≤key d c.origin.1 ∧ key d c.origin.1≤key d (face d (.selected c)).1 :=
  (extent d c c.origin.1).mpr c.origin_mem

theorem at_face (d : Bool) (c : C) : (face d (.selected c)).1∈c.interval :=
  (extent ..).mp ⟨(at_origin d c).1.trans (at_origin d c).2,le_rfl⟩

theorem at_back (d : Bool) (c : C) : (back d c).1∈c.interval :=
  (extent ..).mp ⟨le_rfl,(at_origin d c).1.trans (at_origin d c).2⟩

theorem mem_fields (d : Bool) {Q : Finset C} {X : Finset E} {z : Point} (h : z∈fields Q X) :
    (∃ c∈Q, z=face d (.selected c) ∨ z=back d c) ∨ ∃ e∈X, z=e.point := by
  rcases Finset.mem_union.mp h with pick|eq
  · left
    rcases Finset.mem_union.mp pick with le|ri
    · obtain ⟨c,member,rfl⟩ := Finset.mem_image.mp le
      exact ⟨c,member,by cases d <;> simp [face,back,SiteEnd.toLeft]⟩
    · obtain ⟨c,member,rfl⟩ := Finset.mem_image.mp ri
      exact ⟨c,member,by cases d <;> simp [face,back,SiteEnd.toRight]⟩
  · obtain ⟨e,member,rfl⟩ := Finset.mem_image.mp eq
    exact .inr ⟨e,member,rfl⟩

def Nearest (d : Bool) (Q : Finset C) (X : Finset E) (p : End) (x : ℝ) : Prop :=
  p∈ends Q X ∧ key d (face d p).1≤key d x ∧
  ∀ q∈ends Q X, key d (face d q).1≤key d x → key d (face d q).1≤key d (face d p).1

theorem nearest (d : Bool) (Q : Finset C) (X : Finset E) (x : ℝ)
    (exists_ : ∃ p∈ends Q X, key d (face d p).1≤key d x) : ∃ p, Nearest d Q X p x := by
  let candidates := (ends Q X).filter fun p => key d (face d p).1≤key d x
  obtain ⟨p,mem,maxi⟩ := candidates.exists_max_image (fun p => key d (face d p).1) (Finset.filter_nonempty_iff.mpr exists_)
  exact ⟨p,(Finset.mem_filter.mp mem).1,(Finset.mem_filter.mp mem).2,fun q hq le => maxi q (Finset.mem_filter.mpr ⟨hq,le⟩)⟩

theorem selected_mem {Q : Finset C} {X : Finset E} {c : C} (h : SiteEnd.selected c∈ends Q X) : c∈Q := by
  simpa [ends] using h

theorem sel_end {Q : Finset C} {X : Finset E} {c : C} (h : c∈Q) : SiteEnd.selected c∈ends Q X :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)

theorem eq_end {Q : Finset C} {X : Finset E} {e : E} (h : e∈X) : SiteEnd.equality e∈ends Q X :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

theorem equality_face (d : Bool) (e : E) : face d (.equality e)=e.point := by cases d <;> rfl

theorem nearest_three (d : Bool) {Q : Finset C} {X : Finset E} {p : End} {x : ℝ}
    (near : Nearest d Q X p x) (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) :
    ((fields Q X).filter (fun z => key d z.1∈Ioo (key d p.point.1) (key d x))).card≤3 := by
  let edge := face d p
  let coinc := (X.image EdgeEquality.point).filter fun z => z.1=edge.1
  let hits := Q.filter fun c => x∈c.interval
  have singleQ : hits.card≤1 := Finset.card_le_one.mpr (fun c hc j hj => by
    by_contra diff
    exact Set.disjoint_left.mp (apart (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hj).1 diff)
      (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hj).2)
  have singleE : coinc.card≤1 := Finset.card_le_one.mpr (fun a ha b hb => by
    obtain ⟨ia,ax⟩ := Finset.mem_filter.mp ha
    obtain ⟨ib,bx⟩ := Finset.mem_filter.mp hb
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ia
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp ib
    exact Prod.ext (ax.trans bx.symm) (e.height.trans ((congrArg (roof (UpperChain S)) (ax.trans bx.symm)).trans f.height.symm)))
  have sub : (fields Q X).filter (fun z => key d z.1∈Ioo (key d p.point.1) (key d x)) ⊆
      {edge}∪coinc∪hits.image (back d) := by
    intro z hz
    obtain ⟨mem,low,hi⟩ := Finset.mem_filter.mp hz
    have limit := near.2.2
    rcases mem_fields d mem with ⟨c,hc,marker⟩|⟨e,he,rfl⟩
    · by_cases central : key d z.1≤key d edge.1
      · cases p with
        | equality e =>
          have same : edge=e.point := equality_face d e
          exact (low.not_ge (central.trans_eq (congrArg (fun u : Point => key d u.1) same))).elim
        | selected a =>
          have inside : z.1∈a.interval := (extent d a z.1).mp ⟨(at_origin d a).1.trans low.le,central⟩
          have owner : c=a := by
            by_contra diff
            apply Set.disjoint_left.mp (apart hc (selected_mem near.1) diff) _ inside
            rcases marker with rfl|rfl
            · exact at_face d c
            · exact at_back d c
          subst c
          rcases marker with rfl|rfl
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
          · exact (low.not_ge (at_origin d a).1).elim
      · have past := lt_of_not_ge central
        rcases marker with rfl|rfl
        · exact (past.not_ge (limit (.selected c) (sel_end hc) hi.le)).elim
        · have rev : key d x < key d (face d (.selected c)).1 := lt_of_not_ge (fun le =>
            past.not_ge (((at_origin d c).1.trans (at_origin d c).2).trans (limit (.selected c) (sel_end hc) le)))
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hc,(extent d c x).mp ⟨hi.le,rev.le⟩⟩))
    · have le := limit (.equality e) (eq_end he) ((congrArg (fun u : Point => key d u.1) (equality_face d e)).trans_le hi.le)
      rw [equality_face] at le
      have same : key d e.point.1=key d edge.1 := le.antisymm (le_of_not_gt (fun strict => by
        cases p with
        | equality a => exact low.not_ge (strict.le.trans_eq (congrArg (fun u : Point => key d u.1) (equality_face d a)))
        | selected a => exact e.outside_selected a ((strict_extent d a e.point.1).mp ⟨(at_origin d a).1.trans_lt low,strict⟩)))
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ he,key_inj d same⟩))
  have := Finset.card_le_card sub
  have := Finset.card_union_le ({edge}∪coinc) (hits.image (back d))
  have := Finset.card_union_le ({edge} : Finset Point) coinc
  have := Finset.card_image_le (s:=hits) (f:=back d)
  simp only [Finset.card_singleton] at *; omega

end DCH.Merger.GuardIndex
