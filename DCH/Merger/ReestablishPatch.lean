module

public import DCH.Merger.ReestablishWings
import Mathlib.Tactic

/-! Publish a repaired subarchive between the two framed old wings.
The global selected set is exactly the one used in the potential proof;
shared endpoints occur once even when they are selected. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay
open scoped Classical
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "U" => discretize T G

theorem Sites.endpoint_selected {a b : Old} (s : Sites table a b) : selectionsAt a⊆s.selected ∧ selectionsAt b⊆s.selected := by
  induction s with
  | done => exact ⟨Finset.Subset.rfl,Finset.Subset.rfl⟩
  | step c tail ih => exact ⟨Finset.subset_union_left,ih.2.trans Finset.subset_union_right⟩

theorem Sites.append_selected {a b c : Old} (s : Sites table a b) (t : Sites table b c) :
    (s.append t).selected=s.selected∪t.selected := by
  induction s with
  | done => exact (Finset.union_eq_right.mpr t.endpoint_selected.1).symm
  | step _ _ ih => simp only [append,selected,ih,Finset.union_assoc]

theorem Sites.selected_column {a b : Old} (s : Sites table a b) (z : Point) (mem : z∈s.selected) :
    z∈upperVertices S ∧ z.1∈Icc a.point.1 b.point.1 := by
  have initial {p : Old} (h : z∈selectionsAt p) : z∈upperVertices S ∧ z.1=p.point.1 := by
    cases p with
    | equality => cases h
    | selected c => obtain rfl := Finset.mem_singleton.mp h; exact ⟨c.rays.vertex,rfl⟩
  induction s with
  | done => obtain ⟨v,at_⟩ := initial mem; exact ⟨v,at_.ge,at_.le⟩
  | step cell tail ih =>
    rcases Finset.mem_union.mp mem with h|h
    · obtain ⟨v,at_⟩ := initial h; exact ⟨v,at_.ge,at_.le.trans (cell.width.le.trans tail.order)⟩
    · obtain ⟨v,lo,hi⟩ := ih h; exact ⟨v,cell.width.le.trans lo,hi⟩

theorem vertex_at_guard {z : Point} (hv : z∈upperVertices S) (p : Old) (key : z.1=p.point.1) : z∈selectionsAt p := by
  cases p with
  | equality e => exact (e.no_vertex hv key).elim
  | selected c => exact Finset.mem_singleton.mpr (upperVertex_x_injective hv c.rays.vertex key)

variable {v : SpliceView} (edit : v.Valid V T) (shrunk : upperClosure T⊆upperClosure V)

include edit shrunk in
theorem Sites.Local.publish {a b p q : Old} {all : Sites table a b} (s : all.Local p q)
    (prior : ∀ j∈a::s.before.records, StableEnd v j) (later : ∀ j∈q::s.after.records, StableEnd v j)
    (model : RoofSite S T U G a.point.1 b.point.1) {l r : New} (middle : Sites table l r)
    (lo : l.point.1=p.point.1) (hi : r.point.1=q.point.1) :
    ∃ (start stop_ : New) (front : Sites table start l) (back : Sites table r stop_),
      start.point=a.point ∧ stop_.point=b.point ∧ front.cuts=s.before.cuts ∧ back.cuts=s.after.cuts ∧
      let next := front.append (middle.append back)
      next.energy=s.before.energy+middle.energy+s.after.energy ∧ next.selected=(all.selected \ s.live.selected)∪middle.selected := by
  have bm := model.restrict le_rfl (s.live.order.trans s.after.order)
  have am := model.restrict (s.before.order.trans s.live.order) le_rfl
  obtain ⟨front,hbank,hmarks,hcols⟩ := s.before.frame edit shrunk prior bm
  obtain ⟨back,tbank,tmarks,tcols⟩ := s.after.frame edit shrunk later am
  let a' := retype edit shrunk a (prior _ List.mem_cons_self)
  let b' := retype edit shrunk b (later _ s.after.last_record)
  let p' := retype edit shrunk p (prior _ s.before.last_record)
  let q' := retype edit shrunk q (later _ List.mem_cons_self)
  have here : l=p' := SiteEnd.column_injective (lo.trans (congrArg Prod.fst (retype_point edit shrunk p _)).symm)
  have there : r=q' := SiteEnd.column_injective (hi.trans (congrArg Prod.fst (retype_point edit shrunk q _)).symm)
  subst l r
  refine ⟨a',b',front,back,retype_point edit shrunk a _,retype_point edit shrunk b _,hcols,tcols,?_⟩
  dsimp only
  rw [Sites.append_energy,Sites.append_energy,hbank,tbank,Sites.append_selected,Sites.append_selected,hmarks,tmarks]
  constructor
  · omega
  have cover : all.selected=s.before.selected∪(s.live.selected∪s.after.selected) := by
    exact (congrArg Sites.selected s.same).trans (by rw [Sites.append_selected,Sites.append_selected])
  have left {z : Point} (pf : z∈s.before.selected) (in_ : z∈s.live.selected) : z∈middle.selected := by
    have a := s.before.selected_column _ pf
    have b := s.live.selected_column _ in_
    exact middle.endpoint_selected.1 ((retype_selected edit shrunk p _).symm ▸ vertex_at_guard a.1 p (a.2.2.antisymm b.2.1))
  have right {z : Point} (pf : z∈s.after.selected) (in_ : z∈s.live.selected) : z∈middle.selected := by
    have a := s.after.selected_column _ pf
    have b := s.live.selected_column _ in_
    exact middle.endpoint_selected.2 ((retype_selected edit shrunk q _).symm ▸ vertex_at_guard a.1 q (b.2.2.antisymm a.2.1))
  rw [cover]
  ext z
  simp only [Finset.mem_union,Finset.mem_sdiff]
  specialize @left z; specialize @right z
  tauto

end DCH.Merger.Historical
