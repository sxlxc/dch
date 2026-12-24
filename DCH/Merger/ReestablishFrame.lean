module

public import DCH.Merger.ReestablishJoinRun
public import DCH.Merger.ReestablishCall
import Mathlib.Tactic

/-! Framing the stationary chain's archived cells after a partner splice.
Both selected exits and every equality retain their original geometric
record. The same suspended payload state and backing frame certify the
new cell without an additional search. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "U" => discretize T G
local notation "Prior" => discretize V G

def StableEnd (v : SpliceView) : Old → Prop
  | .equality e => ¬v.InEdit e.point.1
  | .selected c => v.Outside c.origin.1 ∧ ¬v.InEdit c.left.1 ∧ ¬v.InEdit c.right.1

variable {v : SpliceView} (edit : v.Valid V T) (shrunk : upperClosure T⊆upperClosure V)

def retype (p : Old) (stable : StableEnd v p) : New := by
  have edge {z : Point} (front : z∈frontier (clippedRegion (upperClosure V) G)) (off : ¬v.InEdit z.1) :
      z∈frontier (clippedRegion (upperClosure T) G) :=
    Classical.byContradiction (fun h => off (edit.lost_in_edit shrunk front h))
  cases p with
  | equality e => exact .equality ⟨e.point,e.l,e.r,e.edge,e.along,e.column,edge e.facing stable⟩
  | selected c => exact .selected ⟨c.origin,c.rays,(edit.outside_clipped G stable.1).2.1.mp c.inside,c.leftTime,c.rightTime,
      c.leftPos,c.rightPos,edge c.leftExit stable.2.1,edge c.rightExit stable.2.2⟩

@[simp] theorem retype_point (p : Old) (hp : StableEnd v p) : (retype edit shrunk p hp).point=p.point := by cases p <;> rfl
@[simp] theorem retype_red (p : Old) (hp : StableEnd v p) : (retype edit shrunk p hp).redExit=p.redExit := by cases p <;> rfl
@[simp] theorem retype_blue (p : Old) (hp : StableEnd v p) : (retype edit shrunk p hp).blueExit=p.blueExit := by cases p <;> rfl
@[simp] theorem retype_selected (p : Old) (hp : StableEnd v p) : selectionsAt (retype edit shrunk p hp)=selectionsAt p := by cases p <;> rfl

theorem retype_order {p q : Old} (hp : StableEnd v p) (hq : StableEnd v q) (h : p.Ordered q) :
    (retype edit shrunk p hp).Ordered (retype edit shrunk q hq) := by cases p <;> cases q <;> exact h

def retypeArchive {p q : Old} (hp : StableEnd v p) (hq : StableEnd v q) (a : Archived table p q) :
    Archived table (retype edit shrunk p hp) (retype edit shrunk q hq) :=
  ⟨a.saved,⟨by simpa only [retype_point] using a.valid.1,retype_order edit shrunk hp hq a.valid.2.1,
    by simpa only [retype_red,retype_blue] using a.valid.2.2.1,a.valid.2.2.2⟩,by simpa only [retype_point] using a.frame⟩

theorem retype_energy {p q : Old} (hp : StableEnd v p) (hq : StableEnd v q) (a : Archived table p q) :
    (retypeArchive edit shrunk hp hq a).cell.energy=a.cell.energy := by cases p <;> cases q <;> rfl

def retypeCell {p q : Old} (hp : StableEnd v p) (hq : StableEnd v q) (c : Cell table p q)
    (model : RoofSite S T U G p.point.1 q.point.1) : Cell table (retype edit shrunk p hp) (retype edit shrunk q hq) := by
  cases c with
  | forward p q a sound width =>
    let f := retypeArchive edit shrunk hp hq a
    have gap := SiteEnd.covered_gap _ _ f.valid.2.1 (f.valid.1.search_covered f.valid.2.2.1 f.valid.2.2.2)
    have newModel : RoofSite S T U G (retype edit shrunk p hp).point.1 (retype edit shrunk q hq).point.1 := by simpa only [retype_point] using model
    exact .forward _ _ f ⟨gap,fun _ hx => newModel.normal_polarity gap.some hx⟩ (by simpa only [retype_point] using width)
  | reverse e f width old =>
    refine .reverse _ _ width ?_
    intro x h
    have now : (x,roof (UpperChain U) x)∈upperClosure U := closure_iff_roof.mpr ⟨model.span ⟨h.1.le,h.2.le⟩,le_rfl⟩
    rw [model.clipped] at now
    have former := clippedRegion_mono shrunk G now
    rw [←discretize_exact] at former
    exact (closure_iff_roof.mp former).2.trans_lt (old x h)

theorem retypeCell_energy {p q : Old} (hp : StableEnd v p) (hq : StableEnd v q) (c : Cell table p q)
    (model : RoofSite S T U G p.point.1 q.point.1) : (retypeCell edit shrunk hp hq c model).energy=c.energy := by
  cases c with
  | forward p q a sound width => exact retype_energy edit shrunk hp hq a
  | reverse => rfl

theorem Sites.frame {a b : Old} (s : Sites table a b) (stable : ∀ p∈a::s.records, StableEnd v p)
    (model : RoofSite S T U G a.point.1 b.point.1) :
    ∃ next : Sites table (retype edit shrunk a (stable _ List.mem_cons_self)) (retype edit shrunk b (stable _ s.last_record)),
      next.energy=s.energy ∧ next.selected=s.selected ∧ next.cuts=s.cuts := by
  induction s with
  | done p => exact ⟨.done _,rfl,retype_selected edit shrunk p _,rfl⟩
  | @step p q r cell tail ih =>
    have here := stable p List.mem_cons_self
    have rest (w) (hw : w∈q::tail.records) : StableEnd v w := stable w (List.mem_cons_of_mem _ hw)
    obtain ⟨back,bank,marks,cuts⟩ := ih rest (model.restrict cell.width.le le_rfl)
    let localModel := model.restrict le_rfl tail.order
    refine ⟨.step (retypeCell edit shrunk here (rest q List.mem_cons_self) cell localModel) back,?_,?_,?_⟩
    · exact congrArg₂ Nat.add (retypeCell_energy edit shrunk _ _ _ _) bank
    · exact congrArg₂ (·∪·) (retype_selected edit shrunk p _) marks
    · exact congrArg₂ List.cons (congrArg Prod.fst (retype_point edit shrunk q _)) cuts

end DCH.Merger.Historical
