module

public import DCH.Merger.HistoricalBands
public import DCH.Merger.StoredTwoPhase
import Mathlib.Tactic

/-! A single forward pass over old stored forward cells and complete old
reverse streaks. The outer array advances once per historical boundary.
Only the stored forward cells run refinement. Reverse interiors survive
shrinking, including when one or both of their old equality ends vanish. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter
variable {S T U V : Finset Point} {H K G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "A" => ColumnArray (UpperChain U)
local notation "B" => SiteBand S T H

inductive Step (W : EdgeWindows S U) : {p q : Old} → (c : Cell table p q) →
    Updated T U H p → Updated T U H q → List B → Prop
  | forward (p q : Old) (cell : Archived table p q) (sound width a b)
      (run : StoredCellRun W cell.cell a b bands) : Step W (.forward p q cell sound width) a b bands
  | reverse (e f : EdgeEquality S V G) (width prior)
      (a : Updated T U H (.equality e)) (b : Updated T U H (.equality f)) :
      Step W (.reverse e f width prior) a b [.reversed a.reverseEnd b.reverseEnd]

theorem step (W : EdgeWindows S U) {p q : Old} (cell : Cell table p q)
    (a : Updated T U H p) (b : Updated T U H q) (model : RoofSite S T U H p.point.1 q.point.1)
    (shrink : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) G) :
    ∃ F, Step W cell a b F ∧ SiteBand.Tiling U p.point.1 q.point.1 F := by
  cases cell with
  | forward p q cell sound width =>
    obtain ⟨F,seg,cover⟩ := repairStoredCell W cell.cell a b model shrink
    exact ⟨F,.forward p q cell sound width a b seg,cover⟩
  | reverse e f width prior =>
    exact ⟨_,.reverse e f width prior a b,reverse_stays e f width prior a b model shrink⟩

theorem Step.available {W : EdgeWindows S U} {p q : Old} {cell : Cell table p q} {a b bands}
    (done : Step (T:=T) (H:=H) W cell a b bands) : Available table bands := by
  cases done with
  | forward p q cell sound width a b run => exact run.available table cell.cell_framed
  | reverse => intro _ _ h; simp at h

inductive Pass (W : EdgeWindows S U) : {p q : Old} → (s : Sites table p q) →
    Updated T U H p → A → List B → Prop
  | done (p : Old) (a : Updated T U H p) (arr : A) : Pass W (.done p) a arr []
  | step {p q r : Old} {cell : Cell table p q} {tail : Sites table q r}
      (arr : A) (a : Updated T U H p) (b : Updated T U H q)
      (compared : b.current.inversions=(if (arr.align q.point.1).2.2.1.2<q.point.2 then 1 else 0))
      (first : Step W cell a b Front) (rest : Pass W tail b (arr.align q.point.1).2.1 Back) :
      Pass W (.step cell tail) a arr (Front++Back)

theorem Pass.available {W : EdgeWindows S U} {p q : Old} {s : Sites table p q} {a arr bs}
    (run : Pass (T:=T) (H:=H) W s a arr bs) : Available table bs := by
  induction run with
  | done => intro _ _ h; cases h
  | step arr a b compared front _ ih => exact front.available.append ih

theorem repair (W : EdgeWindows S U) {p q : Old} (sites : Sites table p q)
    (arr : A) (valid : ∀ x∈Icc p.point.1 q.point.1, arr.Valid x)
    (model : RoofSite S T U H p.point.1 q.point.1)
    (shrink : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) G) :
    ∃ (a : Updated T U H p) (F : List B),
      a.current.inversions=(if (arr.vertical p.point.1).2<p.point.2 then 1 else 0) ∧
      Pass W sites a arr F ∧ SiteBand.Tiling U p.point.1 q.point.1 F ∧
      let z := arr.splitSites sites.cuts
      z.work+(z.cuts.map (fun e => SplitArray.potential e.1.keys.size)).sum+SplitArray.potential z.last.keys.size ≤
        SplitArray.potential arr.keys.size+11*sites.cuts.length := by
  have build (a : Updated T U H p) : ∃ F, Pass W sites a arr F ∧ SiteBand.Tiling U p.point.1 q.point.1 F := by
    induction sites generalizing arr with
    | done => exact ⟨[],.done _ _ _,.nil _⟩
    | @step u v r cell tail ih =>
      have loc : v.point.1∈Icc u.point.1 r.point.1 := ⟨cell.width.le,tail.order⟩
      obtain ⟨b,compared⟩ := Updated.fresh v arr model loc (valid _ loc) shrink
      obtain ⟨F,first,cover⟩ := step W cell a b (model.restrict le_rfl tail.order) shrink
      obtain ⟨R,rest,finish⟩ := ih (arr.right v.point.1)
        (fun x hx => arr.valid_right (valid _ loc) (valid _ ⟨cell.width.le.trans hx.1,hx.2⟩) hx.1)
        (model.restrict cell.width.le le_rfl) b
      exact ⟨_,.step arr a b compared first rest,cover.append finish⟩
  obtain ⟨a,compared⟩ := Updated.fresh p arr model ⟨le_rfl,sites.order⟩ (valid _ ⟨le_rfl,sites.order⟩) shrink
  obtain ⟨F,pass,tile⟩ := build a
  exact ⟨a,F,compared,pass,tile,arr.splitSites_cost sites.cuts⟩

end DCH.Merger.Historical
