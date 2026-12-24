module

public import DCH.Merger.HistoricalPaid
import Mathlib.Tactic

/-! Recover the precise tiling and selected origins from the recorded
history. The boundary-cover condition follows for those stored selections. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay
open scoped Classical
variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "Prior" => discretize V G

theorem Sites.tiling {p q : Old} (s : Sites table p q) : SiteBand.Tiling Prior p.point.1 q.point.1 s.bands := by
  induction s with
  | done => exact .nil _
  | @step p q r c tail ih =>
    cases c with
    | forward _ _ a sound width => exact SiteBand.Tiling.cons (U:=Prior) (.ordinary (.normal _ _)) sound width ih
    | reverse e f width old => exact .cons (.reversed (.equality e) (.equality f)) ⟨trivial,trivial,old⟩ width ih

def selectionsAt : Old → Finset Point
  | .selected p => {p.origin}
  | .equality _ => ∅

def Sites.selected {p q : Old} : Sites table p q → Finset Point
  | .done p => selectionsAt p
  | .step (p:=p) _ tail => selectionsAt p ∪ tail.selected

theorem at_column {p : Old} {v : Point} (hv : v∈selectionsAt p) : v.1=p.point.1 := by
  cases p with
  | equality => cases hv
  | selected c => exact congrArg Prod.fst (Finset.mem_singleton.mp hv)

theorem Sites.selected_cuts {p q : Old} (s : Sites table p q) {v : Point} (hv : v∈s.selected) :
    v.1=p.point.1 ∨ v.1∈s.cuts := by
  induction s with
  | done => exact .inl (at_column hv)
  | @step p q r c tail ih =>
    rcases Finset.mem_union.mp hv with h|h
    · exact .inl (at_column h)
    · exact .inr (List.mem_cons.mpr (ih h))

theorem Sites.covers_selected {p q : Old} (s : Sites table p q) : s.Covers s.selected :=
  fun _ _ range hv => (s.selected_cuts hv).resolve_left range.1.ne'

theorem Sites.old_covered {p q : Old} (s : Sites table p q) {old : Finset Point}
    (agree : ∀ v∈upperVertices S, v.1∈Ioo p.point.1 q.point.1 → v∈old → v∈s.selected) : s.Covers old :=
  fun v vertex range hv => s.covers_selected v vertex range (agree v vertex range hv)

end DCH.Merger.Historical
