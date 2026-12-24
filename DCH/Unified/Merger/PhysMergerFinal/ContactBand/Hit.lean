module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Scanned
import Mathlib.Tactic

/-! A physical contact at an inverted endpoint is also the first contact
with the clipped roof in that direction. The far endpoint is included. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.ContactBand
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open Set OracleArray TreeSplitter Contact

variable {S V T U : Finset Point} {H K : Finset Shortcut} {back : Bool}
  {a b : InitialEnd S T U H} {e : EdgeEquality S T H} {F : List (SiteBand S T H)}


structure Hit (back : Bool) (a b : InitialEnd S T U H) (e : EdgeEquality S T H) : Prop where
  model : RoofSite S T U H a.point.1 b.point.1
  lost : (if back then b else a).inversions = 1
  range : if back then e.point.1 ∈ Ico a.point.1 b.point.1
    else e.point.1 ∈ Ioc a.point.1 b.point.1
  strict : if back then ∀ x ∈ Ioc e.point.1 b.point.1, roof (UpperChain U) x < roof (UpperChain S) x
    else ∀ x ∈ Ico a.point.1 e.point.1, roof (UpperChain U) x < roof (UpperChain S) x

private theorem clipped_lt (model : RoofSite S T U H a.point.1 b.point.1)
    {x : ℝ} (col : x ∈ Icc a.point.1 b.point.1)
    (prior : Inward.Before (!back) S T (if back then b.point.1 else a.point.1) e.point.1)
    (inside : axis (!back) x ∈ Ioo (axis (!back) (if back then b.point.1 else a.point.1))
      (axis (!back) e.point.1)) :
    roof (UpperChain U) x < roof (UpperChain S) x := by
  have lt := prior _ inside
  rw [Inward.reflected_roof,Inward.reflected_roof] at lt
  have mem : (x,roof (UpperChain U) x) ∈ upperClosure U :=
    closure_iff_roof.mpr ⟨model.span col,le_rfl⟩
  rw [model.clipped] at mem
  exact (closure_iff_roof.mp (mem_clippedRegion.mp mem).1).2.trans_lt lt

private theorem inverted (h : a.inversions = 1) :
    roof (UpperChain U) a.point.1 < roof (UpperChain S) a.point.1 := by
  cases a with
  | fixed => contradiction
  | inverted p on above => exact above.trans_eq on

theorem of_before (model : RoofSite S T U H a.point.1 b.point.1)
    (lost : (if back then b else a).inversions = 1)
    (range : axis (!back) e.point.1 ∈ Ioc (axis (!back) (if back then b.point.1 else a.point.1))
      (axis (!back) (if back then a.point.1 else b.point.1)))
    (prior : Inward.Before (!back) S T (if back then b.point.1 else a.point.1) e.point.1) :
    Hit back a b e := by
  cases back
  · have span : e.point.1 ∈ Ioc a.point.1 b.point.1 := range
    refine ⟨model,lost,span,?_⟩
    intro x hx
    rcases hx.1.eq_or_lt with eq|lt
    · exact eq ▸ inverted (a:=a) lost
    exact clipped_lt (back:=false) (e:=e) (a:=a) (b:=b) model
      ⟨lt.le,hx.2.le.trans span.2⟩ prior ⟨lt,hx.2⟩
  have span : e.point.1 ∈ Ico a.point.1 b.point.1 := ⟨neg_le_neg_iff.mp range.2,
    neg_lt_neg_iff.mp range.1⟩
  refine ⟨model,lost,span,?_⟩
  intro x hx
  rcases hx.2.eq_or_lt with eq|lt
  · exact eq.symm ▸ inverted (a:=b) lost
  exact clipped_lt (back:=true) (e:=e) (a:=a) (b:=b) model
    ⟨span.1.trans hx.1.le,lt.le⟩ prior ⟨neg_lt_neg lt,neg_lt_neg hx.1⟩

def found (back : Bool) (W : EdgeWindows S U) (lo hi : ℝ) :=
  if back then (scanBackward lo hi (W lo hi).1.middle.reverse (W lo hi).2.middle.reverse).hit
  else (scanInversion lo hi (W lo hi).1.middle (W lo hi).2.middle).hit

theorem Hit.first (hit : Hit back a b e) (W : EdgeWindows S U) :
    found back W a.point.1 b.point.1 = some e.point := by
  have dom (x) (h : x ∈ Icc a.point.1 b.point.1) :=
    And.intro (hit.model.innerSpan x h) (hit.model.span h)
  have place : e.point.1 ∈ Icc a.point.1 b.point.1 := by
    have range := hit.range
    cases back
    · exact Ioc_subset_Icc_self range
    exact Ico_subset_Icc_self range
  have meet : RoofMeeting (UpperChain S) (UpperChain U) a.point.1 b.point.1 e.point :=
    ⟨place,e.height,hit.model.frontier_height e.facing place⟩
  have exclude (v : Point) (m : RoofMeeting (UpperChain S) (UpperChain U) a.point.1 b.point.1 v)
      (bad : roof (UpperChain U) v.1 < roof (UpperChain S) v.1) :=
    bad.ne (m.2.2.symm.trans m.2.1)
  have eq (v : Point) (l : v.2 = roof (UpperChain S) v.1) (same : v.1 = e.point.1) :
      v = e.point :=
    Prod.ext same (l.trans ((congrArg (roof (UpperChain S)) same).trans e.height.symm))
  cases back
  · have first : Earliest (RoofMeeting (UpperChain S) (UpperChain U) a.point.1 b.point.1)
        (found false W a.point.1 b.point.1) :=
      invertedScan_roofs (upperChain_increasing S) (upperChain_increasing U)
        (W a.point.1 b.point.1).1 (W a.point.1 b.point.1).2 dom
    cases h : found false W a.point.1 b.point.1 with
    | none => rw [h] at first;exact (first _ meet).elim
    | some v =>
      rw [h] at first
      rcases (first.2 _ meet).eq_or_lt with same|lt
      · exact congrArg some (eq _ first.1.2.1 same)
      exact (exclude v first.1 (hit.strict _ ⟨first.1.1.1,lt⟩)).elim
  have last : Latest (RoofMeeting (UpperChain S) (UpperChain U) a.point.1 b.point.1)
      (found true W a.point.1 b.point.1) :=
    backward_roofs (upperChain_increasing S) (upperChain_increasing U)
      (W a.point.1 b.point.1).1 (W a.point.1 b.point.1).2 dom
  cases h : found true W a.point.1 b.point.1 with
  | none => rw [h] at last;exact (last _ meet).elim
  | some v =>
    rw [h] at last
    rcases (last.2 _ meet).eq_or_lt with same|lt
    · exact congrArg some (eq _ last.1.2.1 same.symm)
    exact (exclude v last.1 (hit.strict _ ⟨lt,last.1.1.2⟩)).elim

end DCH.Unified.Merger.PhysMergerFinal.Start.ContactBand
