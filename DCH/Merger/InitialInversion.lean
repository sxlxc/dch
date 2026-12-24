module

public import DCH.Merger.PhaseCertificate
public import DCH.Merger.PhaseShoot
import Mathlib.Tactic

/-! Open initial sites may start or end at a lost equality or a formerly
selected point now above the facing roof. Scan from each inverted end,
consuming exactly the corresponding part of the inner splitter, and hand
the remaining interval to ordinary adaptive refinement. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter

variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "A" => UpperChain S
local notation "D" => UpperChain U

theorem invertedScan_suffix {lo hi : ℝ} (W : EdgeWindows S U) (dom : ∀ x ∈ Icc lo hi, Spans A x ∧ Spans D x)
    (inv : roof D hi < roof A hi) {x : ℝ} (range : x ∈ Icc lo hi)
    (after : ∀ p ∈ (scanBackward lo hi (W lo hi).1.middle.reverse (W lo hi).2.middle.reverse).hit, p.1 < x) :
    roof D x < roof A x := by
  have last := backward_roofs (upperChain_increasing S) (upperChain_increasing U) (W lo hi).1 (W lo hi).2 dom
  let diff := fun z => roof A z - roof D z
  have cont : Continuous diff := (roof_continuous (upperChain_increasing S)).sub (roof_continuous (upperChain_increasing U))
  by_contra! hn
  obtain ⟨z,hz,zero⟩ := intermediate_value_Icc range.2 cont.continuousOn
    (show (0:ℝ) ∈ Icc (diff x) (diff hi) from ⟨sub_nonpos.mpr hn,sub_nonneg.mpr inv.le⟩)
  have h : RoofMeeting A D lo hi (z,roof A z) := ⟨⟨range.1.trans hz.1,hz.2⟩,rfl,sub_eq_zero.mp zero⟩
  cases e : (scanBackward lo hi (W lo hi).1.middle.reverse (W lo hi).2.middle.reverse).hit with
  | none => rw [e] at last; exact last _ h
  | some p => rw [e] at last after; exact (after p rfl).not_ge (hz.1.trans (last.2 _ h))

inductive InitialEnd (S T U : Finset Point) (H : Finset Shortcut) where
  | fixed (endpt : SiteEnd S T H)
  | inverted (p : Point) (inner : p.2 = roof (UpperChain S) p.1) (above : roof (UpperChain U) p.1 < p.2)

namespace InitialEnd
local notation "IEnd" => InitialEnd S T U H

def point : IEnd → Point | .fixed e => e.point | .inverted p _ _ => p

def inversions : IEnd → ℕ | .fixed _ => 0 | .inverted _ _ _ => 1

def Compatible : IEnd → IEnd → Prop
  | .fixed p,.fixed q => MayRefine p q
  | _,_ => True

theorem left_eq_compatible (e : EdgeEquality S T H) (q : IEnd) (ord : e.point.1 ≤ q.point.1) :
    (fixed (.equality e)).Compatible q := by
  cases q with
  | inverted => trivial
  | fixed q =>
    rcases ord.eq_or_lt with eq|lt
    · exact .inl eq
    · exact .inr ⟨lt,by cases q <;> trivial⟩

theorem right_eq_compatible (p : IEnd) (e : EdgeEquality S T H) (ord : p.point.1 ≤ e.point.1) :
    p.Compatible (fixed (.equality e)) := by
  cases p with
  | inverted => trivial
  | fixed p =>
    rcases ord.eq_or_lt with eq|lt
    · exact .inl eq
    · exact .inr ⟨lt,by cases p <;> trivial⟩

end InitialEnd
local notation "IEnd" => InitialEnd S T U H

/-- Ends of a reversed piece distinguish new contacts from temporary cuts
at old site boundaries. Only temporary cuts can disappear when neighboring
pieces are assembled. -/
inductive ReverseEnd (S T : Finset Point) (H : Finset Shortcut) where
  | equality (e : EdgeEquality S T H)
  | cut (x : ℝ)

def ReverseEnd.column : ReverseEnd S T H → ℝ | .equality e => e.point.1 | .cut x => x

inductive SiteBand (S T : Finset Point) (H : Finset Shortcut) where
  | ordinary (b : Band S T H)
  | reversed (lo hi : ReverseEnd S T H)

inductive InitialRun (W : EdgeWindows S U) (read : ℝ → SiteInput S) :
    IEnd → IEnd → Open ℝ → List (SiteBand S T H) → Prop
  | collapsed (eq : p.point.1 = q.point.1) : InitialRun W read p q s []
  | repair {p q : End} {s : Open ℝ} (run : PhaseRun read W p q s.items (close s) bands calls) :
      InitialRun W read (.fixed p) (.fixed q) s (bands.map .ordinary)
  | allLeft {a : Point} {q : IEnd} (inner inv) (width : a.1 < q.point.1) (no : (scanInversion a.1 q.point.1
      (W a.1 q.point.1).1.middle (W a.1 q.point.1).2.middle).hit = none)
      (strict : ∀ x ∈ Icc a.1 q.point.1, roof D x < roof A x) :
      InitialRun W read (.inverted a inner inv) q s [.reversed (.cut a.1) (.cut q.point.1)]
  | allRight {b : Point} {p : IEnd} (inner inv) (width : p.point.1 < b.1) (no : (scanBackward p.point.1 b.1
      (W p.point.1 b.1).1.middle.reverse (W p.point.1 b.1).2.middle.reverse).hit = none)
      (strict : ∀ x ∈ Icc p.point.1 b.1, roof D x < roof A x) :
      InitialRun W read p (.inverted b inner inv) s [.reversed (.cut p.point.1) (.cut b.1)]
  | prefix {a : Point} {q : IEnd} (inner inv) (e : EdgeEquality S T H) (found : (scanInversion a.1 q.point.1
      (W a.1 q.point.1).1.middle (W a.1 q.point.1).2.middle).hit = some e.point)
      (range : e.point.1 ∈ Ioc a.1 q.point.1) (strict : ∀ x ∈ Ico a.1 e.point.1, roof D x < roof A x)
      (rest : InitialRun W read (.fixed (.equality e)) q (trimSplitter .low e.point.1 s).1 bands) :
      InitialRun W read (.inverted a inner inv) q s (.reversed (.cut a.1) (.equality e) :: bands)
  | suffix {b : Point} {p : IEnd} (inner inv) (e : EdgeEquality S T H) (found : (scanBackward p.point.1 b.1
      (W p.point.1 b.1).1.middle.reverse (W p.point.1 b.1).2.middle.reverse).hit = some e.point)
      (range : e.point.1 ∈ Ico p.point.1 b.1) (strict : ∀ x ∈ Ioc e.point.1 b.1, roof D x < roof A x)
      (rest : InitialRun W read p (.fixed (.equality e)) (trimSplitter .high e.point.1 s).1 bands) :
      InitialRun W read p (.inverted b inner inv) s (bands ++ [.reversed (.equality e) (.cut b.1)])

theorem repairInitial {read : ℝ → SiteInput S} (W : EdgeWindows S U) (p q : IEnd) (s : Open ℝ)
    (rows : SiteRows read p.point q.point s.items) (ord : p.point.1 ≤ q.point.1) (compat : p.Compatible q)
    (model : RoofSite S T U H p.point.1 q.point.1) : ∃ bands, InitialRun W read p q s bands := by
  have dom (x) (h : x ∈ Icc p.point.1 q.point.1) := And.intro (model.innerSpan x h) (model.span h)
  by_cases same : p.point.1 = q.point.1
  · exact ⟨[],.collapsed same⟩
  cases p with
  | inverted a inner above =>
    let w := W a.1 q.point.1
    have inv : roof D a.1 < roof A a.1 := above.trans_eq inner
    have correct := invertedScan_roofs (upperChain_increasing S) (upperChain_increasing U) w.1 w.2 dom
    have polar := invertedScan_prefix (upperChain_increasing S) (upperChain_increasing U) w.1 w.2 dom inv
    cases hit : (scanInversion a.1 q.point.1 w.1.middle w.2.middle).hit with
    | none =>
      exact ⟨_,.allLeft inner above (lt_of_le_of_ne ord same) hit (fun x hx => polar x hx (by simp [beforeFirst,hit]))⟩
    | some z =>
      rw [hit] at correct
      obtain ⟨e,eq⟩ := model.equality_record correct.1
      subst z
      obtain ⟨range,left,right⟩ := correct.1
      have strict : a.1 < e.point.1 := lt_of_le_of_ne range.1 fun eq => by rw [eq] at inv; exact inv.ne (right.symm.trans left)
      let trim := (trimSplitter .low e.point.1 s).1
      obtain ⟨bands,rest⟩ := repairInitial W (.fixed (.equality e)) q trim (rows.trimLeft e.point strict.le)
        range.2 (InitialEnd.left_eq_compatible e q range.2) (model.restrict strict.le le_rfl)
      refine ⟨_,.prefix inner above e hit ⟨strict,range.2⟩ ?_ rest⟩
      intro x hx
      exact polar x ⟨hx.1,hx.2.le.trans range.2⟩ (by simpa [beforeFirst,hit] using hx.2)
  | fixed p =>
    cases q with
    | fixed q =>
      obtain ⟨c,bits⟩ := SiteEnd.bits_exist p q rows
      obtain ⟨_,_,r⟩ := refinePhase W p q s.items (close s) rows compat model c bits (TreeSplitter_close_shrinks s c)
      exact ⟨_,.repair r⟩
    | inverted b inner above =>
      let w := W p.point.1 b.1
      have inv : roof D b.1 < roof A b.1 := above.trans_eq inner
      have correct := backward_roofs (upperChain_increasing S) (upperChain_increasing U) w.1 w.2 dom
      cases hit : (scanBackward p.point.1 b.1 w.1.middle.reverse w.2.middle.reverse).hit with
      | none =>
        refine ⟨_,.allRight inner above (lt_of_le_of_ne ord same) hit (fun x hx => invertedScan_suffix W dom inv hx ?_)⟩
        change ∀ z ∈ (scanBackward p.point.1 b.1 w.1.middle.reverse w.2.middle.reverse).hit, z.1 < x
        simp [hit]
      | some z =>
        rw [hit] at correct
        obtain ⟨e,eq⟩ := model.equality_record correct.1
        subst z
        obtain ⟨range,left,right⟩ := correct.1
        have strict : e.point.1 < b.1 := lt_of_le_of_ne range.2 fun eq => by rw [←eq] at inv; exact inv.ne (right.symm.trans left)
        let trim := (trimSplitter .high e.point.1 s).1
        obtain ⟨bands,rest⟩ := repairInitial W (.fixed p) (.fixed (.equality e)) trim (rows.trimRight e.point strict.le)
          range.1 (InitialEnd.right_eq_compatible (.fixed p) e range.1) (model.restrict le_rfl strict.le)
        refine ⟨_,.suffix inner above e hit ⟨range.1,strict⟩ ?_ rest⟩
        intro x hx
        apply invertedScan_suffix W dom inv ⟨range.1.trans hx.1.le,hx.2⟩
        change ∀ z ∈ (scanBackward p.point.1 b.1 w.1.middle.reverse w.2.middle.reverse).hit, z.1 < x
        simpa [hit] using hx.1
termination_by p.inversions + q.inversions
decreasing_by all_goals
  simp_wf
  simp_all [InitialEnd.inversions]

end DCH.Merger
