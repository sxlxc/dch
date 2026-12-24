module

public import DCH.Merger.PayloadSelection
import Mathlib.Tactic

/-! Endpoint inversions on open shared payload slices. Each directional
scan returns a physical equality, then the old open slice is trimmed at
its affected end and handed to adaptive refinement. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "IEnd" => InitialEnd S T U H
local notation "A" => UpperChain S
local notation "D" => UpperChain U

inductive PayloadInitial (W : EdgeWindows S U) :
    IEnd → IEnd → Slice (SiteInput S) → List (SiteBand S T H) → Prop
  | collapsed (eq : p.point.1 = q.point.1) : PayloadInitial W p q s []
  | repair {p q : End} {s : Slice (SiteInput S)} (run : PayloadRun W p q (.fresh s) bands calls) :
      PayloadInitial W (.fixed p) (.fixed q) s ((bands.map StoredBand.band).map .ordinary)
  | allLeft {a : Point} {q : IEnd} (inner inv) (width : a.1 < q.point.1) (no : (scanInversion a.1 q.point.1
      (W a.1 q.point.1).1.middle (W a.1 q.point.1).2.middle).hit = none)
      (strict : ∀ x ∈ Icc a.1 q.point.1, roof D x < roof A x) :
      PayloadInitial W (.inverted a inner inv) q s [.reversed (.cut a.1) (.cut q.point.1)]
  | allRight {b : Point} {p : IEnd} (inner inv) (width : p.point.1 < b.1) (no : (scanBackward p.point.1 b.1
      (W p.point.1 b.1).1.middle.reverse (W p.point.1 b.1).2.middle.reverse).hit = none)
      (strict : ∀ x ∈ Icc p.point.1 b.1, roof D x < roof A x) :
      PayloadInitial W p (.inverted b inner inv) s [.reversed (.cut p.point.1) (.cut b.1)]
  | prefix {a : Point} {q : IEnd} (inner inv) (e : EdgeEquality S T H) (found : (scanInversion a.1 q.point.1
      (W a.1 q.point.1).1.middle (W a.1 q.point.1).2.middle).hit = some e.point)
      (range : e.point.1 ∈ Ioc a.1 q.point.1) (strict : ∀ x ∈ Ico a.1 e.point.1, roof D x < roof A x)
      (rest : PayloadInitial W (.fixed (.equality e)) q (trimSlice .low e.point.1 s).1 bands) :
      PayloadInitial W (.inverted a inner inv) q s (.reversed (.cut a.1) (.equality e) :: bands)
  | suffix {b : Point} {p : IEnd} (inner inv) (e : EdgeEquality S T H) (found : (scanBackward p.point.1 b.1
      (W p.point.1 b.1).1.middle.reverse (W p.point.1 b.1).2.middle.reverse).hit = some e.point)
      (range : e.point.1 ∈ Ico p.point.1 b.1) (strict : ∀ x ∈ Ioc e.point.1 b.1, roof D x < roof A x)
      (rest : PayloadInitial W p (.fixed (.equality e)) (trimSlice .high e.point.1 s).1 bands) :
      PayloadInitial W p (.inverted b inner inv) s (bands ++ [.reversed (.equality e) (.cut b.1)])

theorem repairPayloadInitial (W : EdgeWindows S U) (p q : IEnd) (s : Slice (SiteInput S))
    (rows : SliceRows p.point q.point s) (ord : p.point.1 ≤ q.point.1) (compat : p.Compatible q)
    (model : RoofSite S T U H p.point.1 q.point.1) : ∃ bands, PayloadInitial W p q s bands := by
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
      let trim := (trimSlice .low e.point.1 s).1
      obtain ⟨bands,rest⟩ := repairPayloadInitial W (.fixed (.equality e)) q trim (rows.trimLow e.point strict.le)
        range.2 (InitialEnd.left_eq_compatible e q range.2) (model.restrict strict.le le_rfl)
      refine ⟨_,.prefix inner above e hit ⟨strict,range.2⟩ ?_ rest⟩
      intro x hx
      exact polar x ⟨hx.1,hx.2.le.trans range.2⟩ (by simpa [beforeFirst,hit] using hx.2)
  | fixed p =>
    cases q with
    | fixed q =>
      obtain ⟨_,_,r⟩ := refinePayload W p q (.fresh s) rows compat model (.fresh rows)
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
        let trim := (trimSlice .high e.point.1 s).1
        obtain ⟨bands,rest⟩ := repairPayloadInitial W (.fixed p) (.fixed (.equality e)) trim (rows.trimHigh e.point strict.le)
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

theorem PayloadInitial.certificate {W : EdgeWindows S U} {p q : InitialEnd S T U H} {s F}
    (run : PayloadInitial W p q s F) (model : RoofSite S T U H p.point.1 q.point.1) :
    SiteBand.Tiling U p.point.1 q.point.1 F := by
  induction run with
  | collapsed eq => exact eq ▸ .nil _
  | repair run =>
    exact run.tiling model
  | allLeft _ _ ord _ strict =>
    exact .cons (.reversed (.cut _) (.cut _)) ⟨strict _ ⟨le_rfl,ord.le⟩,strict _ ⟨ord.le,le_rfl⟩,fun _ h => strict _ (Ioo_subset_Icc_self h)⟩ ord (.nil _)
  | allRight _ _ ord _ strict =>
    exact .cons (.reversed (.cut _) (.cut _)) ⟨strict _ ⟨le_rfl,ord.le⟩,strict _ ⟨ord.le,le_rfl⟩,fun _ h => strict _ (Ioo_subset_Icc_self h)⟩ ord (.nil _)
  | «prefix» _ _ e _ range strict _ ih =>
    exact .cons (.reversed (.cut _) (.equality e)) ⟨strict _ ⟨le_rfl,range.1⟩,trivial,fun _ h => strict _ ⟨h.1.le,h.2⟩⟩ range.1 (ih (model.restrict range.1.le le_rfl))
  | «suffix» _ _ e _ range strict _ ih =>
    exact (ih (model.restrict le_rfl range.2.le)).append (.cons (.reversed (.equality e) (.cut _))
      ⟨trivial,strict _ ⟨range.2,le_rfl⟩,fun _ h => strict _ ⟨h.1,h.2.le⟩⟩ range.2 (.nil _))

end DCH.Merger
