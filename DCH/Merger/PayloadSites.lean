module

public import DCH.Merger.PayloadResume
import Mathlib.Tactic

/-! Complete the first-phase dispatch on concrete stored payload
handles, preserving old search state at both selected boundaries. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "Old" => SiteEnd S V K
local notation "D" => UpperChain U

inductive StoredCell : Old → Old → Type
  | suspended (p q : PointCertificate S V K) (s : PayloadState S)
      (rows : SliceRows p.origin q.origin s.rows) (apart : p.right.1 < q.left.1)
      (colors : s.rows.Realizes (fun v => v.test (some p.right) (some q.left)) s.old) : StoredCell (.selected p) (.selected q)
  | opened (p q : Old) (s : Slice (SiteInput S)) (rows : SliceRows p.point q.point s)
      (edge : Updated.OldEquality p = true ∨ Updated.OldEquality q = true) (order : p.point.1 ≤ q.point.1) :
      StoredCell p q

theorem StoredCell.order {p q : Old} (s : StoredCell p q) : p.point.1 ≤ q.point.1 := by
  cases s with
  | suspended p q _ _ apart _ => exact p.origin_mem.2.trans (apart.le.trans q.origin_mem.1)
  | opened => assumption

inductive StoredCellRun (W : EdgeWindows S U) : {p q : Old} →
    (s : StoredCell p q) → Updated T U H p → Updated T U H q → List (SiteBand S T H) → Prop
  | suspended (p q : PointCertificate S V K) (s : PayloadState S) (rows gap colors) (a b)
      (run : ResumeRun W s a b bands) :
      StoredCellRun W (.suspended p q s rows gap colors) (.selected p a) (.selected q b) bands
  | opened (p q : Old) (s : Slice (SiteInput S)) (rows edge ord) (a : Updated T U H p) (b : Updated T U H q)
      (run : PayloadInitial W a.current b.current s bands) : StoredCellRun W (.opened p q s rows edge ord) a b bands

theorem repairStoredCell (W : EdgeWindows S U) {p q : Old} (s : StoredCell p q)
    (a : Updated T U H p) (b : Updated T U H q) (model : RoofSite S T U H p.point.1 q.point.1)
    (shrink : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K) :
    ∃ bands, StoredCellRun W s a b bands ∧ SiteBand.Tiling U p.point.1 q.point.1 bands := by
  cases s with
  | suspended p q s rows gap hist =>
    cases a with
    | selected _ a =>
      cases b with
      | selected _ b =>
        obtain ⟨F,h,tile⟩ := resume_site W p q a b s rows gap hist shrink model
        exact ⟨F,.suspended p q s rows gap hist a b h,tile⟩
  | opened p q s rows edge ord =>
    have m : RoofSite S T U H a.current.point.1 b.current.point.1 := by rwa [a.point,b.point]
    obtain ⟨F,h⟩ := repairPayloadInitial W a.current b.current s (by simpa only [a.point,b.point] using rows)
      (by simpa only [a.point,b.point] using ord) (a.openCompatible b edge ord) m
    exact ⟨F,.opened p q s rows edge ord a b h,by simpa only [a.point,b.point] using h.certificate m⟩

inductive StoredSites : Old → Old → Type
  | done (p : Old) : StoredSites p p
  | step {p q r : Old} (s : StoredCell p q) (tail : StoredSites q r) : StoredSites p r

namespace StoredSites

def cuts {p q : SiteEnd S V K} : StoredSites (V := V) (K := K) p q → List ℝ
  | .done _ => []
  | .step (q := q) _ tail => q.point.1 :: tail.cuts

theorem order {p q : SiteEnd S V K} (sites : StoredSites p q) : p.point.1 ≤ q.point.1 := by
  induction sites with
  | done => rfl
  | step s _ ih => exact s.order.trans ih

end StoredSites

inductive StoredDispatch (W : EdgeWindows S U) : {p q : Old} →
    (s : StoredSites p q) → Updated T U H p → ColumnArray D → List (SiteBand S T H) → Prop
  | done (p : Old) (a : Updated T U H p) (arr : ColumnArray D) : StoredDispatch W (.done p) a arr []
  | step {p q r : Old} {cell : StoredCell p q} {tail : StoredSites q r}
      (arr : ColumnArray D) (a : Updated T U H p) (b : Updated T U H q)
      (compared : b.current.inversions = (if (arr.align q.point.1).2.2.1.2 < q.point.2 then 1 else 0))
      (run : StoredCellRun W cell a b Front)
      (rest : StoredDispatch W tail b (arr.align q.point.1).2.1 Back) :
      StoredDispatch W (.step cell tail) a arr (Front++Back)

theorem initializeStoredPhase (W : EdgeWindows S U) {p q : Old} (sites : StoredSites p q)
    (arr : ColumnArray D) (valid : ∀ x ∈ Icc p.point.1 q.point.1, arr.Valid x)
    (model : RoofSite S T U H p.point.1 q.point.1)
    (shrink : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K) :
    ∃ (a : Updated T U H p) (F : List (SiteBand S T H)),
      a.current.inversions = (if (arr.vertical p.point.1).2 < p.point.2 then 1 else 0) ∧
      StoredDispatch W sites a arr F ∧ SiteBand.Tiling U p.point.1 q.point.1 F ∧
      let z := arr.splitSites sites.cuts
      z.work+(z.cuts.map (fun e => SplitArray.potential e.1.keys.size)).sum+SplitArray.potential z.last.keys.size ≤
        SplitArray.potential arr.keys.size+11*sites.cuts.length := by
  have start := Updated.fresh p arr model ⟨le_rfl,sites.order⟩ (valid _ ⟨le_rfl,sites.order⟩) shrink
  obtain ⟨a,compared⟩ := start
  have run (a : Updated T U H p) : ∃ F, StoredDispatch W sites a arr F ∧ SiteBand.Tiling U p.point.1 q.point.1 F := by
    clear compared
    rename_i a₀
    clear a₀
    induction sites generalizing arr with
    | done => exact ⟨[],.done _ _ _,.nil _⟩
    | @step p q r cell tail ih =>
      have loc : q.point.1 ∈ Icc p.point.1 r.point.1 := ⟨cell.order,tail.order⟩
      obtain ⟨b,out⟩ := Updated.fresh q arr model loc (valid _ loc) shrink
      obtain ⟨F,seg,cover⟩ := repairStoredCell W cell a b (model.restrict le_rfl tail.order) shrink
      obtain ⟨back,more,covered⟩ := ih (arr.right q.point.1)
        (fun x hx => arr.valid_right (valid _ loc) (valid _ ⟨cell.order.trans hx.1,hx.2⟩) hx.1)
        (model.restrict cell.order le_rfl) b
      exact ⟨_,.step arr a b out seg more,cover.append covered⟩
  obtain ⟨F,steps,tile⟩ := run a
  exact ⟨a,F,compared,steps,tile,arr.splitSites_cost sites.cuts⟩

end DCH.Merger
