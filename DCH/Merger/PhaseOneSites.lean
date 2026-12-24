module

public import DCH.Merger.ClassifyOldEquality
import Mathlib.Tactic

/-! Phase-I initialization from an ordered sequence of old site boundaries
and retained splitter handles. Split a shared outer array once at each
successive boundary, compare the actual interpolated roof ordinate there,
and pass the resulting boundary classification to both incident sites. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter

variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "Old" => SiteEnd S V K
local notation "D" => UpperChain U
local notation "IEnd" => InitialEnd S T U H

inductive Updated (T U : Finset Point) (H : Finset Shortcut) : Old → Type
  | selected (p : PointCertificate S V K) (f : Former p T U H) : Updated T U H (.selected p)
  | equality (e : EdgeEquality S V K) (z : EdgeEquality S T H) (same : z.point=e.point) : Updated T U H (.equality e)
  | lost (e : EdgeEquality S V K) (above : roof (UpperChain U) e.point.1 < e.point.2) : Updated T U H (.equality e)

namespace Updated

def current {p : Old} : Updated T U H p → IEnd
  | .selected _ f => f.endpoint
  | .equality _ z _ => .fixed (.equality z)
  | .lost e h => .inverted e.point e.height h

theorem point {p : Old} (v : Updated T U H p) : v.current.point=p.point := by
  cases v with
  | selected _ f => exact f.point_eq
  | equality _ _ eq => exact eq
  | lost => rfl

theorem fresh (p : Old) (array : ColumnArray D) {lo hi : ℝ} (model : RoofSite S T U H lo hi)
    (range : p.point.1 ∈ Icc lo hi) (valid : array.Valid p.point.1)
    (shrink : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K) :
    ∃ f : Updated T U H p, f.current.inversions = (if (array.vertical p.point.1).2 < p.point.2 then 1 else 0) := by
  cases p with
  | selected p =>
    obtain ⟨f,obs⟩ := classifyFormer p array model range valid
    refine ⟨.selected p f,?_⟩
    cases f with
    | retains c eq =>
      have ok := mt obs.mpr (by simp [Former.red])
      simp [current,Former.endpoint,InitialEnd.inversions,SiteEnd.point,ok]
    | inverted h =>
      have ok := obs.mp rfl
      simp [current,Former.endpoint,InitialEnd.inversions,SiteEnd.point,ok]
  | equality e =>
    obtain ⟨v,same,obs⟩ := classifyOldEquality e array model range valid shrink
    by_cases above : (array.vertical e.point.1).2 < e.point.2
    · have on := array.vertical_on (upperChain_increasing U) valid (model.span range)
      have h := ((graph_roof (upperChain_increasing U) _).mp on).2
      rw [array.vertical_x] at h
      exact ⟨.lost e (h ▸ above),by simp [SiteEnd.point,current,InitialEnd.inversions,above]⟩
    · simp only [above,↓reduceIte] at obs
      obtain ⟨a,_,eq⟩ := obs
      exact ⟨.equality e a eq,by simp [SiteEnd.point,current,InitialEnd.inversions,above]⟩

def OldEquality : Old → Bool | .equality _ => true | .selected _ => false

theorem openCompatible {p q : Old} (a : Updated T U H p) (b : Updated T U H q)
    (edge : OldEquality p = true ∨ OldEquality q = true) (ord : p.point.1 ≤ q.point.1) :
    a.current.Compatible b.current := by
  have pos : a.current.point.1 ≤ b.current.point.1 := by simpa only [a.point,b.point] using ord
  rcases edge with left | right
  · cases a with
    | selected => simp [OldEquality] at left
    | lost => trivial
    | equality e z eq => exact InitialEnd.left_eq_compatible z b.current pos
  · cases b with
    | selected => simp [OldEquality] at right
    | lost => cases h : a.current <;> trivial
    | equality e z eq => exact InitialEnd.right_eq_compatible a.current z pos

end Updated

/-- A stable old subinterval uses its two real endpoint handles and its
open or suspended splitter. Inclusive splitter views retain both selected
boundary records. -/
inductive PreviousCell (read : ℝ → SiteInput S) : Old → Old → Type
  | suspended (p q : PointCertificate S V K) (xs : List ℝ) (s : Closed ℝ xs)
      (rows : SiteRows read p.origin q.origin xs) (apart : p.right.1 < q.left.1)
      (colors : SiteBits read p q xs s.colors) : PreviousCell read (.selected p) (.selected q)
  | opened (p q : Old) (s : Open ℝ) (rows : SiteRows read p.point q.point s.items)
      (edge : Updated.OldEquality p = true ∨ Updated.OldEquality q = true) (order : p.point.1 ≤ q.point.1) :
      PreviousCell read p q

theorem PreviousCell.order {read : ℝ → SiteInput S} {p q : Old} (s : PreviousCell read p q) : p.point.1 ≤ q.point.1 := by
  cases s with
  | suspended p q _ _ _ apart _ => exact p.origin_mem.2.trans (apart.le.trans q.origin_mem.1)
  | opened => assumption

inductive CellRun {read : ℝ → SiteInput S} (W : EdgeWindows S U) : {p q : Old} →
    (s : PreviousCell read p q) → Updated T U H p → Updated T U H q → List (SiteBand S T H) → Prop
  | suspended (p q : PointCertificate S V K) (xs : List ℝ) (s : Closed ℝ xs) (rows gap colors) (a b)
      (run : SelectedRun W s rows a b bands) :
      CellRun W (.suspended p q xs s rows gap colors) (.selected p a) (.selected q b) bands
  | opened (p q : Old) (s : Open ℝ) (rows edge ord) (a : Updated T U H p) (b : Updated T U H q)
      (run : InitialRun W read a.current b.current s bands) : CellRun W (.opened p q s rows edge ord) a b bands

theorem repairCell {read : ℝ → SiteInput S} (W : EdgeWindows S U) {p q : Old} (s : PreviousCell read p q)
    (a : Updated T U H p) (b : Updated T U H q) (model : RoofSite S T U H p.point.1 q.point.1)
    (shrink : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K) :
    ∃ bands, CellRun W s a b bands ∧ SiteBand.Tiling U p.point.1 q.point.1 bands := by
  cases s with
  | suspended p q xs s rows gap hist =>
    cases a with
    | selected _ a =>
      cases b with
      | selected _ b =>
        obtain ⟨F,h⟩ := repairSelectedSite W p q a b s rows gap hist shrink model
        exact ⟨F,.suspended p q xs s rows gap hist a b h,h.certificate model⟩
  | opened p q s rows edge ord =>
    have m : RoofSite S T U H a.current.point.1 b.current.point.1 := by rwa [a.point,b.point]
    obtain ⟨F,h⟩ := repairInitial W a.current b.current s (by simpa only [a.point,b.point] using rows)
      (by simpa only [a.point,b.point] using ord) (a.openCompatible b edge ord) m
    exact ⟨F,.opened p q s rows edge ord a b h,by simpa only [a.point,b.point] using h.certificate m⟩

inductive PreviousSites (read : ℝ → SiteInput S) : Old → Old → Type
  | done (p : Old) : PreviousSites read p p
  | step {p q r : Old} (s : PreviousCell read p q) (tail : PreviousSites read q r) : PreviousSites read p r

namespace PreviousSites

def cuts {read : ℝ → SiteInput S} {p q : SiteEnd S V K} : PreviousSites (V := V) (K := K) read p q → List ℝ
  | .done _ => []
  | .step (q := q) _ tail => q.point.1 :: tail.cuts

theorem order {read : ℝ → SiteInput S} {p q : SiteEnd S V K} (sites : PreviousSites read p q) : p.point.1 ≤ q.point.1 := by
  induction sites with
  | done => rfl
  | step s _ ih => exact s.order.trans ih

end PreviousSites

inductive Dispatched {read : ℝ → SiteInput S} (W : EdgeWindows S U) : {p q : Old} →
    (s : PreviousSites read p q) → Updated T U H p → ColumnArray D → List (SiteBand S T H) → Prop
  | done (p : Old) (a : Updated T U H p) (arr : ColumnArray D) : Dispatched W (.done p) a arr []
  | step {p q r : Old} {cell : PreviousCell read p q} {tail : PreviousSites read q r}
      (arr : ColumnArray D) (a : Updated T U H p) (b : Updated T U H q)
      (compared : b.current.inversions = (if (arr.align q.point.1).2.2.1.2 < q.point.2 then 1 else 0))
      (run : CellRun W cell a b Front)
      (rest : Dispatched W tail b (arr.align q.point.1).2.1 Back) :
      Dispatched W (.step cell tail) a arr (Front++Back)

theorem initializePhaseOne {read : ℝ → SiteInput S} (W : EdgeWindows S U) {p q : Old} (sites : PreviousSites read p q)
    (arr : ColumnArray D) (valid : ∀ x ∈ Icc p.point.1 q.point.1, arr.Valid x)
    (model : RoofSite S T U H p.point.1 q.point.1)
    (shrink : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K) :
    ∃ (a : Updated T U H p) (F : List (SiteBand S T H)),
      a.current.inversions = (if (arr.vertical p.point.1).2 < p.point.2 then 1 else 0) ∧
      Dispatched W sites a arr F ∧ SiteBand.Tiling U p.point.1 q.point.1 F ∧
      let z := arr.splitSites sites.cuts
      z.work+(z.cuts.map (fun e => SplitArray.potential e.1.keys.size)).sum+SplitArray.potential z.last.keys.size ≤
        SplitArray.potential arr.keys.size+11*sites.cuts.length := by
  have start := Updated.fresh p arr model ⟨le_rfl,sites.order⟩ (valid _ ⟨le_rfl,sites.order⟩) shrink
  obtain ⟨a,compared⟩ := start
  have run (a : Updated T U H p) : ∃ F, Dispatched W sites a arr F ∧ SiteBand.Tiling U p.point.1 q.point.1 F := by
    clear compared
    rename_i a₀
    clear a₀
    induction sites generalizing arr with
    | done => exact ⟨[],.done _ _ _,.nil _⟩
    | @step p q r cell tail ih =>
      have loc : q.point.1 ∈ Icc p.point.1 r.point.1 := ⟨cell.order,tail.order⟩
      obtain ⟨b,out⟩ := Updated.fresh q arr model loc (valid _ loc) shrink
      obtain ⟨F,seg,cover⟩ := repairCell W cell a b (model.restrict le_rfl tail.order) shrink
      obtain ⟨back,more,covered⟩ := ih (arr.right q.point.1)
        (fun x hx => arr.valid_right (valid _ loc) (valid _ ⟨cell.order.trans hx.1,hx.2⟩) hx.1)
        (model.restrict cell.order le_rfl) b
      exact ⟨_,.step arr a b out seg more,cover.append covered⟩
  obtain ⟨F,steps,tile⟩ := run a
  exact ⟨a,F,compared,steps,tile,arr.splitSites_cost sites.cuts⟩

end DCH.Merger
