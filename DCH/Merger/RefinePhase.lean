module

public import DCH.Merger.SiteProbe
import Mathlib.Tactic

/-! Recursive finite-roof phase-I refinement from aligned boundaries.
An uncolored pivot either supplies a new point certificate or starts two
inversion scans. Every subsequent query uses one of the two open splitter
children, trimmed up to the scanned equality when required. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "C" => PointCertificate S T H
local notation "End" => SiteEnd S T H

/-- The current forward and backward edge views supplied at alignments. -/
abbrev EdgeWindows (S U : Finset Point) := (lo hi : ℝ) →
  Window (edges (UpperChain S)) lo hi × Window (edges (UpperChain U)) lo hi

structure SiteChoice (read : ℝ → SiteInput S) (p q : End) {xs : List ℝ} (s : Closed ℝ xs) where
  colors : ProtectedColoring xs.length
  geometric : SiteEnd.Bits read p q xs colors
  ordered : xs.Pairwise (· < ·)
  history : s.colors.Shrinks colors
  cut : ProbeCut read p q s colors ordered history

/-- A reported normal band includes its selected boundaries' half point
certificates and the gap between their facing alignments. -/
inductive Band (S T : Finset Point) (H : Finset Shortcut)
  | normal (l r : SiteEnd S T H)
  | inverted (l r : EdgeEquality S T H)

structure Discovered (W : EdgeWindows S U) (a x b : ℝ) (l r : EdgeEquality S T H) : Prop where
  leftScan : (scanBackward a x (W a x).1.middle.reverse (W a x).2.middle.reverse).hit = some l.point
  rightScan : (scanInversion x b (W x b).1.middle (W x b).2.middle).hit = some r.point
  left : l.point.1 ∈ Ico a x
  right : r.point.1 ∈ Ioc x b
  polarity : ∀ z ∈ Ioo l.point.1 r.point.1, roof (UpperChain U) z < roof (UpperChain S) z

inductive PhaseRun (read : ℝ → SiteInput S) (W : EdgeWindows S U) :
    (p q : End) → (xs : List ℝ) → Closed ℝ xs → List (Band S T H) → ℕ → Prop
  | zero (same : p.point.1 = q.point.1) : PhaseRun read W p q xs s [] 0
  | suspend {p q xs} {s later : Closed ℝ xs} (c : ProtectedColoring xs.length)
      (colors : SiteEnd.Bits read p q xs c) (ord : xs.Pairwise (· < ·)) (hm : s.colors.Shrinks c)
      (called : (s.query ord c hm).val = .pause later) (geometry : p.Ordered q)
      (gap : Nonempty (SlabWitness S T H p.toRight q.toLeft)) :
      PhaseRun read W p q xs s [.normal p q] 1
  | select {p q xs} {s : Closed ℝ xs} (choice : SiteChoice read p q s) (c : C)
      (origin : c.origin = (read choice.cut.x).p) (sepL : p.Ordered (.selected c)) (sepR : (SiteEnd.selected c).Ordered q)
      (left : PhaseRun read W p (.selected c) choice.cut.left.items (close choice.cut.left) A m)
      (right : PhaseRun read W (.selected c) q choice.cut.right.items (close choice.cut.right) B n) :
      PhaseRun read W p q xs s (A++B) (m+n+1)
  | invert {p q xs} {s : Closed ℝ xs} (choice : SiteChoice read p q s) (e f : EdgeEquality S T H)
      (found : Discovered W p.point.1 choice.cut.x q.point.1 e f)
      (left : let l := (trimSplitter .high e.point.1 choice.cut.left).1
        PhaseRun read W p (.equality e) l.items (close l) A m)
      (right : let r := (trimSplitter .low f.point.1 choice.cut.right).1
        PhaseRun read W (.equality f) q r.items (close r) B n) :
      PhaseRun read W p q xs s (A ++ .inverted e f :: B) (m+n+1)

def pendingVertices (S : Finset Point) (a b : ℝ) : Finset Point :=
  (vertexFinset S).filter (fun q => a < q.1 ∧ q.1 < b)

theorem pending_decreases {v : Point} (vertex : v ∈ upperVertices S) {a b l r : ℝ}
    (within : v.1 ∈ Ioo a b) (left : a ≤ l) (right : r ≤ b)
    (outside : v.1 ≤ l ∨ r ≤ v.1) : (pendingVertices S l r).card < (pendingVertices S a b).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨hv,hl,hr⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hv,left.trans_lt hl,hr.trans_le right⟩
  · intro eq
    have big : v ∈ pendingVertices S a b := Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr vertex,within⟩
    have narrow := (Finset.mem_filter.mp (eq.symm ▸ big : v ∈ pendingVertices S l r)).2
    rcases outside with h|h
    · exact narrow.1.not_ge h
    · exact narrow.2.not_ge h

/-- A site can collapse onto a single equality column after scanning a
whole side of an inversion. At positive width its established selected
boundaries must be disjoint. -/
def MayRefine (p q : End) : Prop := p.point.1 = q.point.1 ∨ p.Ordered q

theorem refinePhase {read : ℝ → SiteInput S} (W : EdgeWindows S U) (p q : End) (xs : List ℝ)
    (s : Closed ℝ xs) (rows : SiteRows read p.point q.point xs) (ord : MayRefine p q)
    (model : RoofSite S T U H p.point.1 q.point.1)
    (c : ProtectedColoring xs.length) (colors : SiteEnd.Bits read p q xs c) (hm : s.colors.Shrinks c) :
    ∃ bands calls, PhaseRun read W p q xs s bands calls := by
  rcases ord with same | ordered
  · exact ⟨[],0,.zero same⟩
  rcases siteProbe p q s rows ordered c colors hm with ⟨later,stop,gap⟩ | ⟨cut⟩
  · exact ⟨_,1,.suspend c colors rows.sorted hm stop ordered gap⟩
  obtain ⟨cut⟩ := cut
  let choice : SiteChoice read p q s := ⟨c,colors,rows.sorted,hm,cut⟩
  let v := read cut.x
  have pos : v.p.1 ∈ Ioo p.point.1 q.point.1 := by rw [show v.p.1 = cut.x from cut.key]; exact cut.interior
  have on := v.ray.vertex
  rcases model.invert_or_select on (Ioo_subset_Icc_self pos) with inside | inverted
  · obtain ⟨w,origin,sepL,sepR⟩ := p.select_pivot q v (Ioo_subset_Icc_self pos) cut.uncolored.1 cut.uncolored.2 inside
    have key : w.origin.1 = v.p.1 := congrArg Prod.fst origin
    have rowsL : SiteRows read p.point (SiteEnd.selected w).point cut.left.items := by simpa only [SiteEnd.point,origin] using cut.leftRows
    have rowsR : SiteRows read (SiteEnd.selected w).point q.point cut.right.items := by simpa only [SiteEnd.point,origin] using cut.rightRows
    have decL := pending_decreases on pos le_rfl (b := q.point.1) (r := w.origin.1) (key ▸ pos.2.le) (.inr key.le)
    have decR := pending_decreases on pos (l := w.origin.1) (key ▸ pos.1.le) le_rfl (.inl key.symm.le)
    obtain ⟨cL,geoL⟩ := SiteEnd.bits_exist p (.selected w) rowsL
    obtain ⟨cR,geoR⟩ := SiteEnd.bits_exist (.selected w) q rowsR
    obtain ⟨A,m,first⟩ := refinePhase W p (.selected w) cut.left.items (close cut.left) rowsL (.inr sepL)
      (model.restrict le_rfl sepR.1.le) cL geoL (TreeSplitter_close_shrinks cut.left cL)
    obtain ⟨B,n,second⟩ := refinePhase W (.selected w) q cut.right.items (close cut.right) rowsR (.inr sepR)
      (model.restrict sepL.1.le le_rfl) cR geoR (TreeSplitter_close_shrinks cut.right cR)
    exact ⟨_,_,.select choice w origin sepL sepR first second⟩
  · let x := cut.x
    have inv : roof (UpperChain U) x < roof (UpperChain S) x := by simpa only [v,cut.key,x] using inverted
    have lim := ordered.1
    have el := model.endpoint_height p ⟨le_rfl,lim.le⟩
    have er := model.endpoint_height q ⟨lim.le,le_rfl⟩
    obtain ⟨a,b,leftScan,rightScan,meetL,meetR,al,br,strict,_⟩ := discoverInvertedStreak
      (upperChain_increasing S) (upperChain_increasing U) (Ioo_subset_Icc_self cut.interior)
      (W p.point.1 x).1 (W p.point.1 x).2 (W x q.point.1).1 (W x q.point.1).2
      (fun z h => ⟨model.innerSpan z h,model.span h⟩) el er inv
    obtain ⟨e,he⟩ := (model.restrict le_rfl cut.interior.2.le).equality_record meetL
    obtain ⟨f,hf⟩ := (model.restrict cut.interior.1.le le_rfl).equality_record meetR
    subst a b
    have found : Discovered W p.point.1 x q.point.1 e f :=
      ⟨leftScan,rightScan,⟨meetL.1.1,al⟩,⟨br,meetR.1.2⟩,strict⟩
    let lt := (trimSplitter .high e.point.1 cut.left).1
    let rt := (trimSplitter .low f.point.1 cut.right).1
    have rowsL : SiteRows read p.point (SiteEnd.equality e).point lt.items :=
      cut.leftRows.trimRight e.point (by simpa only [v,cut.key,x] using al.le)
    have rowsR : SiteRows read (SiteEnd.equality f).point q.point rt.items :=
      cut.rightRows.trimLeft f.point (by simpa only [v,cut.key,x] using br.le)
    have canL : MayRefine p (.equality e) := by
      rcases meetL.1.1.eq_or_lt with eq|le
      · exact .inl eq
      · exact .inr ⟨le,by cases p <;> trivial⟩
    have canR : MayRefine (.equality f) q := by
      rcases meetR.1.2.eq_or_lt with eq|le
      · exact .inl eq
      · exact .inr ⟨le,by cases q <;> trivial⟩
    have decL := pending_decreases on pos le_rfl (r := e.point.1) (al.trans cut.interior.2).le (.inr (by simpa only [v,cut.key,x] using al.le))
    have decR := pending_decreases on pos (l := f.point.1) (cut.interior.1.trans br).le le_rfl (.inl (by simpa only [v,cut.key,x] using br.le))
    obtain ⟨cL,geoL⟩ := SiteEnd.bits_exist p (.equality e) rowsL
    obtain ⟨cR,geoR⟩ := SiteEnd.bits_exist (.equality f) q rowsR
    obtain ⟨A,m,first⟩ := refinePhase W p (.equality e) lt.items (close lt) rowsL canL
      (model.restrict le_rfl (al.trans cut.interior.2).le) cL geoL (TreeSplitter_close_shrinks lt cL)
    obtain ⟨B,n,second⟩ := refinePhase W (.equality f) q rt.items (close rt) rowsR canR
      (model.restrict (cut.interior.1.trans br).le le_rfl) cR geoR (TreeSplitter_close_shrinks rt cR)
    exact ⟨_,_,.invert choice e f found first second⟩
termination_by (pendingVertices S p.point.1 q.point.1).card
decreasing_by all_goals assumption

end DCH.Merger
