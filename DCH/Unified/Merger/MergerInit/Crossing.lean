module

public import DCH.Unified.Merger.MergerBands
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

def Rising (a b c d : Point) : Prop :=
  0 < orientReal c d a ∧ orientReal c d b < 0 ∧
  orientReal a b c < 0 ∧ 0 < orientReal a b d

def abscissa (a b : Edge) :=
  (b.intercept - a.intercept) / (edgeSlope a.l a.r - edgeSlope b.l b.r)

theorem oriented (a b p : Point) (lt : a.1 < b.1) :
    orientReal a b p = (p.2 - edgeHeight a b p.1) * (b.1-a.1) := by
  unfold orientReal edgeHeight edgeSlope
  field_simp [sub_ne_zero.mpr lt.ne']
  ring

theorem meetFormula (a b : Edge) (ha : a.l.1 < a.r.1) (hb : b.l.1 < b.r.1)
    (neq : edgeSlope a.l a.r ≠ edgeSlope b.l b.r) :
    let m := homMeet a.l a.r b.l b.r
    m.2.2 ≠ 0 ∧ m.1 / m.2.2 = abscissa a b := by
  let k := (a.r.1-a.l.1)*(b.r.1-b.l.1)
  have hk : 0 < k := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  have w : (homMeet a.l a.r b.l b.r).2.2 =
      (edgeSlope b.l b.r - edgeSlope a.l a.r)*k := by
    dsimp [homMeet,homLine,homCross,k,edgeSlope]
    field_simp [sub_ne_zero.mpr ha.ne',sub_ne_zero.mpr hb.ne']
    ring
  have x : (homMeet a.l a.r b.l b.r).1 = (a.intercept - b.intercept)*k := by
    dsimp [homMeet,homLine,homCross,k,Edge.intercept,edgeSlope]
    field_simp [sub_ne_zero.mpr ha.ne',sub_ne_zero.mpr hb.ne']
    ring
  dsimp only
  rw [w,x,mul_div_mul_right _ _ hk.ne']
  exact ⟨mul_ne_zero (sub_ne_zero.mpr neq.symm) hk.ne',by
    rw [← neg_div_neg_eq,neg_sub,neg_sub];rfl⟩

private theorem straddle {m u a b c d : ℝ} (ab : a < b) :
    (0 < m*a-u ∧ m*b-u < 0 ∧ 0 < m*c-u ∧ m*d-u < 0) ↔
    m < 0 ∧ a < u/m ∧ u/m < b ∧ c < u/m ∧ u/m < d := by
  by_cases neg : m < 0
  · rw [lt_div_iff_of_neg neg,div_lt_iff_of_neg neg,lt_div_iff_of_neg neg,div_lt_iff_of_neg neg]
    simp only [neg,true_and,sub_pos,sub_neg,mul_comm m]
  have h := mul_le_mul_of_nonneg_left ab.le (le_of_not_gt neg)
  exact iff_of_false (fun ⟨x,y,_⟩ => by linarith) (fun e => neg e.1)

theorem rising_iff (a b : Edge) (ha : a.l.1 < a.r.1) (hb : b.l.1 < b.r.1) :
    Rising a.l a.r b.l b.r ↔
      edgeSlope a.l a.r < edgeSlope b.l b.r ∧
      a.l.1 < abscissa a b ∧ abscissa a b < a.r.1 ∧
      b.l.1 < abscissa a b ∧ abscissa a b < b.r.1 := by
  let m := edgeSlope a.l a.r - edgeSlope b.l b.r
  let u := b.intercept - a.intercept
  have ea (q : Point) (hq : q.2 = edgeHeight a.l a.r q.1) :
      q.2 - edgeHeight b.l b.r q.1 = m*q.1-u := by
    rw [hq];dsimp [edgeHeight,m,u,Edge.intercept];ring
  have eb (q : Point) (hq : q.2 = edgeHeight b.l b.r q.1) :
      q.2 - edgeHeight a.l a.r q.1 = -(m*q.1-u) := by
    rw [hq];dsimp [edgeHeight,m,u,Edge.intercept];ring
  have neg {x y : ℝ} (hy : 0 < y) : x*y < 0 ↔ x < 0 := by
    simpa using (show x*y < 0*y ↔ x < 0 from mul_lt_mul_iff_left₀ hy)
  rw [Rising,oriented _ _ _ hb,oriented _ _ _ hb,oriented _ _ _ ha,oriented _ _ _ ha,
    ea a.l (by simp [edgeHeight]),ea a.r (Edge.on_right (e:=a) (.inl ha)).2,
    eb b.l (by simp [edgeHeight]),eb b.r (Edge.on_right (e:=b) (.inl hb)).2,
    mul_pos_iff_of_pos_right (sub_pos.mpr hb),neg (sub_pos.mpr hb),
    neg (sub_pos.mpr ha),mul_pos_iff_of_pos_right (sub_pos.mpr ha),
    neg_neg_iff_pos,neg_pos,straddle ha]
  simp [m,u,abscissa,sub_neg]

theorem proper_meet {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point))
    (dis : Disjoint S T) {a b : Edge} (ma : a ∈ edges (UpperChain S))
    (mb : b ∈ edges (UpperChain T)) {c : Overlay.Contact} (hit : intersect a b = some c) :
    a.l.1 < c.lo ∧ c.lo < a.r.1 ∧ b.l.1 < c.lo ∧ c.lo < b.r.1 ∧
    edgeSlope a.l a.r ≠ edgeSlope b.l b.r ∧ c.lo = abscissa a b := by
  let p := (c.lo,edgeHeight c.edge.l c.edge.r c.lo)
  have on : c.On p := ⟨⟨le_rfl,(intersect_bounds hit).2.1⟩,rfl⟩
  obtain ⟨x,y⟩ := (intersect_spec a b p).mp ⟨c,hit,on⟩
  have rev : GeneralPosition (T ∪ S : Finset Point) := by rwa [Finset.union_comm]
  obtain ⟨aa,u⟩ := proper_edge gp dis ma x ((upperHull_iff_graph_or_ray _).mpr (.inl ⟨_,mb,y⟩))
  obtain ⟨bb,v⟩ := proper_edge rev dis.symm mb y ((upperHull_iff_graph_or_ray _).mpr (.inl ⟨_,ma,x⟩))
  have ne := crossing_slopes gp dis aa bb x.2 y.2
  refine ⟨u.1,u.2,v.1,v.2,ne,?_⟩
  unfold intersect at hit
  simp only [ne,↓reduceIte] at hit
  split_ifs at hit; cases hit
  rfl

theorem crossing_iff {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point))
    (dis : Disjoint S T) {a b : Edge} (ma : a ∈ edges (UpperChain S))
    (mb : b ∈ edges (UpperChain T)) :
    (Rising a.l a.r b.l b.r ∨ Rising b.l b.r a.l a.r) ↔ ∃ c, intersect a b = some c := by
  have ha := (edges_ordered (upperChain_increasing S)).1 a ma
  have hb := (edges_ordered (upperChain_increasing T)).1 b mb
  have sym : abscissa b a = abscissa a b := by
    unfold abscissa;rw [← neg_div_neg_eq,neg_sub,neg_sub]
  constructor
  · intro h
    rcases ha with ha|ha
    case inr => simp [Rising,ha,orientReal] at h
    rcases hb with hb|hb
    case inr => simp [Rising,hb,orientReal] at h
    rw [rising_iff a b ha hb,rising_iff b a hb ha,sym] at h
    have w : max a.l.1 b.l.1 ≤ abscissa a b ∧ abscissa a b ≤ min a.r.1 b.r.1 := by
      rw [max_le_iff,le_min_iff];rcases h with h|h <;> constructor <;> constructor <;> linarith
    have ne : edgeSlope a.l a.r ≠ edgeSlope b.l b.r := by rcases h with h|h <;> linarith
    simp [intersect,ne,not_lt.mpr (w.1.trans w.2),show
      max a.l.1 b.l.1 ≤ (b.intercept-a.intercept)/(edgeSlope a.l a.r-edgeSlope b.l b.r) ∧
      (b.intercept-a.intercept)/(edgeSlope a.l a.r-edgeSlope b.l b.r) ≤ min a.r.1 b.r.1 from w]
  rintro ⟨c,hit⟩
  obtain ⟨l,r,u,v,ne,eq⟩ := proper_meet gp dis ma mb hit
  rw [rising_iff a b (l.trans r) (u.trans v),rising_iff b a (u.trans v) (l.trans r),sym,← eq]
  exact (lt_or_gt_of_ne ne).imp (fun z => ⟨z,l,r,u,v⟩) (fun z => ⟨z,u,v,l,r⟩)

end DCH.Unified.Merger.MergerInit
