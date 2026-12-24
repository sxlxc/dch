module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open TieBookWrapper (Heap)
open scoped Classical

theorem corner_of_cross {a b l r : Point} (hab : a.1 < b.1) (hlr : l.1 < r.1)
    (ha : a.2 ≤ lineYAt l r a.1) (hb : lineYAt l r b.1 < b.2) :
    let m := homMeet a b l r; let P : Point := (m.1 / m.2.2, m.2.1 / m.2.2)
    m.2.2 ≠ 0 ∧ a.1 ≤ P.1 ∧ P.1 < b.1 ∧ P.2 = lineYAt a b P.1 ∧ P.2 = lineYAt l r P.1 ∧
    (∀ z ∈ Icc a.1 P.1, lineYAt a b z ≤ lineYAt l r z) ∧
    (∀ z ∈ Icc P.1 b.1, lineYAt l r z ≤ lineYAt a b z) := by
  have dx1 : 0 < b.1 - a.1 := sub_pos.mpr hab; have dx2 : 0 < r.1 - l.1 := sub_pos.mpr hlr
  have hdiff : (b.2 - a.2) * (r.1 - l.1) - (r.2 - l.2) * (b.1 - a.1) > 0 := by
    simp only [lineYAt] at ha hb
    have h1 := mul_le_mul_of_nonneg_right ha dx2.le; have h2 := mul_lt_mul_of_pos_right hb dx2
    field_simp [dx2.ne'] at h1 h2; nlinarith
  have hden : (homMeet a b l r).2.2 = -((b.2 - a.2) * (r.1 - l.1) - (r.2 - l.2) * (b.1 - a.1)) := by
    simp only [homMeet, homCross, homLine]; ring
  have nz : (homMeet a b l r).2.2 ≠ 0 := by linarith
  set P : Point := ((homMeet a b l r).1 / (homMeet a b l r).2.2, (homMeet a b l r).2.1 / (homMeet a b l r).2.2)
  have hp1 : P.2 = lineYAt a b P.1 := meet_height hab nz
  have hp2 : P.2 = lineYAt l r P.1 := by
    dsimp only [P, lineYAt]; field_simp [dx2.ne', nz]; simp only [homMeet, homCross, homLine]; ring
  have lin (z : ℝ) : lineYAt a b z - lineYAt l r z =
      ((b.2 - a.2) * (r.1 - l.1) - (r.2 - l.2) * (b.1 - a.1)) / ((b.1 - a.1) * (r.1 - l.1)) * (z - P.1) := by
    have hz : lineYAt a b P.1 = lineYAt l r P.1 := hp1.symm.trans hp2
    simp only [lineYAt] at hz ⊢; field_simp [dx1.ne', dx2.ne'] at hz ⊢; linear_combination hz
  have pos : 0 < ((b.2 - a.2) * (r.1 - l.1) - (r.2 - l.2) * (b.1 - a.1)) / ((b.1 - a.1) * (r.1 - l.1)) :=
    div_pos hdiff (mul_pos dx1 dx2)
  have hza : lineYAt a b a.1 - lineYAt l r a.1 ≤ 0 := by rw [show lineYAt a b a.1 = a.2 by simp [lineYAt]]; linarith
  have hzb : 0 < lineYAt a b b.1 - lineYAt l r b.1 := by
    rw [show lineYAt a b b.1 = b.2 by simp [lineYAt]; field_simp [dx1.ne']; ring]; linarith
  rw [lin a.1] at hza; rw [lin b.1] at hzb
  refine ⟨nz, by nlinarith, by nlinarith, hp1, hp2, fun z hz => by have := lin z; nlinarith [hz.2],
    fun z hz => by have := lin z; nlinarith [hz.1]⟩

theorem corner_of_cross_right {a b l r : Point} (hab : a.1 < b.1) (hlr : l.1 < r.1)
    (ha : lineYAt l r a.1 < a.2) (hb : b.2 ≤ lineYAt l r b.1) :
    let m := homMeet a b l r; let P : Point := (m.1 / m.2.2, m.2.1 / m.2.2)
    m.2.2 ≠ 0 ∧ a.1 < P.1 ∧ P.1 ≤ b.1 ∧ P.2 = lineYAt a b P.1 ∧ P.2 = lineYAt l r P.1 ∧
    (∀ z ∈ Icc a.1 P.1, lineYAt l r z ≤ lineYAt a b z) ∧
    (∀ z ∈ Icc P.1 b.1, lineYAt a b z ≤ lineYAt l r z) := by
  have dx1 : 0 < b.1 - a.1 := sub_pos.mpr hab; have dx2 : 0 < r.1 - l.1 := sub_pos.mpr hlr
  have hdiff : (r.2 - l.2) * (b.1 - a.1) - (b.2 - a.2) * (r.1 - l.1) > 0 := by
    simp only [lineYAt] at ha hb
    have h1 := mul_lt_mul_of_pos_right ha dx2; have h2 := mul_le_mul_of_nonneg_right hb dx2.le
    field_simp [dx2.ne'] at h1 h2; nlinarith
  have hden : (homMeet a b l r).2.2 = (r.2 - l.2) * (b.1 - a.1) - (b.2 - a.2) * (r.1 - l.1) := by
    simp only [homMeet, homCross, homLine]; ring
  have nz : (homMeet a b l r).2.2 ≠ 0 := by linarith
  set P : Point := ((homMeet a b l r).1 / (homMeet a b l r).2.2, (homMeet a b l r).2.1 / (homMeet a b l r).2.2)
  have hp1 : P.2 = lineYAt a b P.1 := meet_height hab nz
  have hp2 : P.2 = lineYAt l r P.1 := by
    dsimp only [P, lineYAt]; field_simp [dx2.ne', nz]; simp only [homMeet, homCross, homLine]; ring
  have lin (z : ℝ) : lineYAt l r z - lineYAt a b z =
      ((r.2 - l.2) * (b.1 - a.1) - (b.2 - a.2) * (r.1 - l.1)) / ((b.1 - a.1) * (r.1 - l.1)) * (z - P.1) := by
    have hz : lineYAt a b P.1 = lineYAt l r P.1 := hp1.symm.trans hp2
    simp only [lineYAt] at hz ⊢; field_simp [dx1.ne', dx2.ne'] at hz ⊢; linear_combination -hz
  have pos : 0 < ((r.2 - l.2) * (b.1 - a.1) - (b.2 - a.2) * (r.1 - l.1)) / ((b.1 - a.1) * (r.1 - l.1)) :=
    div_pos hdiff (mul_pos dx1 dx2)
  have hza : lineYAt l r a.1 - lineYAt a b a.1 < 0 := by rw [show lineYAt a b a.1 = a.2 by simp [lineYAt]]; linarith
  have hzb : 0 ≤ lineYAt l r b.1 - lineYAt a b b.1 := by
    rw [show lineYAt a b b.1 = b.2 by simp [lineYAt]; field_simp [dx1.ne']; ring]; linarith
  rw [lin a.1] at hza; rw [lin b.1] at hzb
  refine ⟨nz, by nlinarith, by nlinarith, hp1, hp2, fun z hz => by have := lin z; nlinarith [hz.2],
    fun z hz => by have := lin z; nlinarith [hz.1]⟩

variable {x : Data} {sd : Bool} {f : Heap} {τ : Params} {T : Finset Point} {H : Finset Shortcut}

theorem ClippedSurface.roof_on_edge (s : ClippedSurface x sd f τ T H) {u v : Loc}
    (pair : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) u v) {z : ℝ}
    (hz : z ∈ Icc (u.eval τ).1 (v.eval τ).1) :
    Spans (UpperChain T) z ∧ roof (UpperChain T) z = lineYAt (u.eval τ) (v.eval τ) z := by
  obtain ⟨pre, post, eq⟩ := pair
  have eMem : Edge.mk (u.eval τ) (v.eval τ) ∈ edges (UpperChain T) := by
    rw [← s.lane.chain.order, eq, List.map_append, List.map_cons, List.map_cons, edges_append]
    exact List.mem_append_right _ List.mem_cons_self
  have onG : Graph (edges (UpperChain T)) (z, lineYAt (u.eval τ) (v.eval τ) z) :=
    ⟨_, eMem, hz, lineYAt_eq_edgeHeight⟩
  obtain ⟨sp, h⟩ := (graph_roof (upperChain_increasing T) _).mp onG
  exact ⟨sp, h.symm⟩

theorem ClippedSurface.roof_clipped_eq (s : ClippedSurface x sd f τ T H) {z y : ℝ}
    (sp : Spans (UpperChain T) z) (leT : y ≤ roof (UpperChain T) z)
    (leC : ∀ sc ∈ x.family τ sd, y ≤ sc.height z)
    (hi : roof (UpperChain T) z ≤ y ∨ ∃ sc ∈ x.family τ sd, sc.height z ≤ y) :
    roof (UpperChain (discretize T H)) z = y := by
  have mem : (z, y) ∈ upperClosure (discretize T H) := by
    rw [discretize_exact, ← s.region, mem_clippedRegion]; exact ⟨closure_iff_roof.mpr ⟨sp, leT⟩, leC⟩
  have up : (z, roof (UpperChain (discretize T H)) z) ∈ clippedRegion (upperClosure T) (x.family τ sd) := by
    rw [s.region, ← discretize_exact]; exact closure_iff_roof.mpr ⟨(closure_iff_roof.mp mem).1, le_rfl⟩
  refine le_antisymm ?_ (closure_iff_roof.mp mem).2
  rcases hi with h | ⟨sc, ms, h⟩
  · exact (closure_iff_roof.mp (mem_clippedRegion.mp up).1).2.trans h
  · exact ((mem_clippedRegion.mp up).2 sc ms).trans h

theorem ClippedSurface.roof_on_clear_edge (s : ClippedSurface x sd f τ T H) {u v : Loc}
    (pair : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) u v)
    (cu : u.shortcut = none) (cv : v.shortcut = none) {z : ℝ}
    (hz : z ∈ Icc (u.eval τ).1 (v.eval τ).1) :
    roof (UpperChain (discretize T H)) z = lineYAt (u.eval τ) (v.eval τ) z := by
  obtain ⟨sp, hT⟩ := s.roof_on_edge pair hz
  have lt := (pair.eval s.lane.chain.order).2.2.1
  refine s.roof_clipped_eq sp hT.ge (fun sc ms => ?_) (.inl hT.le)
  have sh (z : ℝ) : sc.height z = lineYAt sc.left sc.right z := by simp only [Shortcut.height, lineYAt, edgeSlope]; ring
  rw [sh]; exact lineYAt_le_linear lt hz (sh _ ▸ s.clear_below pair.mem.1 cu ms) (sh _ ▸ s.clear_below pair.mem.2 cv ms)

end DCH.Unified.Merger.TwoPhaseEngine.Wing
