module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedRoof
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open TieBookWrapper (Heap)
open scoped Classical

variable {x : Data} {sd : Bool} {f : Heap} {τ : Params} {T : Finset Point} {H : Finset Shortcut}

theorem shortcut_height_eq (sc : Shortcut) (z : ℝ) : sc.height z = lineYAt sc.left sc.right z := by
  simp only [Shortcut.height, lineYAt, edgeSlope]; ring

private theorem edge_cases_lt {L : List Point} (h : L.Pairwise (·.1 < ·.1)) {a b : Point}
    (m : Edge.mk a b ∈ edges L) : (a = b ∧ a ∈ L) ∨ a.1 < b.1 := by
  induction L using edges.induct with
  | case1 => simp [edges] at m
  | case2 u => simp [edges] at m; exact .inl ⟨m.1.trans m.2.symm, m.1 ▸ List.mem_singleton_self u⟩
  | case3 u v t ih =>
    obtain ⟨hu, hv⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp m with eq | mt
    · cases eq; exact .inr (hu _ List.mem_cons_self)
    · exact (ih hv mt).imp (fun ⟨e, hm⟩ => ⟨e, List.mem_cons_of_mem _ hm⟩) id

theorem ClippedSurface.roof_at_vertex (s : ClippedSurface x sd f τ T H) {w : Loc} (mw : w ∈ x.lane sd) :
    Spans (UpperChain T) (w.eval τ).1 ∧ roof (UpperChain T) (w.eval τ).1 = (w.eval τ).2 := by
  have hw : w.eval τ ∈ upperVertices T := mem_upperChain.mp (s.lane.chain.order ▸ List.mem_map_of_mem mw)
  exact ⟨⟨⟨_, mem_upperChain.mpr hw, le_rfl⟩, _, mem_upperChain.mpr hw, le_rfl⟩, (RoofSite.vertex_height hw).symm⟩

theorem ClippedSurface.roof_at_clear (s : ClippedSurface x sd f τ T H) {w : Loc} (mw : w ∈ x.lane sd)
    (cl : w.shortcut = none) : roof (UpperChain (discretize T H)) (w.eval τ).1 = (w.eval τ).2 := by
  obtain ⟨sp, hT⟩ := s.roof_at_vertex mw
  exact s.roof_clipped_eq sp hT.ge (fun sc ms => s.clear_below mw cl ms) (.inl hT.le)

theorem ClippedSurface.roof_in_interval (s : ClippedSurface x sd f τ T H) {a b : Loc}
    (ma : a ∈ x.lane sd) (mb : b ∈ x.lane sd) {z : ℝ} (hz : z ∈ Ioo (a.eval τ).1 (b.eval τ).1) :
    (∃ w ∈ x.lane sd, (w.eval τ).1 = z ∧ roof (UpperChain T) z = (w.eval τ).2) ∨
    ∃ p q : Loc, DisjointCoreCreate.Bridge.Consecutive (x.lane sd) p q ∧
      (a.eval τ).1 ≤ (p.eval τ).1 ∧ (q.eval τ).1 ≤ (b.eval τ).1 ∧
      z ∈ Icc (p.eval τ).1 (q.eval τ).1 ∧ roof (UpperChain T) z = lineYAt (p.eval τ) (q.eval τ) z := by
  have ha : a.eval τ ∈ UpperChain T := s.lane.chain.order ▸ List.mem_map_of_mem ma
  have hb : b.eval τ ∈ UpperChain T := s.lane.chain.order ▸ List.mem_map_of_mem mb
  obtain ⟨⟨p', q'⟩, he, hmem, hy⟩ :=
    (graph_roof (upperChain_increasing T) (z, roof (UpperChain T) z)).mpr ⟨⟨⟨_, ha, hz.1.le⟩, _, hb, hz.2.le⟩, rfl⟩
  rcases edge_cases_lt (upperChain_increasing T) he with ⟨rfl, hp'⟩ | hlt
  · have hzp : p'.1 = z := le_antisymm hmem.1 hmem.2
    obtain ⟨w, mw, ew⟩ := List.mem_map.mp (s.lane.chain.order.symm ▸ hp')
    exact .inl ⟨w, mw, ew.symm ▸ hzp, by rw [← hzp, ← ew, (s.roof_at_vertex mw).2]⟩
  · have adj : Adjacent (upperVertices T) p' q' := SourceFace.adjacent he hlt
    obtain ⟨p, q, pair, hp, hq⟩ := DisjointCoreCreate.Bridge.from_adjacent s.lane.chain.order adj
    subst hp hq
    refine .inr ⟨p, q, pair, ?_, ?_, hmem, by rw [← lineYAt_eq_edgeHeight] at hy; exact hy⟩
    · by_contra h; push Not at h
      exact (lt_of_le_of_lt hmem.2 (lt_of_le_of_lt (adj.2.2.2 _ (mem_upperChain.mp ha) h) hz.1)).false
    · by_contra h; push Not at h
      exact (lt_of_lt_of_le hz.2 (le_trans (le_of_not_gt fun g => h.not_ge (adj.2.2.2 _ (mem_upperChain.mp hb) g)) hmem.1)).false

theorem ClippedSurface.other_cuts_on_span (s : ClippedSurface x sd f τ T H) {k : Cut} (mk : k ∈ x.cuts sd)
    {a b : Loc} (br : Contact.ClearBracket (x.lane sd) k a b)
    (scope : ∀ w ∈ x.lane sd, w.shortcut = some k.addr ↔ (w.eval τ).1 ∈ Ioo (a.eval τ).1 (b.eval τ).1)
    {z : ℝ} (hz : z ∈ Icc (a.eval τ).1 (b.eval τ).1) {sc' : Shortcut} (ms' : sc' ∈ x.family τ sd)
    (ne : sc' ≠ ⟨k.left.eval τ, k.right.eval τ, s.valid k mk⟩) : roof (UpperChain T) z ≤ sc'.height z := by
  by_cases h1 : z = (a.eval τ).1
  · subst h1; rw [(s.roof_at_vertex br.left).2]; exact s.clear_below br.left br.clearLeft ms'
  by_cases h2 : z = (b.eval τ).1
  · subst h2; rw [(s.roof_at_vertex br.right).2]; exact s.clear_below br.right br.clearRight ms'
  have hle (w : Loc) (mw : w ∈ x.lane sd) (hw : (w.eval τ).1 ∈ Icc (a.eval τ).1 (b.eval τ).1) :
      (w.eval τ).2 ≤ sc'.height (w.eval τ).1 := by
    by_cases e1 : (w.eval τ).1 = (a.eval τ).1
    · rw [Contact.lane_inj s.lane mw br.left e1]; exact s.clear_below br.left br.clearLeft ms'
    by_cases e2 : (w.eval τ).1 = (b.eval τ).1
    · rw [Contact.lane_inj s.lane mw br.right e2]; exact s.clear_below br.right br.clearRight ms'
    exact s.other_cut_ge mk mw ((scope w mw).mpr ⟨lt_of_le_of_ne hw.1 (Ne.symm e1), lt_of_le_of_ne hw.2 e2⟩) ms' ne
  rcases s.roof_in_interval br.left br.right ⟨lt_of_le_of_ne hz.1 (Ne.symm h1), lt_of_le_of_ne hz.2 h2⟩ with
    ⟨w, mw, ew, hT⟩ | ⟨p, q, pair, ap, qb, hpq, hT⟩
  · rw [hT, ← ew]; exact hle w mw (ew.symm ▸ hz)
  · have lt := (pair.eval s.lane.chain.order).2.2.1; rw [hT, shortcut_height_eq]
    exact lineYAt_le_linear lt hpq (shortcut_height_eq sc' _ ▸ hle p pair.mem.1 ⟨ap, lt.le.trans qb⟩)
      (shortcut_height_eq sc' _ ▸ hle q pair.mem.2 ⟨ap.trans lt.le, qb⟩)

end DCH.Unified.Merger.TwoPhaseEngine.Wing
