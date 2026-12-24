module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedSpanRoof
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open TieBookWrapper (Heap)
open scoped Classical

variable {x : Data} {sd : Bool} {f : Heap} {τ : Params} {T : Finset Point} {H : Finset Shortcut}

theorem ClippedSurface.roof_on_cut_span (s : ClippedSurface x sd f τ T H) {k : Cut} (mk : k ∈ x.cuts sd)
    {a u₁ u₂ b : Loc} (br : Contact.ClearBracket (x.lane sd) k a b)
    (c1 : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) a u₁)
    (c2 : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) u₂ b)
    (hu₁ : u₁.shortcut = some k.addr) (hu₂ : u₂.shortcut = some k.addr)
    (scope : ∀ w ∈ x.lane sd, w.shortcut = some k.addr ↔ (w.eval τ).1 ∈ Ioo (a.eval τ).1 (b.eval τ).1)
    (h12 : (u₁.eval τ).1 ≤ (u₂.eval τ).1) :
    let sc : Shortcut := ⟨k.left.eval τ, k.right.eval τ, s.valid k mk⟩
    let mL := homMeet (a.eval τ) (u₁.eval τ) sc.left sc.right
    let mR := homMeet (u₂.eval τ) (b.eval τ) sc.left sc.right
    let PL : Point := (mL.1 / mL.2.2, mL.2.1 / mL.2.2)
    let PR : Point := (mR.1 / mR.2.2, mR.2.1 / mR.2.2)
    mL.2.2 ≠ 0 ∧ mR.2.2 ≠ 0 ∧ (a.eval τ).1 ≤ PL.1 ∧ PL.1 < (u₁.eval τ).1 ∧
    (u₂.eval τ).1 < PR.1 ∧ PR.1 ≤ (b.eval τ).1 ∧
    PL.2 = lineYAt (a.eval τ) (u₁.eval τ) PL.1 ∧ PL.2 = lineYAt sc.left sc.right PL.1 ∧
    PR.2 = lineYAt (u₂.eval τ) (b.eval τ) PR.1 ∧ PR.2 = lineYAt sc.left sc.right PR.1 ∧
    (∀ z ∈ Icc (a.eval τ).1 PL.1, roof (UpperChain (discretize T H)) z = lineYAt (a.eval τ) (u₁.eval τ) z) ∧
    (∀ z ∈ Icc PL.1 PR.1, roof (UpperChain (discretize T H)) z = lineYAt sc.left sc.right z) ∧
    (∀ z ∈ Icc PR.1 (b.eval τ).1, roof (UpperChain (discretize T H)) z = lineYAt (u₂.eval τ) (b.eval τ) z) := by
  obtain ⟨ev, ms⟩ := s.cut_eval mk; set sc : Shortcut := ⟨k.left.eval τ, k.right.eval τ, s.valid k mk⟩
  have hlt1 := (c1.eval s.lane.chain.order).2.2.1; have hlt2 := (c2.eval s.lane.chain.order).2.2.1
  have hgt (w : Loc) (mw : w ∈ x.lane sd) (ow : w.shortcut = some k.addr) :
      lineYAt sc.left sc.right (w.eval τ).1 < (w.eval τ).2 := by
    obtain ⟨sc', ev', lt⟩ := (s.owners w mw k mk).mp ow
    obtain rfl := Option.some.inj (ev.symm.trans ev'); rwa [← shortcut_height_eq]
  obtain ⟨nzL, aPL, PLu1, pL1, pL2, leL, geL⟩ :=
    corner_of_cross hlt1 (s.valid k mk) (shortcut_height_eq sc _ ▸ s.clear_below br.left br.clearLeft ms) (hgt u₁ c1.mem.2 hu₁)
  obtain ⟨nzR, u2PR, PRb, pR1, pR2, geR, leR⟩ :=
    corner_of_cross_right hlt2 (s.valid k mk) (hgt u₂ c2.mem.1 hu₂) (shortcut_height_eq sc _ ▸ s.clear_below br.right br.clearRight ms)
  refine ⟨nzL, nzR, aPL, PLu1, u2PR, PRb, pL1, pL2, pR1, pR2, ?_, ?_, ?_⟩
  · intro z hz; obtain ⟨sp, hT⟩ := s.roof_on_edge c1 ⟨hz.1, hz.2.trans PLu1.le⟩
    refine s.roof_clipped_eq sp hT.ge (fun sc' ms' => ?_) (.inl hT.le)
    by_cases eq' : sc' = sc
    · subst eq'; rw [shortcut_height_eq]; exact leL z hz
    · rw [← hT]; exact s.other_cuts_on_span mk br scope ⟨hz.1, hz.2.trans (PLu1.le.trans (h12.trans hlt2.le))⟩ ms' eq'
  · intro z hz
    have hsp : Spans (UpperChain T) z := ⟨⟨_, s.lane.chain.order ▸ List.mem_map_of_mem br.left, aPL.trans hz.1⟩,
      _, s.lane.chain.order ▸ List.mem_map_of_mem br.right, hz.2.trans PRb⟩
    have hleT : lineYAt sc.left sc.right z ≤ roof (UpperChain T) z := by
      by_cases h1 : z ≤ (u₁.eval τ).1
      · rw [(s.roof_on_edge c1 ⟨aPL.trans hz.1, h1⟩).2]; exact geL z ⟨hz.1, h1⟩
      by_cases h2 : (u₂.eval τ).1 ≤ z
      · rw [(s.roof_on_edge c2 ⟨h2, hz.2.trans PRb⟩).2]; exact geR z ⟨h2, hz.2⟩
      rcases s.roof_in_interval c1.mem.2 c2.mem.1 ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩ with
        ⟨w, mw, ew, hT⟩ | ⟨p, q, pair, u1p, qu2, hpq, hT⟩
      · rw [hT, ← ew]
        exact (hgt w mw ((scope w mw).mpr ⟨hlt1.trans (ew.symm ▸ lt_of_not_ge h1),
          (ew.symm ▸ lt_of_not_ge h2).trans hlt2⟩)).le
      · have lt := (pair.eval s.lane.chain.order).2.2.1; have dx : 0 < (q.eval τ).1 - (p.eval τ).1 := sub_pos.mpr lt
        have hp := hgt p pair.mem.1 ((scope p pair.mem.1).mpr ⟨hlt1.trans_le u1p, lt.trans_le (qu2.trans hlt2.le)⟩)
        have hq := hgt q pair.mem.2 ((scope q pair.mem.2).mpr ⟨hlt1.trans (u1p.trans_lt lt), qu2.trans_lt hlt2⟩)
        rw [hT, show lineYAt (p.eval τ) (q.eval τ) z = (((q.eval τ).1 - z) * (p.eval τ).2 + (z - (p.eval τ).1) * (q.eval τ).2) / ((q.eval τ).1 - (p.eval τ).1) by simp only [lineYAt]; field_simp [dx.ne']; ring,
          show lineYAt sc.left sc.right z = (((q.eval τ).1 - z) * lineYAt sc.left sc.right (p.eval τ).1 + (z - (p.eval τ).1) * lineYAt sc.left sc.right (q.eval τ).1) / ((q.eval τ).1 - (p.eval τ).1) by simp only [lineYAt]; field_simp [dx.ne']; ring]
        exact div_le_div_of_nonneg_right (by nlinarith [sub_nonneg.mpr hpq.1, sub_nonneg.mpr hpq.2]) dx.le
    refine s.roof_clipped_eq hsp hleT (fun sc' ms' => ?_) (.inr ⟨sc, ms, (shortcut_height_eq sc z).le⟩)
    by_cases eq' : sc' = sc
    · subst eq'; exact (shortcut_height_eq sc z).ge
    · exact hleT.trans (s.other_cuts_on_span mk br scope ⟨aPL.trans hz.1, hz.2.trans PRb⟩ ms' eq')
  · intro z hz; obtain ⟨sp, hT⟩ := s.roof_on_edge c2 ⟨u2PR.le.trans hz.1, hz.2⟩
    refine s.roof_clipped_eq sp hT.ge (fun sc' ms' => ?_) (.inl hT.le)
    by_cases eq' : sc' = sc
    · subst eq'; rw [shortcut_height_eq]; exact leR z hz
    · rw [← hT]; exact s.other_cuts_on_span mk br scope ⟨(hlt1.le.trans (h12.trans u2PR.le)).trans hz.1, hz.2⟩ ms' eq'

end DCH.Unified.Merger.TwoPhaseEngine.Wing
