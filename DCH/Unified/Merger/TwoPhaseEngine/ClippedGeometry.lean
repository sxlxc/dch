module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactPaths
public import DCH.Unified.Merger.DisjointCoreCreate.ExitMatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open TieBookWrapper (Heap)
open scoped Classical

structure ClippedSurface (x : Data) (sd : Bool) (f : Heap) (τ : Params)
    (T : Finset Point) (H : Finset Shortcut) : Prop where
  lane : Refine.LaneAccess x sd f τ T
  owners : CutList.CurrentOwners τ x sd
  region : clippedRegion (upperClosure T) (x.family τ sd) = clippedRegion (upperClosure T) H
  valid : ∀ k ∈ x.cuts sd, (k.left.eval τ).1 < (k.right.eval τ).1
  guards : Contact.ClearGuards x sd f τ
  pins : SpineFront.SurvivingCutPins x f

variable {x : Data} {sd : Bool} {f : Heap} {τ : Params} {T : Finset Point} {H : Finset Shortcut}

theorem lineYAt_eq_edgeHeight {a b : Point} {z : ℝ} : lineYAt a b z = edgeHeight a b z := by
  simp only [lineYAt, edgeHeight, edgeSlope]; ring

theorem lineYAt_le_linear {a b l r : Point} (hab : a.1 < b.1) {z : ℝ} (hz : z ∈ Icc a.1 b.1)
    (ha : a.2 ≤ lineYAt l r a.1) (hb : b.2 ≤ lineYAt l r b.1) :
    lineYAt a b z ≤ lineYAt l r z := by
  have dx : 0 < b.1 - a.1 := sub_pos.mpr hab
  have eq1 : lineYAt a b z = ((b.1 - z) * a.2 + (z - a.1) * b.2) / (b.1 - a.1) := by
    simp only [lineYAt]; field_simp [dx.ne']; ring
  have eq2 : lineYAt l r z = ((b.1 - z) * lineYAt l r a.1 + (z - a.1) * lineYAt l r b.1) / (b.1 - a.1) := by
    simp only [lineYAt]; field_simp [dx.ne']; ring
  rw [eq1, eq2]; exact div_le_div_of_nonneg_right (by nlinarith [sub_nonneg.mpr hz.1, sub_nonneg.mpr hz.2]) dx.le

theorem ClippedSurface.clear_iff (s : ClippedSurface x sd f τ T H) {w : Loc} (m : w ∈ x.lane sd) :
    w.eval τ ∈ ClippedChain T H ↔ w.shortcut = none := by
  rw [ClippedChain, ← s.region]; exact Contact.physical_chain s.lane s.owners m

theorem ClippedSurface.clear_below (s : ClippedSurface x sd f τ T H) {w : Loc} (m : w ∈ x.lane sd)
    (cl : w.shortcut = none) {sc : Shortcut} (ms : sc ∈ x.family τ sd) :
    (w.eval τ).2 ≤ sc.height (w.eval τ).1 := by
  have hw := (s.clear_iff m).mpr cl
  rw [ClippedChain, ← s.region] at hw
  exact (mem_clippedRegion.mp hw.1).2 sc ms

theorem ClippedSurface.cut_eval (s : ClippedSurface x sd f τ T H) {k : Cut} (mk : k ∈ x.cuts sd) :
    let sc : Shortcut := ⟨k.left.eval τ, k.right.eval τ, s.valid k mk⟩
    k.symbolic.evalOption τ = some sc ∧ sc ∈ x.family τ sd := by
  have hv := s.valid k mk; simp only [Loc.eval] at hv
  have ev : k.symbolic.evalOption τ = some ⟨k.left.eval τ, k.right.eval τ, s.valid k mk⟩ := by
    simp [SymbolicCreate.SymShortcut.evalOption, Cut.symbolic, Loc.eval, hv]
  exact ⟨ev, List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨k, mk, ev⟩)⟩

theorem ClippedSurface.cut_eq_of_addr (s : ClippedSurface x sd f τ T H) {k k' : Cut}
    (mk : k ∈ x.cuts sd) (mk' : k' ∈ x.cuts sd) (eq : k'.addr = k.addr) :
    k'.left.point = k.left.point ∧ k'.right.point = k.right.point := by
  obtain ⟨⟨dl, dr⟩, _, _, _, _, _, rd, l, r, _, _⟩ := s.pins sd k mk
  obtain ⟨⟨dl', dr'⟩, _, _, _, _, _, rd', l', r', _, _⟩ := s.pins sd k' mk'
  rw [eq] at rd'; obtain rfl := Option.some.inj (rd.symm.trans rd')
  have cl : k'.left.cache = k.left.cache := Word.ptr.inj (l'.symm.trans l); rw [cl] at dl'
  have cr : k'.right.cache = k.right.cache := Word.ptr.inj (r'.symm.trans r); rw [cr] at dr'
  exact ⟨(Scan.cache_eq (x := k.left) ⟨_, dl, rfl, rfl, rfl⟩ ⟨_, dl', rfl, rfl, rfl⟩).symm,
    (Scan.cache_eq (x := k.right) ⟨_, dr, rfl, rfl, rfl⟩ ⟨_, dr', rfl, rfl, rfl⟩).symm⟩

theorem ClippedSurface.other_cut_ge (s : ClippedSurface x sd f τ T H) {k : Cut} (mk : k ∈ x.cuts sd)
    {w : Loc} (mw : w ∈ x.lane sd) (own : w.shortcut = some k.addr)
    {sc' : Shortcut} (ms' : sc' ∈ x.family τ sd)
    (ne : sc' ≠ ⟨k.left.eval τ, k.right.eval τ, s.valid k mk⟩) :
    (w.eval τ).2 ≤ sc'.height (w.eval τ).1 := by
  by_contra h; push Not at h
  obtain ⟨k', mk', ev'⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp ms')
  have ow' : w.shortcut = some k'.addr := (s.owners w mw k' mk').mpr ⟨sc', ev', h⟩
  have ⟨hl, hr⟩ := s.cut_eq_of_addr mk mk' (Option.some.inj (ow'.symm.trans own))
  have hv := s.valid k mk; simp only [Loc.eval] at hv
  have eqv : k'.symbolic.evalOption τ = some ⟨k.left.eval τ, k.right.eval τ, s.valid k mk⟩ := by
    simp [SymbolicCreate.SymShortcut.evalOption, Cut.symbolic, Loc.eval, hl, hr, hv]
  exact ne (Option.some.inj (ev'.symm.trans eqv))

theorem ClippedSurface.cut_span (s : ClippedSurface x sd f τ T H) {k : Cut} (mk : k ∈ x.cuts sd) :
    ∃ a u₁ u₂ b : Loc, Contact.ClearBracket (x.lane sd) k a b ∧
      DisjointCoreCreate.Bridge.Consecutive (x.lane sd) a u₁ ∧
      DisjointCoreCreate.Bridge.Consecutive (x.lane sd) u₂ b ∧
      u₁.shortcut = some k.addr ∧ u₂.shortcut = some k.addr ∧
      (∀ w ∈ x.lane sd, w.shortcut = some k.addr ↔ (w.eval τ).1 ∈ Ioo (a.eval τ).1 (b.eval τ).1) ∧
      (a.eval τ).1 < (u₁.eval τ).1 ∧ (u₁.eval τ).1 ≤ (u₂.eval τ).1 ∧ (u₂.eval τ).1 < (b.eval τ).1 ∧
      ∃ row, f.lookup k.addr = some row ∧ row 8 = .ptr a.cache ∧ row 9 = .ptr b.cache := by
  obtain ⟨a, b, br, scope, cutRow⟩ := s.guards k mk
  obtain ⟨w, mw, own⟩ := br.nonempty
  obtain ⟨aw, wb⟩ := (scope w mw).mp own
  obtain ⟨mid, pre, tail, eq, _⟩ := s.lane.pin.between s.lane.chain br.left br.right (aw.trans wb)
  have hne : mid ≠ [] := by
    intro hm; subst hm
    have adj := DisjointCoreCreate.Bridge.Consecutive.eval ⟨pre, tail, eq⟩ s.lane.chain.order
    exact wb.not_ge (adj.2.2.2 _ (mem_upperChain.mp (s.lane.chain.order ▸ List.mem_map_of_mem mw)) aw)
  obtain ⟨u₁, rest, h1⟩ := List.exists_cons_of_ne_nil hne
  let init := mid.dropLast; let u₂ := mid.getLast hne; have h2 : mid = init ++ [u₂] := (List.dropLast_append_getLast hne).symm
  have ord := upperChain_increasing T; rw [← s.lane.chain.order, List.pairwise_map, eq] at ord
  obtain ⟨low, restOrd⟩ := List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1
  have inMid (v : Loc) (mv : v ∈ mid) : v ∈ x.lane sd ∧ (v.eval τ).1 ∈ Ioo (a.eval τ).1 (b.eval τ).1 :=
    ⟨by simp [eq, mv], low v (List.mem_append_left _ mv), (List.pairwise_append.mp restOrd).2.2 v mv _ List.mem_cons_self⟩
  have mu₁ := inMid u₁ (h1 ▸ List.mem_cons_self); have mu₂ := inMid u₂ (h2 ▸ List.mem_append_right _ List.mem_cons_self)
  have h12 : (u₁.eval τ).1 ≤ (u₂.eval τ).1 := by
    by_cases he : u₁ = u₂
    · rw [he]
    · have mOrd := (List.pairwise_append.mp restOrd).1; rw [h1] at mOrd
      have hm2 : u₂ ∈ rest := (List.mem_cons.mp (h1 ▸ (h2 ▸ List.mem_append_right _ List.mem_cons_self))).resolve_left (Ne.symm he)
      exact ((List.pairwise_cons.mp mOrd).1 u₂ hm2).le
  refine ⟨a, u₁, u₂, b, br, ⟨pre, rest ++ b :: tail, by rw [eq, h1]; simp⟩,
    ⟨pre ++ a :: init, tail, by rw [eq, h2]; simp⟩,
    (scope u₁ mu₁.1).mpr mu₁.2, (scope u₂ mu₂.1).mpr mu₂.2, scope, mu₁.2.1, h12, mu₂.2.2, cutRow⟩

end DCH.Unified.Merger.TwoPhaseEngine.Wing
