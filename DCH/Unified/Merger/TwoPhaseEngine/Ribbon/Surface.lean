module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedCutStep
import Mathlib.Tactic

/-! Physical shortcut runs with raw guards. Two runs may share a boundary edge. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Ribbon
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open TieBookWrapper (Heap)
open ColumnRay Wing
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {x : Data} {sd : Bool} {f : Heap} {τ : Params} {S T : Finset Point} {H : Finset Shortcut}
  {a b c d : Loc} {k j : Cut}

structure Surface (x : Data) (sd : Bool) (f : Heap) (τ : Params)
    (T : Finset Point) (H : Finset Shortcut) : Prop where
  lane : Refine.LaneAccess x sd f τ T
  owners : CutList.CurrentOwners τ x sd
  region : clippedRegion (upperClosure T) (x.family τ sd) = clippedRegion (upperClosure T) H
  valid : ∀ k ∈ x.cuts sd, (k.left.eval τ).1 < (k.right.eval τ).1
  guards : Contact.Guards x sd f τ
  pins : SpineFront.SurvivingCutPins x f

  apart : (x.family τ sd : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))

theorem Surface.clear_iff (s : Surface x sd f τ T H) {w : Loc} (m : w ∈ x.lane sd) :
    w.eval τ ∈ ClippedChain T H ↔ w.shortcut = none := by
  rw [ClippedChain, ← s.region]; exact Contact.physical_chain s.lane s.owners m

theorem Surface.clear_below (s : Surface x sd f τ T H) {w : Loc} (m : w ∈ x.lane sd)
    (cl : w.shortcut = none) {sc : Shortcut} (ms : sc ∈ x.family τ sd) :
    (w.eval τ).2 ≤ sc.height (w.eval τ).1 := by
  have hw := (s.clear_iff m).mpr cl
  rw [ClippedChain, ← s.region] at hw
  exact (mem_clippedRegion.mp hw.1).2 sc ms

theorem Surface.cut_eval (s : Surface x sd f τ T H) {k : Cut} (mk : k ∈ x.cuts sd) :
    let sc : Shortcut := ⟨k.left.eval τ, k.right.eval τ, s.valid k mk⟩
    k.symbolic.evalOption τ = some sc ∧ sc ∈ x.family τ sd := by
  have hv := s.valid k mk; simp only [Loc.eval] at hv
  have ev : k.symbolic.evalOption τ = some ⟨k.left.eval τ, k.right.eval τ, s.valid k mk⟩ := by
    simp [SymbolicCreate.SymShortcut.evalOption, Cut.symbolic, Loc.eval, hv]
  exact ⟨ev, List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨k, mk, ev⟩)⟩


theorem Surface.cut_span (s : Surface x sd f τ T H) {k : Cut} (mk : k ∈ x.cuts sd) :
    ∃ a u₁ u₂ b : Loc, SpineFront.Bracket (x.lane sd) k a b ∧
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


theorem Surface.roof_on_edge (s : Surface x sd f τ T H) {u v : Loc}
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



theorem Surface.above (s : Surface x sd f τ T H) (mk : k ∈ x.cuts sd) (m : a ∈ x.lane sd) :
    a.shortcut = some k.addr ↔
      lineYAt (k.left.eval τ) (k.right.eval τ) (a.eval τ).1 < (a.eval τ).2 := by
  obtain ⟨ev, _⟩ := s.cut_eval mk
  rw [← shortcut_height_eq (⟨_, _, s.valid k mk⟩ : Shortcut)]
  constructor
  · intro own
    obtain ⟨sc,ev',lt⟩ := (s.owners _ m _ mk).mp own
    obtain rfl := Option.some.inj (ev.symm.trans ev')
    exact lt
  exact fun h => (s.owners _ m _ mk).mpr ⟨_,ev,h⟩

theorem Surface.vertex (s : Surface x sd f τ T H) (m : a ∈ x.lane sd) :
    a.eval τ ∈ upperVertices T := by
  rw [← mem_upperChain, ← s.lane.chain.order]
  exact List.mem_map_of_mem m

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
