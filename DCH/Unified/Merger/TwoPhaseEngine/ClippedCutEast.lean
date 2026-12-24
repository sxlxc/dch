module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedCutStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay ColumnRay FingerTree24Mut Set
open DCH.Unified.JoinDelete (ifEq_true ifEq_false)
open TieBookWrapper (Heap)
open scoped Classical

theorem oriented_of_cons {x : Data} {sd : Bool} {a b : Loc}
    (c : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) a b) : ColumnRay.Oriented x sd a b := by
  obtain ⟨pre, tail, eq⟩ := c; exact .inl ⟨rfl, pre, tail, eq⟩

theorem cache_of_cut {x : Data} {sd : Bool} {f : Heap} {k : Cut} (mk : k ∈ x.cuts sd)
    (pins : SpineFront.SurvivingCutPins x f) :
    (∃ r, f.lookup k.addr = some r ∧ r 0 = .ptr k.left.cache ∧ r 1 = .ptr k.right.cache) ∧
    SymbolicApply.TaggedPointRow f k.left.cache k.left.point ∧ SymbolicApply.TaggedPointRow f k.right.cache k.right.point := by
  obtain ⟨⟨dl, dr⟩, _, _, _, _, _, rdk, l, r, _, _⟩ := pins sd k mk
  exact ⟨⟨_, rdk, l, r⟩, ⟨_, dl, rfl, rfl, rfl⟩, ⟨_, dr, rfl, rfl, rfl⟩⟩

theorem link_of_mem {x : Data} {sd : Bool} {f : Heap} {w : Loc} (mw : w ∈ x.lane sd)
    (pin : PinnedLane x f sd) : ∃ r, f.lookup w.addr = some r ∧ r 2 = .ptr w.cache := by
  obtain ⟨pre, tail, eq⟩ := List.append_of_mem mw
  obtain ⟨_, rd, _, c, _, _⟩ := pin.links pre w tail eq; exact ⟨_, rd, c⟩

theorem testCut_false_runs {S T : Finset Point} {H : Finset Shortcut} {x : Data} {sd : Bool}
    {f : Heap} {τ : Params} {c : PointCertificate S T H} {j : ColumnRay.Shot} {s : State}
    {k : Cut} {a u₁ u₂ b : Loc} (surf : ClippedSurface x sd f τ T H) (sg : ClippedSigns f x sd τ)
    (p : Setup x sd τ f c j false) (ends : Refine.Ends f j.line) (mk : k ∈ x.cuts sd)
    (br : Contact.ClearBracket (x.lane sd) k a b) (c1 : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) a u₁)
    (c2 : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) u₂ b) (hu₁ : u₁.shortcut = some k.addr) (hu₂ : u₂.shortcut = some k.addr)
    (scope : ∀ w ∈ x.lane sd, w.shortcut = some k.addr ↔ (w.eval τ).1 ∈ Ioo (a.eval τ).1 (b.eval τ).1)
    (h12 : (u₁.eval τ).1 ≤ (u₂.eval τ).1) (rr : RayRegs s j) (ld : CutLoaded s a u₁ u₂ b k) (sub : CertRefine.Seed.Contains f s.heap)
    {qTop : ℝ} (hqIn : qTop ∈ Icc (a.eval τ).1 (b.eval τ).1) (hqSide : c.origin.1 ≤ qTop) (hqEnd : c.origin.1 < qTop → qTop = (a.eval τ).1)
    (hqAb : lineYAt (j.line.a.eval τ) (j.line.b.eval τ) qTop < roof (UpperChain (discretize T H)) qTop) :
    ∃ t, (testCut false).Runs s t (cutFee false) s.size ∧ t.heap = s.heap ∧ saved t = saved s ∧ CutResult x sd false τ c j b t := by
  obtain ⟨nzL, nzR, aPL, PLu1, u2PR, PRb, pL1, _, pR1, _, rL, rM, rR⟩ :=
    surf.roof_on_cut_span mk br c1 c2 hu₁ hu₂ scope h12
  obtain ⟨lk, cl, cr⟩ := cache_of_cut mk surf.pins
  have la := link_of_mem br.left surf.lane.pin; have lu1 := link_of_mem c1.mem.2 surf.lane.pin
  have lu2 := link_of_mem c2.mem.1 surf.lane.pin; have lb := link_of_mem br.right surf.lane.pin
  have ca := surf.lane.pin.caches a br.left; have cu1 := surf.lane.pin.caches u₁ c1.mem.2
  have cu2 := surf.lane.pin.caches u₂ c2.mem.1; have cb := surf.lane.pin.caches b br.right
  have hab := p.edge.2.2.1; have hlt1 := (c1.eval surf.lane.chain.order).2.2.1; have hlt2 := (c2.eval surf.lane.chain.order).2.2.1
  have hsp (z : ℝ) (hz : z ∈ Icc (a.eval τ).1 (b.eval τ).1) : Spans (UpperChain T) z :=
    ⟨⟨_, surf.lane.chain.order ▸ List.mem_map_of_mem br.left, hz.1⟩, _, surf.lane.chain.order ▸ List.mem_map_of_mem br.right, hz.2⟩
  set PL := meetPt (a.eval τ) (u₁.eval τ) (k.left.eval τ) (k.right.eval τ)
  set PR := meetPt (u₂.eval τ) (b.eval τ) (k.left.eval τ) (k.right.eval τ)
  change (a.eval τ).1 ≤ PL.1 at aPL; change PL.1 < (u₁.eval τ).1 at PLu1; change (u₂.eval τ).1 < PR.1 at u2PR; change PR.1 ≤ (b.eval τ).1 at PRb
  have hPLR : PL.1 < PR.1 := PLu1.trans_le (h12.trans u2PR.le)
  have hRPL : roof (UpperChain (discretize T H)) PL.1 = PL.2 := (rL PL.1 ⟨aPL, le_rfl⟩).trans pL1.symm
  have hRPR : roof (UpperChain (discretize T H)) PR.1 = PR.2 := (rR PR.1 ⟨le_rfl, PRb⟩).trans pR1.symm
  have hRb : roof (UpperChain (discretize T H)) (b.eval τ).1 = (b.eval τ).2 := surf.roof_at_clear br.right br.clearRight
  refine testCutNear_runs (kH := 9) (kN := cornerXFee false + cornerSideFee + cutTailFee + 8)
    (by decide) (by decide) rr ld.1 ld.2.1 ld.2.2.2.2 la lu1 lk ends ca cu1 cl cr br.left c1.mem.2 mk hab sg nzL sub ?_ ?_
  · intro u kh hleX hleS; simp only [Bool.false_eq_true, ↓reduceIte, p.origin] at hleX
    have hqPL : qTop < PL.1 := lt_of_le_of_ne (if h : c.origin.1 < qTop then by rw [hqEnd h]; exact aPL else by linarith) (fun e => by rw [e, hRPL] at hqAb; linarith)
    obtain ⟨t, go, ht, st, rt, hr⟩ := setEdge_runs (by decide) (rr.keep kh) (ld.keep kh).1 (ld.keep kh).2.1 la lu1 (kh.1.symm ▸ sub)
    refine ⟨t, go, ht, st, rt, .inl ⟨a, some u₁, none, hr, ?_, by simpa using oriented_of_cons c1, .edge c1⟩⟩
    exact exit_segment (back := false) p.edge p.origin hqPL (hsp _ hqIn) (hsp _ ⟨aPL, hPLR.le.trans PRb⟩) hqSide hlt1 (fun z hz => rL z ⟨hqIn.1.trans hz.1, hz.2⟩) ⟨hqAb, hRPL.symm ▸ hleS⟩
  · intro u kh hN1
    have ⟨q2, hq2In, hq2Side, hq2End, hq2Ab⟩ : ∃ q2 ∈ Icc PL.1 (b.eval τ).1, c.origin.1 ≤ q2 ∧ (c.origin.1 < q2 → q2 = PL.1) ∧
        lineYAt (j.line.a.eval τ) (j.line.b.eval τ) q2 < roof (UpperChain (discretize T H)) q2 := by
      rcases hN1 with hlt | hgt
      · simp only [Bool.false_eq_true, ↓reduceIte, p.origin] at hlt
        have hqO : qTop = c.origin.1 := by by_contra h; have := hqEnd (lt_of_le_of_ne hqSide (Ne.symm h)); linarith
        exact ⟨c.origin.1, ⟨hlt.le, hqO ▸ hqIn.2⟩, le_rfl, fun h => (lt_irrefl _ h).elim, hqO ▸ hqAb⟩
      · by_cases ho : c.origin.1 ≤ PL.1
        · exact ⟨PL.1, ⟨le_rfl, hPLR.le.trans PRb⟩, ho, fun _ => rfl, hRPL.symm ▸ hgt⟩
        · have hqO : qTop = c.origin.1 := by by_contra h; have := hqEnd (lt_of_le_of_ne hqSide (Ne.symm h)); linarith
          exact ⟨c.origin.1, ⟨(lt_of_not_ge ho).le, hqO ▸ hqIn.2⟩, le_rfl, fun h => (lt_irrefl _ h).elim, hqO ▸ hqAb⟩
    refine testCutNear_runs (kH := 9) (kN := cutTailFee) (by decide) (by decide) (rr.keep kh) (ld.keep kh).2.2.1 (ld.keep kh).2.2.2.1
      (ld.keep kh).2.2.2.2 lu2 lb lk ends cu2 cb cl cr c2.mem.1 br.right mk hab sg nzR (kh.1.symm ▸ sub) ?_ ?_
    · intro v kh2 hleX hleS; simp only [Bool.false_eq_true, ↓reduceIte, p.origin] at hleX
      have hqPR : q2 < PR.1 := lt_of_le_of_ne (if h : c.origin.1 < q2 then by rw [hq2End h]; exact hPLR.le else by linarith) (fun e => by rw [e, hRPR] at hq2Ab; linarith)
      obtain ⟨t, go, ht, st, rt, hr⟩ := setCut_runs ((rr.keep kh).keep kh2) ((ld.keep kh).keep kh2).2.2.2.2 lk ((kh.trans kh2).1.symm ▸ sub)
      refine ⟨t, go, ht, st, rt, .inl ⟨k.left, some k.right, some k.addr, hr, ?_, fun _ h => by cases Option.some.inj h; exact .inr ⟨k, mk, rfl, rfl⟩, .cut mk⟩⟩
      exact exit_segment (back := false) p.edge p.origin hqPR (hsp _ ⟨aPL.trans hq2In.1, hq2In.2⟩) (hsp _ ⟨aPL.trans hPLR.le, PRb⟩)
        hq2Side (surf.valid k mk) (fun z hz => rM z ⟨hq2In.1.trans hz.1, hz.2⟩) ⟨hq2Ab, hRPR.symm ▸ hleS⟩
    · intro v kh2 hN2
      have khV := kh.trans kh2
      have ⟨q3, hq3In, hq3Side, hq3Ab⟩ : ∃ q3 ∈ Icc PR.1 (b.eval τ).1, c.origin.1 ≤ q3 ∧
          lineYAt (j.line.a.eval τ) (j.line.b.eval τ) q3 < roof (UpperChain (discretize T H)) q3 := by
        rcases hN2 with hlt | hgt
        · simp only [Bool.false_eq_true, ↓reduceIte, p.origin] at hlt
          have hqO : q2 = c.origin.1 := by by_contra h; have := hq2End (lt_of_le_of_ne hq2Side (Ne.symm h)); linarith
          exact ⟨c.origin.1, ⟨hlt.le, hqO ▸ hq2In.2⟩, le_rfl, hqO ▸ hq2Ab⟩
        · by_cases ho : c.origin.1 ≤ PR.1
          · exact ⟨PR.1, ⟨le_rfl, PRb⟩, ho, hRPR.symm ▸ hgt⟩
          · have hqO : q2 = c.origin.1 := by by_contra h; have := hq2End (lt_of_le_of_ne hq2Side (Ne.symm h)); linarith
            exact ⟨c.origin.1, ⟨(lt_of_not_ge ho).le, hqO ▸ hq2In.2⟩, le_rfl, hqO ▸ hq2Ab⟩
      obtain ⟨w, rO, khO, bO⟩ := checkOrient_runs (by decide) ((rr.keep khV).2.1) ((rr.keep khV).2.2.1) (ld.keep khV).2.2.2.1 lb (Refine.cache_tag ends.1) (Refine.cache_tag ends.2) cb (khV.1.symm ▸ sub)
      have khW := khV.trans khO; have ho := sg.orient_iff ends hab br.right
      cases eO : Shadow.accepts true (decidePred polyOrient ![j.line.a.point, j.line.b.point, b.point])
      · have hgt : lineYAt _ _ _ < _ := lt_of_not_ge fun h => by have := ho.mpr h; rw [eO] at this; cases this
        obtain ⟨t, go, ht, st, rt, lp⟩ := setCur_runs (rr.keep khW) (ld.keep khW).2.2.2.1
        have eqN : w.reg (port 14) = w.reg (port 31) := by rw [bO, eO, (khW.2.2 31 (by decide)), rr.2.2.2]; rfl
        refine ⟨t, (Routine.seq_runs (port 27) rO (ifEq_true eqN go)).mono (by unfold cutTailFee; omega)
          (max_le le_rfl (by simp [Store.size, khO.1])), ht.trans khO.1, st.trans khO.2.1, rt, .inr ⟨lp, hRb.symm ▸ hgt⟩⟩
      · have hle := ho.mp eO; have hqb : q3 < (b.eval τ).1 := lt_of_le_of_ne hq3In.2 fun e => by rw [e, hRb] at hq3Ab; linarith
        obtain ⟨t, go, ht, st, rt, hr⟩ := setEdge_runs (by decide) (rr.keep khW) (ld.keep khW).2.2.1 (ld.keep khW).2.2.2.1 lu2 lb (khW.1.symm ▸ sub)
        have neN : w.reg (port 14) ≠ w.reg (port 31) := by rw [bO, eO, (khW.2.2 31 (by decide)), rr.2.2.2]; decide
        refine ⟨t, (Routine.seq_runs (port 27) rO (ifEq_false neN go)).mono (by unfold cutTailFee; omega)
          (max_le le_rfl (by simp [Store.size, khO.1])), ht.trans khO.1, st.trans khO.2.1, rt,
          .inl ⟨u₂, some b, none, hr, exit_segment (back := false) p.edge p.origin hqb (hsp _ ⟨aPL.trans (hPLR.le.trans hq3In.1), hq3In.2⟩)
            (surf.roof_at_vertex br.right).1 hq3Side hlt2 (fun z hz => rR z ⟨hq3In.1.trans hz.1, hz.2⟩) ⟨hq3Ab, hRb.symm ▸ hle⟩,
            by simpa using oriented_of_cons c2, .edge c2⟩⟩

end DCH.Unified.Merger.TwoPhaseEngine.Wing
