module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay ColumnRay FingerTree24Mut Set
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open TieBookWrapper (Heap)
open scoped Classical

theorem stepClipped_runs {S T : Finset Point} {H : Finset Shortcut} {x : Data} {sd back : Bool}
    {f : Heap} {τ : Params} {c : PointCertificate S T H} {j : ColumnRay.Shot} {s : State}
    {cur : Loc} {pre suf : List Loc} (surf : ClippedSurface x sd f τ T H) (sg : ClippedSigns f x sd τ)
    (p : Setup x sd τ f c j back) (ends : Refine.Ends f j.line)
    (eq : ColumnRay.order back (x.lane sd) = pre ++ cur :: suf) (cl : cur.shortcut = none)
    (side : if back then (cur.eval τ).1 ≤ c.origin.1 else c.origin.1 ≤ (cur.eval τ).1)
    (ab : lineYAt (j.line.a.eval τ) (j.line.b.eval τ) (cur.eval τ).1 < roof (UpperChain (discretize T H)) (cur.eval τ).1)
    (rr : RayRegs s j) (lp : LoopRegs s cur) (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (stepClipped back).Runs s t (stepFee back) s.size ∧ t.heap = s.heap ∧ saved t = saved s ∧
      StepOut x sd back τ c j cur suf t := by
  have hlane : if back then x.lane sd = suf.reverse ++ cur :: pre.reverse else x.lane sd = pre ++ cur :: suf := by
    cases back <;> [exact eq; simpa [ColumnRay.order] using congrArg List.reverse eq]
  have mCur : cur ∈ x.lane sd := by cases back <;> [rw [hlane]; rw [hlane]] <;> simp
  have ⟨rowC, rdC, nxtC, _, prvC, _⟩ : ∃ row, f.lookup cur.addr = some row ∧
      row 1 = Direct.first (if back then pre.reverse else suf) ∧ row 2 = .ptr cur.cache ∧
      row 3 = Direct.last (if back then suf.reverse else pre) ∧ SpineFront.LaneMark (x.lane sd) cur (row 7) := by
    cases back <;> [exact surf.lane.pin.links pre cur suf hlane; exact surf.lane.pin.links suf.reverse cur pre.reverse hlane]
  have r1 : ((Step.read (port 19) (if back then 3 else 1) (port 20)).toRoutine (port 27)).Runs s
      (s.put (port 20) (if back then Direct.last suf.reverse else Direct.first suf)) 1 s.size :=
    (Step.sound _ _ (by cases back <;> simp [Step.exec, lp.2, sub _ _ rdC, nxtC, prvC])).1
  cases hsuf : suf with
  | nil =>
    rw [hsuf, show (if back then Direct.last ([] : List Loc).reverse else Direct.first []) = .nil by cases back <;> rfl] at r1
    let u := s.put (port 20) .nil
    have eqNil : u.reg (port 20) = u.reg (port 31) := by simp (disch := apply Fusion.ports; decide) [u, Store.put, rr.2.2.2]
    have rru : RayRegs u j := ⟨by simp (disch := apply Fusion.ports; decide) [u, Store.put, rr.1], by simp (disch := apply Fusion.ports; decide) [u, Store.put, rr.2.1],
      by simp (disch := apply Fusion.ports; decide) [u, Store.put, rr.2.2.1], by simp (disch := apply Fusion.ports; decide) [u, Store.put, rr.2.2.2]⟩
    obtain ⟨t, rW, ht, st, rrt, hrt⟩ := setWall_runs rru (by simp (disch := apply Fusion.ports; decide) [u, Store.put, lp.2]) (link_of_mem mCur surf.lane.pin) sub
    have ext : ∀ z ∈ UpperChain T, if back then (cur.eval τ).1 ≤ z.1 else z.1 ≤ (cur.eval τ).1 := by
      have ord := upperChain_increasing T; rw [← surf.lane.chain.order] at ord
      intro z mz; rw [← surf.lane.chain.order] at mz
      cases back <;> simp only [↓reduceIte, Bool.false_eq_true, hsuf] at hlane ⊢ <;> rw [hlane, List.map_append, List.map_cons] at ord mz
      · exact (List.mem_append.mp mz).elim (fun m => ((List.pairwise_append.mp ord).2.2 _ m _ List.mem_cons_self).le) (fun m => by rw [List.mem_singleton.mp m])
      · simp at ord mz; exact mz.elim (fun e => e ▸ le_rfl) (fun ⟨a, ma, e⟩ => e ▸ (ord.1 a ma).le)
    exact ⟨t, (Routine.seq_runs (port 27) r1 (ifEq_true eqNil rW)).mono (by unfold stepFee cutFee cutTailFee; omega)
      (by simp [Store.size, u, Store.put]), ht, st.trans (by funext i; simp [u, Store.put, Fusion.reg_saved, apart]), rrt,
      .inl ⟨cur, none, none, hrt, exit_wall p.edge p.origin ext side (surf.roof_at_vertex mCur).1 ab.le, by simp, by
        apply RayHit.wall
        cases back <;> simp [hsuf] at hlane <;> simp [hlane]⟩⟩
  | cons nxt rest =>
    rw [hsuf, show (if back then Direct.last (nxt :: rest).reverse else Direct.first (nxt :: rest)) = .ptr nxt.addr by cases back <;> simp [Direct.first, Direct.last, front, JoinDelete.optPtr]] at r1
    let u := s.put (port 20) (.ptr nxt.addr)
    have neNil : u.reg (port 20) ≠ u.reg (port 31) := by simp (disch := apply Fusion.ports; decide) [u, Store.put, rr.2.2.2]
    have pair : if back then DisjointCoreCreate.Bridge.Consecutive (x.lane sd) nxt cur else DisjointCoreCreate.Bridge.Consecutive (x.lane sd) cur nxt := by
      cases back <;> [exact ⟨pre, rest, by simpa [hsuf] using hlane⟩; exact ⟨rest.reverse, pre.reverse, by simpa [hsuf] using hlane⟩]
    have mNxt : nxt ∈ x.lane sd := by cases back <;> [exact pair.mem.2; exact pair.mem.1]
    obtain ⟨pN, tN, eqN⟩ := List.append_of_mem mNxt; obtain ⟨_, rdN, _, _, _, scN⟩ := surf.lane.pin.links pN nxt tN eqN
    have nd : (x.lane sd).Nodup := by
      have inc := upperChain_increasing T
      rw [←surf.lane.chain.order,List.pairwise_map] at inc
      exact inc.imp (fun lt eq => lt.ne (congrArg (fun v : Loc => (v.eval τ).1) eq))
    have scN := (show _ = JoinDelete.optPtr nxt.shortcut from by
      cases back <;> [exact scN.from_left nd pair cl; exact scN.from_right nd pair cl])
    let v := u.put (port 25) (JoinDelete.optPtr nxt.shortcut)
    have r2 : ((Step.read (port 20) 7 (port 25)).toRoutine (port 27)).Runs u v 1 u.size :=
      (Step.sound _ _ (by simp (disch := apply Fusion.ports; decide) [Step.exec, u, v, Store.put, sub _ _ rdN, scN])).1
    have rrv : RayRegs v j := ⟨by simp (disch := apply Fusion.ports; decide) [v, u, Store.put, rr.1], by simp (disch := apply Fusion.ports; decide) [v, u, Store.put, rr.2.1],
      by simp (disch := apply Fusion.ports; decide) [v, u, Store.put, rr.2.2.1], by simp (disch := apply Fusion.ports; decide) [v, u, Store.put, rr.2.2.2]⟩
    have svV : saved v = saved s := by funext i; simp [v, u, Store.put, Fusion.reg_saved, apart]
    cases hsc : nxt.shortcut with
    | none =>
      have eqSc : v.reg (port 25) = v.reg (port 31) := by simp (disch := apply Fusion.ports; decide) [v, u, Store.put, hsc, JoinDelete.optPtr, rr.2.2.2]
      obtain ⟨t, rC, ht, st, out⟩ := stepClear_runs (rest := rest) surf sg p ends pair cl hsc side ab rrv
        (by simp (disch := apply Fusion.ports; decide) [v, u, Store.put, lp.2]) (by simp (disch := apply Fusion.ports; decide) [v, u, Store.put]) sub
      have b2 := (Routine.seq_runs (port 27) r2 (ifEq_true (Q := .seq (port 27) (loadCutStep.toRoutine (port 27)) (testCut back)) eqSc rC)).mono le_rfl (by simp [Store.size, v, Store.put] : max _ (max _ _) ≤ u.size)
      exact ⟨t, (Routine.seq_runs (port 27) r1 (ifEq_false neNil b2)).mono (by unfold stepFee cutFee cutTailFee; omega) (by simp [Store.size, u, Store.put]), ht, st.trans svV, out⟩
    | some kid =>
      obtain ⟨k, mk, rfl⟩ := surf.lane.pin.owner nxt mNxt kid hsc
      obtain ⟨a, u₁, u₂, b, br, c1, c2, hu₁, hu₂, scope, ha1, h12, h2b, rowK⟩ := surf.cut_span mk
      have hCurEq : cur = if back then b else a := cut_guard_eq surf pair cl hsc br scope
      have neSc : v.reg (port 25) ≠ v.reg (port 31) := by simp (disch := apply Fusion.ports; decide) [v, u, Store.put, hsc, JoinDelete.optPtr, rr.2.2.2]
      obtain ⟨w, rL, hw, sw, p21, p22, p23, p24, keepW⟩ := loadCut_runs (s := v) (by simp [v, Store.put, hsc, JoinDelete.optPtr])
        surf.lane.pin c1 c2 (surf.lane.cache a br.left) (surf.lane.cache b br.right) rowK sub
      have rrw : RayRegs w j := ⟨(keepW 16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rrv.1,
        (keepW 17 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rrv.2.1,
        (keepW 18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rrv.2.2.1,
        (keepW 31 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rrv.2.2.2⟩
      have ldw : CutLoaded w a u₁ u₂ b k := ⟨p21, p22, p23, p24, (keepW 25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (by simp [v, Store.put, hsc, JoinDelete.optPtr])⟩
      obtain ⟨t, rT, ht, st, rrt, res⟩ := testCut_runs surf sg p ends mk br c1 c2 hu₁ hu₂ scope h12 rrw ldw (hw.symm ▸ sub)
        (qTop := (cur.eval τ).1) (by rw [hCurEq]; cases back <;> simp [ha1.le.trans (h12.trans h2b.le)]) side (by rw [hCurEq]; cases back <;> simp) ab
      have b1 := (Routine.seq_runs (port 27) rL rT).mono le_rfl (by simp [Store.size, hw] : max _ _ ≤ v.size)
      have b2 := (Routine.seq_runs (port 27) r2 (ifEq_false (P := .seq (port 27) (checkOrient 20) (ifEq (port 14) (port 31) ((setCurStep 20).toRoutine (port 27)) ((setEdgeStep (if back then 20 else 19) (if back then 19 else 20)).toRoutine (port 27)))) neSc b1)).mono le_rfl (by simp [Store.size, v, Store.put] : max _ (max _ _) ≤ u.size)
      refine ⟨t, (Routine.seq_runs (port 27) r1 (ifEq_false neNil b2)).mono (by unfold stepFee; omega) (by simp [Store.size, u, Store.put]), ht.trans hw, st.trans (sw.trans svV), rrt, ?_⟩
      rcases res with hit | ⟨lpt, hgt⟩
      · exact .inl hit
      · right; let far := if back then a else b
        have mFar : far ∈ x.lane sd := by cases back <;> [exact br.right; exact br.left]
        have hltF : if back then (far.eval τ).1 < (cur.eval τ).1 else (cur.eval τ).1 < (far.eval τ).1 := by
          rw [hCurEq]; cases back <;> simp [far, ha1.trans_le (h12.trans h2b.le)]
        obtain ⟨pF, suf', eqF⟩ := mem_suffix_of_lt surf (hsuf ▸ eq) mFar hltF
        exact ⟨far, pF, suf', eqF, mFar, by cases back <;> [exact br.clearRight; exact br.clearLeft], lpt, hltF, hgt⟩

end DCH.Unified.Merger.TwoPhaseEngine.Wing
