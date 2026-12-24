module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedInit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay ColumnRay FingerTree24Mut Set
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open TieBookWrapper (Heap)
open scoped Classical

def startClipped (back : Bool) : Machine :=
  .seq (port 27) ((Step.read (port 19) 7 (port 25)).toRoutine (port 27))
    (ifEq (port 25) (port 31)
      (.seq (port 27) ((Step.read (port 20) 7 (port 25)).toRoutine (port 27))
        (ifEq (port 25) (port 31)
          (.seq (port 27) (checkOrient (if back then 19 else 20))
            (ifEq (port 14) (port 31) ((setCurStep (if back then 19 else 20)).toRoutine (port 27))
              ((setEdgeStep 19 20).toRoutine (port 27))))
          (.seq (port 27) (loadCutStep.toRoutine (port 27)) (testCut back))))
      (.seq (port 27) (loadCutStep.toRoutine (port 27)) (testCut back)))

def startFee (back : Bool) := cutFee back + 30

private theorem pne {i j : Fin 32} (h : i.val ≠ j.val) : port i ≠ port j := Fusion.ports (Fin.ne_of_val_ne h)

theorem startClipped_runs {S T : Finset Point} {H : Finset Shortcut} {x : Data} {sd back : Bool}
    {f : Heap} {τ : Params} {c : PointCertificate S T H} {j : ColumnRay.Shot} {s : State} {v : ColumnRay.Window}
    (surf : ClippedSurface x sd f τ T H) (sg : ClippedSigns f x sd τ) (p : Setup x sd τ f c j back)
    (ends : Refine.Ends f j.line) (hv : v.all = x.lane sd) (brV : Exact.Bracket τ v c.origin)
    (leftExact : ∀ r, f.lookup v.l.addr = some r → r 7 = JoinDelete.optPtr v.l.shortcut)
    (rr : RayRegs s j) (r19 : s.reg (port 19) = .ptr v.l.addr) (r20 : s.reg (port 20) = .ptr v.r.addr)
    (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (startClipped back).Runs s t (startFee back) s.size ∧ t.heap = s.heap ∧ saved t = saved s ∧
      StartOut x sd back τ c j t := by
  have pair : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) v.l v.r :=
    ⟨v.before, v.after_, by simpa [ColumnRay.Window.all, ColumnRay.Window.left, ColumnRay.Window.right] using hv.symm⟩
  have mL := pair.mem.1; have mR := pair.mem.2
  obtain ⟨pL, tL, eqL⟩ := List.append_of_mem mL; obtain ⟨_, rdL, _, _, _, _⟩ := surf.lane.pin.links pL v.l tL eqL
  obtain ⟨pR, tR, eqR⟩ := List.append_of_mem mR; obtain ⟨_, rdR, _, _, _, scR⟩ := surf.lane.pin.links pR v.r tR eqR
  have nd : (x.lane sd).Nodup := by
    have inc := upperChain_increasing T
    rw [←surf.lane.chain.order,List.pairwise_map] at inc
    exact inc.imp (fun lt eq => lt.ne (congrArg (fun v : Loc => (v.eval τ).1) eq))
  have scL := leftExact _ rdL
  let u := s.put (port 25) (JoinDelete.optPtr v.l.shortcut)
  have r1 : ((Step.read (port 19) 7 (port 25)).toRoutine (port 27)).Runs s u 1 s.size :=
    (Step.sound _ _ (by simp [Step.exec, r19, sub _ _ rdL, scL, u])).1
  have rru : RayRegs u j := ⟨by simp (disch := apply pne; decide) [u, Store.put, rr.1], by simp (disch := apply pne; decide) [u, Store.put, rr.2.1],
    by simp (disch := apply pne; decide) [u, Store.put, rr.2.2.1], by simp (disch := apply pne; decide) [u, Store.put, rr.2.2.2]⟩
  have svU : saved u = saved s := by funext i; simp [u, Store.put, Fusion.reg_saved, apart]
  let cutBr : Machine := .seq (port 27) (loadCutStep.toRoutine (port 27)) (testCut back)
  let clrBr : Machine := .seq (port 27) (checkOrient (if back then 19 else 20))
    (ifEq (port 14) (port 31) ((setCurStep (if back then 19 else 20)).toRoutine (port 27)) ((setEdgeStep 19 20).toRoutine (port 27)))
  cases hscL : v.l.shortcut with
  | some kid =>
    obtain ⟨k, mk, rfl⟩ := surf.lane.pin.owner v.l mL kid hscL
    obtain ⟨a, u₁, u₂, b, br, c1, c2, hu₁, hu₂, scope, _, h12, _, rowK⟩ := surf.cut_span mk
    have ne1 : u.reg (port 25) ≠ u.reg (port 31) := by simp (disch := apply pne; decide) [u, Store.put, hscL, JoinDelete.optPtr, rr.2.2.2]
    obtain ⟨avl, vlb⟩ := (scope v.l mL).mp hscL
    have hOrg : c.origin.1 ∈ Icc (a.eval τ).1 (b.eval τ).1 :=
      ⟨avl.le.trans brV.left, brV.right.le.trans ((pair.eval surf.lane.chain.order).2.2.2 _ (mem_upperChain.mp (surf.lane.chain.order ▸ List.mem_map_of_mem br.right)) vlb)⟩
    obtain ⟨t, rC, ht, st, out⟩ := startCut_runs surf sg p ends mk br c1 c2 hu₁ hu₂ scope h12 rowK hOrg rru
      (by simp [u, Store.put, hscL, JoinDelete.optPtr]) sub
    exact ⟨t, (Routine.seq_runs (port 27) r1 (ifEq_false ne1 rC)).mono (by unfold startFee; omega) (by simp [Store.size, u, Store.put]), ht, st.trans svU, out⟩
  | none =>
    have scR := scR.from_left nd pair hscL
    have eq1 : u.reg (port 25) = u.reg (port 31) := by simp (disch := apply pne; decide) [u, Store.put, hscL, JoinDelete.optPtr, rr.2.2.2]
    let u2 := u.put (port 25) (JoinDelete.optPtr v.r.shortcut)
    have r2 : ((Step.read (port 20) 7 (port 25)).toRoutine (port 27)).Runs u u2 1 u.size :=
      (Step.sound _ _ (by simp (disch := apply pne; decide) [Step.exec, u, u2, Store.put, r20, sub _ _ rdR, scR])).1
    have rru2 : RayRegs u2 j := ⟨by simp (disch := apply pne; decide) [u2, u, Store.put, rr.1], by simp (disch := apply pne; decide) [u2, u, Store.put, rr.2.1],
      by simp (disch := apply pne; decide) [u2, u, Store.put, rr.2.2.1], by simp (disch := apply pne; decide) [u2, u, Store.put, rr.2.2.2]⟩
    have svU2 : saved u2 = saved s := by funext i; simp [u2, u, Store.put, Fusion.reg_saved, apart]
    cases hscR : v.r.shortcut with
    | some kid =>
      obtain ⟨k, mk, rfl⟩ := surf.lane.pin.owner v.r mR kid hscR
      obtain ⟨a, u₁, u₂, b, br, c1, c2, hu₁, hu₂, scope, _, h12, _, rowK⟩ := surf.cut_span mk
      have ne2 : u2.reg (port 25) ≠ u2.reg (port 31) := by simp (disch := apply pne; decide) [u2, u, Store.put, hscR, JoinDelete.optPtr, rr.2.2.2]
      have hva : v.l = a := cut_guard_eq (back := false) surf pair hscL hscR br scope
      have hOrg : c.origin.1 ∈ Icc (a.eval τ).1 (b.eval τ).1 := ⟨hva ▸ brV.left, brV.right.le.trans ((scope v.r mR).mp hscR).2.le⟩
      obtain ⟨t, rC, ht, st, out⟩ := startCut_runs surf sg p ends mk br c1 c2 hu₁ hu₂ scope h12 rowK hOrg rru2
        (by simp [u2, Store.put, hscR, JoinDelete.optPtr]) sub
      have b2 := (Routine.seq_runs (port 27) r2 (ifEq_false (P := clrBr) ne2 rC)).mono le_rfl (by simp [Store.size, u2, Store.put] : max _ (max _ _) ≤ u.size)
      exact ⟨t, (Routine.seq_runs (port 27) r1 (ifEq_true eq1 b2)).mono (by unfold startFee; omega) (by simp [Store.size, u, Store.put]), ht, st.trans svU2, out⟩
    | none =>
      have eq2 : u2.reg (port 25) = u2.reg (port 31) := by simp (disch := apply pne; decide) [u2, u, Store.put, hscR, JoinDelete.optPtr, rr.2.2.2]
      have r19' : u2.reg (port 19) = .ptr v.l.addr := by simp (disch := apply pne; decide) [u2, u, Store.put, r19]
      have r20' : u2.reg (port 20) = .ptr v.r.addr := by simp (disch := apply pne; decide) [u2, u, Store.put, r20]
      let ep := if back then v.l else v.r
      have mEp : ep ∈ x.lane sd := by cases back <;> [exact mR; exact mL]
      have pEp : u2.reg (port (if back then 19 else 20)) = .ptr ep.addr := by cases back <;> [exact r20'; exact r19']
      obtain ⟨w, rO, khO, bO⟩ := checkOrient_runs (by cases back <;> decide) rru2.2.1 rru2.2.2.1 pEp
        (link_of_mem mEp surf.lane.pin) (Refine.cache_tag ends.1) (Refine.cache_tag ends.2) (surf.lane.pin.caches ep mEp) sub
      have ho := sg.orient_iff ends p.edge.2.2.1 mEp; have hAb := origin_above p.edge p.origin
      have hRep : roof (UpperChain (discretize T H)) (ep.eval τ).1 = (ep.eval τ).2 := surf.roof_at_clear mEp (by cases back <;> assumption)
      cases eO : Shadow.accepts true (decidePred polyOrient ![j.line.a.point, j.line.b.point, ep.point])
      · have hgt : lineYAt (j.line.a.eval τ) (j.line.b.eval τ) (ep.eval τ).1 < roof (UpperChain (discretize T H)) (ep.eval τ).1 :=
          hRep.symm ▸ lt_of_not_ge fun h => by have := ho.mpr h; rw [eO] at this; cases this
        obtain ⟨t, go, ht, st, rrt, lpt⟩ := setCur_runs (rru2.keep khO) ((khO.2.2 _ (by cases back <;> decide)).trans pEp)
        have eq14 : w.reg (port 14) = w.reg (port 31) := by rw [bO, eO, khO.2.2 31 (by decide), rru2.2.2.2]; rfl
        have b3 := (Routine.seq_runs (port 27) rO (ifEq_true (Q := (setEdgeStep 19 20).toRoutine (port 27)) eq14 go)).mono le_rfl (by simp [Store.size, khO.1] : max _ (max _ _) ≤ u2.size)
        have b2 := (Routine.seq_runs (port 27) r2 (ifEq_true (Q := cutBr) eq2 b3)).mono le_rfl (by simp [Store.size, u2, Store.put] : max _ (max _ _) ≤ u.size)
        exact ⟨t, (Routine.seq_runs (port 27) r1 (ifEq_true eq1 b2)).mono (by unfold startFee cutFee cutTailFee; omega) (by simp [Store.size, u, Store.put]),
          ht.trans khO.1, st.trans (khO.2.1.trans svU2), rrt, .inr ⟨ep, mEp, by cases back <;> assumption, by cases back <;> [exact brV.right.le; exact brV.left], hgt, lpt⟩⟩
      · have hle := ho.mp eO
        obtain ⟨t, go, ht, st, rrt, hrt⟩ := setEdge_runs (by decide) (rru2.keep khO) ((khO.2.2 19 (by decide)).trans r19')
          ((khO.2.2 20 (by decide)).trans r20') (link_of_mem mL surf.lane.pin) (link_of_mem mR surf.lane.pin) (khO.1.symm ▸ sub)
        have ne14 : w.reg (port 14) ≠ w.reg (port 31) := by rw [bO, eO, khO.2.2 31 (by decide), rru2.2.2.2]; decide
        have b3 := (Routine.seq_runs (port 27) rO (ifEq_false (P := (setCurStep (if back then 19 else 20)).toRoutine (port 27)) ne14 go)).mono le_rfl (by simp [Store.size, khO.1] : max _ (max _ _) ≤ u2.size)
        have b2 := (Routine.seq_runs (port 27) r2 (ifEq_true (Q := cutBr) eq2 b3)).mono le_rfl (by simp [Store.size, u2, Store.put] : max _ (max _ _) ≤ u.size)
        have hSpO : Spans (UpperChain T) c.origin.1 := ⟨⟨_, surf.lane.chain.order ▸ List.mem_map_of_mem mL, brV.left⟩, _, surf.lane.chain.order ▸ List.mem_map_of_mem mR, brV.right.le⟩
        have hCt : Scan.Contact τ (if back then c.left else c.right) v.l (some v.r) j.line := by
          cases back <;> simp only [ep, ↓reduceIte, Bool.false_eq_true] at hRep hle ⊢
          · exact exit_segment (back := false) p.edge p.origin brV.right hSpO (surf.roof_at_vertex mR).1 le_rfl (pair.eval surf.lane.chain.order).2.2.1 (fun z hz => surf.roof_on_clear_edge pair hscL hscR ⟨brV.left.trans hz.1, hz.2⟩) ⟨hAb, hRep.symm ▸ hle⟩
          · exact exit_segment (back := true) p.edge p.origin (lt_of_le_of_ne brV.left fun e => by rw [← e, hRep] at hAb; linarith) (surf.roof_at_vertex mL).1 hSpO le_rfl (pair.eval surf.lane.chain.order).2.2.1 (fun z hz => surf.roof_on_clear_edge pair hscL hscR ⟨hz.1, hz.2.trans brV.right.le⟩) ⟨hRep.symm ▸ hle, hAb⟩
        exact ⟨t, (Routine.seq_runs (port 27) r1 (ifEq_true eq1 b2)).mono (by unfold startFee cutFee cutTailFee; omega) (by simp [Store.size, u, Store.put]),
          ht.trans khO.1, st.trans (khO.2.1.trans svU2), rrt, .inl ⟨v.l, some v.r, none, hrt, hCt, by simpa using oriented_of_cons pair, .edge pair⟩⟩

end DCH.Unified.Merger.TwoPhaseEngine.Wing
