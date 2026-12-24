module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedCutWest
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay ColumnRay FingerTree24Mut Set
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open TieBookWrapper (Heap)
open scoped Classical

def stepClipped (back : Bool) : Machine :=
  .seq (port 27) ((Step.read (port 19) (if back then 3 else 1) (port 20)).toRoutine (port 27))
    (ifEq (port 20) (port 31) (setWallStep.toRoutine (port 27))
      (.seq (port 27) ((Step.read (port 20) 7 (port 25)).toRoutine (port 27))
        (ifEq (port 25) (port 31)
          (.seq (port 27) (checkOrient 20)
            (ifEq (port 14) (port 31) ((setCurStep 20).toRoutine (port 27))
              ((setEdgeStep (if back then 20 else 19) (if back then 19 else 20)).toRoutine (port 27))))
          (.seq (port 27) (loadCutStep.toRoutine (port 27)) (testCut back)))))

def walkClipped (back : Bool) : Machine := repeatWhileNeq (port 26) (port 31) (port 27) (stepClipped back)
def stepFee (back : Bool) := cutFee back + 24

def StepOut {S T : Finset Point} {H : Finset Shortcut} (x : Data) (sd back : Bool) (τ : Params)
    (c : PointCertificate S T H) (j : ColumnRay.Shot) (cur : Loc) (suf : List Loc) (t : State) : Prop :=
  RayRegs t j ∧
  ((∃ a b rt, HitRegs t a b rt ∧ Scan.Contact τ (if back then c.left else c.right) a b j.line ∧
      (∀ y ∈ b, ColumnRay.Oriented x sd a y) ∧ RayHit x sd a b rt) ∨
   ∃ w pF suf', suf = pF ++ w :: suf' ∧ w ∈ x.lane sd ∧ w.shortcut = none ∧ LoopRegs t w ∧
     (if back then (w.eval τ).1 < (cur.eval τ).1 else (cur.eval τ).1 < (w.eval τ).1) ∧
     lineYAt (j.line.a.eval τ) (j.line.b.eval τ) (w.eval τ).1 < roof (UpperChain (discretize T H)) (w.eval τ).1)

theorem cut_guard_eq {x : Data} {sd back : Bool} {f : Heap} {τ : Params} {T : Finset Point} {H : Finset Shortcut}
    (surf : ClippedSurface x sd f τ T H) {k : Cut} {cur nxt a b : Loc}
    (pair : if back then DisjointCoreCreate.Bridge.Consecutive (x.lane sd) nxt cur
            else DisjointCoreCreate.Bridge.Consecutive (x.lane sd) cur nxt)
    (cl : cur.shortcut = none) (ow : nxt.shortcut = some k.addr)
    (br : Contact.ClearBracket (x.lane sd) k a b)
    (scope : ∀ w ∈ x.lane sd, w.shortcut = some k.addr ↔ (w.eval τ).1 ∈ Ioo (a.eval τ).1 (b.eval τ).1) :
    cur = if back then b else a := by
  have adj : if back then Adjacent (upperVertices T) (nxt.eval τ) (cur.eval τ)
             else Adjacent (upperVertices T) (cur.eval τ) (nxt.eval τ) := by
    cases back <;> exact DisjointCoreCreate.Bridge.Consecutive.eval pair surf.lane.chain.order
  have mCur : cur ∈ x.lane sd := by cases back <;> [exact pair.mem.1; exact pair.mem.2]
  have mNxt : nxt ∈ x.lane sd := by cases back <;> [exact pair.mem.2; exact pair.mem.1]
  obtain ⟨an, nb⟩ := (scope nxt mNxt).mp ow
  have hcur : ¬ (cur.eval τ).1 ∈ Ioo (a.eval τ).1 (b.eval τ).1 := fun h => by have := (scope cur mCur).mpr h; rw [cl] at this; cases this
  have ma : a.eval τ ∈ upperVertices T := mem_upperChain.mp (surf.lane.chain.order ▸ List.mem_map_of_mem br.left)
  have mb : b.eval τ ∈ upperVertices T := mem_upperChain.mp (surf.lane.chain.order ▸ List.mem_map_of_mem br.right)
  cases back <;> simp only [↓reduceIte, Bool.false_eq_true] at adj hcur ⊢
  · exact Contact.lane_inj surf.lane mCur br.left (le_antisymm
      (le_of_not_gt fun h => hcur ⟨h, adj.2.2.1.trans nb⟩) (le_of_not_gt fun h => an.not_ge (adj.2.2.2 _ ma h)))
  · exact Contact.lane_inj surf.lane mCur br.right (le_antisymm
      (adj.2.2.2 _ mb nb) (le_of_not_gt fun h => hcur ⟨an.trans adj.2.2.1, h⟩))

theorem mem_suffix_of_lt {x : Data} {sd back : Bool} {f : Heap} {τ : Params} {T : Finset Point} {H : Finset Shortcut}
    (surf : ClippedSurface x sd f τ T H) {cur w : Loc} {pre suf : List Loc}
    (eq : ColumnRay.order back (x.lane sd) = pre ++ cur :: suf) (mw : w ∈ x.lane sd)
    (hlt : if back then (w.eval τ).1 < (cur.eval τ).1 else (cur.eval τ).1 < (w.eval τ).1) :
    ∃ pF suf', suf = pF ++ w :: suf' := by
  have ord := upperChain_increasing T; rw [← surf.lane.chain.order, List.pairwise_map] at ord
  have hm : w ∈ pre ++ cur :: suf := by rw [← eq]; cases back <;> simpa [ColumnRay.order] using mw
  rcases List.mem_append.mp hm with mp | mc
  · exfalso; cases back <;> simp only [↓reduceIte, Bool.false_eq_true] at hlt
    · rw [show x.lane sd = pre ++ cur :: suf from eq] at ord
      exact hlt.not_ge ((List.pairwise_append.mp ord).2.2 w mp cur List.mem_cons_self).le
    · have hrev : x.lane sd = suf.reverse ++ cur :: pre.reverse := by simpa [ColumnRay.order] using congrArg List.reverse eq
      rw [hrev] at ord; have := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 w (List.mem_reverse.mpr mp); linarith
  · exact (List.mem_cons.mp mc).elim (fun h => by subst h; cases back <;> exact (lt_irrefl _ hlt).elim) List.append_of_mem

theorem stepClear_runs {S T : Finset Point} {H : Finset Shortcut} {x : Data} {sd back : Bool}
    {f : Heap} {τ : Params} {c : PointCertificate S T H} {j : ColumnRay.Shot} {v : State}
    {cur nxt : Loc} {rest : List Loc} (surf : ClippedSurface x sd f τ T H) (sg : ClippedSigns f x sd τ)
    (p : Setup x sd τ f c j back) (ends : Refine.Ends f j.line)
    (pair : if back then DisjointCoreCreate.Bridge.Consecutive (x.lane sd) nxt cur else DisjointCoreCreate.Bridge.Consecutive (x.lane sd) cur nxt)
    (cl : cur.shortcut = none) (hsc : nxt.shortcut = none) (side : if back then (cur.eval τ).1 ≤ c.origin.1 else c.origin.1 ≤ (cur.eval τ).1)
    (ab : lineYAt (j.line.a.eval τ) (j.line.b.eval τ) (cur.eval τ).1 < roof (UpperChain (discretize T H)) (cur.eval τ).1)
    (rrv : RayRegs v j) (r19 : v.reg (port 19) = .ptr cur.addr) (r20 : v.reg (port 20) = .ptr nxt.addr) (sub : CertRefine.Seed.Contains f v.heap) :
    ∃ t, (Routine.seq (port 27) (checkOrient 20) (ifEq (port 14) (port 31) ((setCurStep 20).toRoutine (port 27))
        ((setEdgeStep (if back then 20 else 19) (if back then 19 else 20)).toRoutine (port 27)))).Runs v t (orientFee + 14) v.size ∧
      t.heap = v.heap ∧ saved t = saved v ∧ StepOut x sd back τ c j cur (nxt :: rest) t := by
  have mCur : cur ∈ x.lane sd := by cases back <;> [exact pair.mem.1; exact pair.mem.2]
  have mNxt : nxt ∈ x.lane sd := by cases back <;> [exact pair.mem.2; exact pair.mem.1]
  have lCur := link_of_mem mCur surf.lane.pin; have lNxt := link_of_mem mNxt surf.lane.pin
  obtain ⟨w, rO, khO, bO⟩ := checkOrient_runs (by decide) rrv.2.1 rrv.2.2.1 r20 lNxt
    (Refine.cache_tag ends.1) (Refine.cache_tag ends.2) (surf.lane.pin.caches nxt mNxt) sub
  have ho := sg.orient_iff ends p.edge.2.2.1 mNxt
  have hRnxt : roof (UpperChain (discretize T H)) (nxt.eval τ).1 = (nxt.eval τ).2 := surf.roof_at_clear mNxt hsc
  have hlt : if back then (nxt.eval τ).1 < (cur.eval τ).1 else (cur.eval τ).1 < (nxt.eval τ).1 := by
    cases back <;> exact (DisjointCoreCreate.Bridge.Consecutive.eval pair surf.lane.chain.order).2.2.1
  cases eO : Shadow.accepts true (decidePred polyOrient ![j.line.a.point, j.line.b.point, nxt.point])
  · have hgt : lineYAt (j.line.a.eval τ) (j.line.b.eval τ) (nxt.eval τ).1 < roof (UpperChain (discretize T H)) (nxt.eval τ).1 :=
      hRnxt.symm ▸ lt_of_not_ge fun h => by have := ho.mpr h; rw [eO] at this; cases this
    obtain ⟨t, go, ht, st, rrt, lpt⟩ := setCur_runs (rrv.keep khO) ((khO.2.2 20 (by decide)).trans r20)
    have eq14 : w.reg (port 14) = w.reg (port 31) := by rw [bO, eO, khO.2.2 31 (by decide), rrv.2.2.2]; rfl
    exact ⟨t, (Routine.seq_runs (port 27) rO (ifEq_true eq14 go)).mono (by omega) (by simp [Store.size, khO.1]),
      ht.trans khO.1, st.trans khO.2.1, rrt, .inr ⟨nxt, [], rest, rfl, mNxt, hsc, lpt, hlt, hgt⟩⟩
  · have hle := ho.mp eO
    obtain ⟨t, go, ht, st, rrt, hrt⟩ : ∃ t, ((setEdgeStep (if back then 20 else 19) (if back then 19 else 20)).toRoutine (port 27)).Runs w t 9 w.size ∧
        t.heap = w.heap ∧ saved t = saved w ∧ RayRegs t j ∧ HitRegs t (if back then nxt else cur) (some (if back then cur else nxt)) none := by
      cases back <;> [exact setEdge_runs (by decide) (rrv.keep khO) ((khO.2.2 19 (by decide)).trans r19) ((khO.2.2 20 (by decide)).trans r20) lCur lNxt (khO.1.symm ▸ sub);
        exact setEdge_runs (by decide) (rrv.keep khO) ((khO.2.2 20 (by decide)).trans r20) ((khO.2.2 19 (by decide)).trans r19) lNxt lCur (khO.1.symm ▸ sub)]
    have ne14 : w.reg (port 14) ≠ w.reg (port 31) := by rw [bO, eO, khO.2.2 31 (by decide), rrv.2.2.2]; decide
    refine ⟨t, (Routine.seq_runs (port 27) rO (ifEq_false ne14 go)).mono (by omega) (by simp [Store.size, khO.1]),
      ht.trans khO.1, st.trans khO.2.1, rrt, .inl ⟨if back then nxt else cur, some (if back then cur else nxt), none, hrt, ?_, ?_, by cases back <;> exact .edge pair⟩⟩
    · cases back <;> simp only [↓reduceIte, Bool.false_eq_true] at side hlt pair ⊢
      · exact exit_segment (back := false) p.edge p.origin hlt (surf.roof_at_vertex mCur).1 (surf.roof_at_vertex mNxt).1 side hlt (fun z hz => surf.roof_on_clear_edge pair cl hsc hz) ⟨ab, hRnxt.symm ▸ hle⟩
      · exact exit_segment (back := true) p.edge p.origin hlt (surf.roof_at_vertex mNxt).1 (surf.roof_at_vertex mCur).1 side hlt (fun z hz => surf.roof_on_clear_edge pair hsc cl hz) ⟨hRnxt.symm ▸ hle, ab⟩
    · intro y hy; cases Option.some.inj hy; cases back <;> exact oriented_of_cons pair

end DCH.Unified.Merger.TwoPhaseEngine.Wing
