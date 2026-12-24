module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedStepRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay ColumnRay FingerTree24Mut Set
open TieBookWrapper (Heap)
open scoped Classical

theorem walkClipped_runs {S T : Finset Point} {H : Finset Shortcut} {x : Data} {sd back : Bool}
    {f : Heap} {τ : Params} {c : PointCertificate S T H} {j : ColumnRay.Shot}
    (surf : ClippedSurface x sd f τ T H) (sg : ClippedSigns f x sd τ) (p : Setup x sd τ f c j back)
    (ends : Refine.Ends f j.line) :
    ∀ n {s : State} {cur : Loc} {pre suf : List Loc}, suf.length ≤ n →
      ColumnRay.order back (x.lane sd) = pre ++ cur :: suf → cur.shortcut = none →
      (if back then (cur.eval τ).1 ≤ c.origin.1 else c.origin.1 ≤ (cur.eval τ).1) →
      lineYAt (j.line.a.eval τ) (j.line.b.eval τ) (cur.eval τ).1 < roof (UpperChain (discretize T H)) (cur.eval τ).1 →
      RayRegs s j → LoopRegs s cur → CertRefine.Seed.Contains f s.heap →
      ∃ (t : State) (vis : List Loc), vis.Sublist suf ∧
        (∀ w ∈ vis, w.shortcut = none ∧ (w.eval τ).1 ∈ Ioo c.left.1 c.right.1 ∧ (if back then (w.eval τ).1 < c.origin.1 else c.origin.1 < (w.eval τ).1)) ∧
        (walkClipped back).Runs s t ((stepFee back + 2) * (vis.length + 2) + 1) s.size ∧ t.heap = s.heap ∧ saved t = saved s ∧
        RayRegs t j ∧ ∃ a b rt, HitRegs t a b rt ∧ Scan.Contact τ (if back then c.left else c.right) a b j.line ∧
          (∀ y ∈ b, ColumnRay.Oriented x sd a y) ∧ RayHit x sd a b rt := by
  intro n; induction n with
  | zero =>
    intro s cur pre suf hn eq cl side ab rr lp sub
    have hsuf : suf = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨t, rS, ht, st, rrt, out⟩ := stepClipped_runs surf sg p ends eq cl side ab rr lp sub
    rcases out with ⟨a, b, rt, hrt, ct, ori, wl⟩ | ⟨_, _, _, eqF, _⟩
    · have ne : s.reg (port 26) ≠ s.reg (port 31) := by rw [lp.1, rr.2.2.2]; decide
      have dn : (walkClipped back).Runs t t 1 t.size := whileNeq_done (hrt.1.trans rrt.2.2.2.symm)
      exact ⟨t, [], List.nil_sublist _, by simp, (whileNeq_step ne rS dn).mono (by simp only [List.length_nil]; omega) (by simp [Store.size, ht]), ht, st, rrt, a, b, rt, hrt, ct, ori, wl⟩
    · rw [hsuf] at eqF; simp at eqF
  | succ n ih =>
    intro s cur pre suf hn eq cl side ab rr lp sub
    obtain ⟨u, rS, hu, su, rru, out⟩ := stepClipped_runs surf sg p ends eq cl side ab rr lp sub
    have ne : s.reg (port 26) ≠ s.reg (port 31) := by rw [lp.1, rr.2.2.2]; decide
    rcases out with ⟨a, b, rt, hrt, ct, ori, wl⟩ | ⟨w, pF, suf', eqF, mw, clW, lpW, hltW, abW⟩
    · have dn : (walkClipped back).Runs u u 1 u.size := whileNeq_done (hrt.1.trans rru.2.2.2.symm)
      exact ⟨u, [], List.nil_sublist _, by simp, (whileNeq_step ne rS dn).mono (by simp only [List.length_nil]; omega) (by simp [Store.size, hu]), hu, su, rru, a, b, rt, hrt, ct, ori, wl⟩
    · have hlen : suf'.length ≤ n := by have := congrArg List.length eqF; simp at this; omega
      have hsideW : if back then (w.eval τ).1 < c.origin.1 else c.origin.1 < (w.eval τ).1 := by
        cases back <;> simp only [↓reduceIte, Bool.false_eq_true] at side hltW ⊢ <;> linarith
      have hsideLe : if back then (w.eval τ).1 ≤ c.origin.1 else c.origin.1 ≤ (w.eval τ).1 := by
        cases back <;> simp only [↓reduceIte, Bool.false_eq_true] at hsideW ⊢ <;> linarith
      have eqW : ColumnRay.order back (x.lane sd) = (pre ++ cur :: pF) ++ w :: suf' := by rw [eq, eqF]; simp [List.append_assoc]
      cases hsuf' : suf' with
      | nil =>
        obtain ⟨t', rStep2, ht', st', rrt', out2⟩ := stepClipped_runs surf sg p ends (hsuf' ▸ eqW) clW hsideLe abW rru lpW (hu.symm ▸ sub)
        rcases out2 with ⟨a, b, rt, hrt, ct, ori, wl⟩ | ⟨_, _, _, eq2, _⟩
        · have ne2 : u.reg (port 26) ≠ u.reg (port 31) := by rw [lpW.1, rru.2.2.2]; decide
          have dn : (walkClipped back).Runs t' t' 1 t'.size := whileNeq_done (hrt.1.trans rrt'.2.2.2.symm)
          have rTail := (whileNeq_step ne2 rStep2 dn).mono le_rfl (by simp [Store.size, ht'] : max _ _ ≤ u.size)
          exact ⟨t', [], List.nil_sublist _, by simp, (whileNeq_step ne rS rTail).mono (by simp; omega) (by simp [Store.size, hu]),
            ht'.trans hu, st'.trans su, rrt', a, b, rt, hrt, ct, ori, wl⟩
        · have := congrArg List.length eq2; simp at this
      | cons z zs =>
        obtain ⟨t, vis, hsub, hvis, rW, ht, st, rrt, hit⟩ := ih hlen eqW clW hsideLe abW rru lpW (hu.symm ▸ sub)
        have hIn : InnerSpan (UpperChain T) (w.eval τ).1 := by
          have mCur : cur ∈ x.lane sd := by
            have : cur ∈ ColumnRay.order back (x.lane sd) := by rw [eq]; simp
            cases back <;> simpa [ColumnRay.order] using this
          have mz : z ∈ x.lane sd := by
            have : z ∈ ColumnRay.order back (x.lane sd) := by rw [eq, eqF, hsuf']; simp
            cases back <;> simpa [ColumnRay.order] using this
          have hord := upperChain_increasing T; rw [← surf.lane.chain.order, List.pairwise_map] at hord
          have hzw : if back then (z.eval τ).1 < (w.eval τ).1 else (w.eval τ).1 < (z.eval τ).1 := by
            cases back <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [show x.lane sd = pre ++ cur :: (pF ++ w :: z :: zs) by rw [← hsuf', ← eqF]; exact eq] at hord
              have := (List.pairwise_append.mp hord).2.1; simp only [List.pairwise_cons] at this
              have := (List.pairwise_append.mp this.2).2.1; exact (List.pairwise_cons.mp this).1 z List.mem_cons_self
            · have hrev : x.lane sd = (z :: zs).reverse ++ w :: (pF.reverse ++ cur :: pre.reverse) := by
                have := congrArg List.reverse eq; rw [eqF, hsuf'] at this; simpa [ColumnRay.order, List.append_assoc] using this
              rw [hrev] at hord; exact (List.pairwise_append.mp hord).2.2 z (by simp) w List.mem_cons_self
          cases back <;> simp only [↓reduceIte, Bool.false_eq_true] at hltW hzw
          · exact ⟨⟨_, surf.lane.chain.order ▸ List.mem_map_of_mem mCur, hltW⟩, _, surf.lane.chain.order ▸ List.mem_map_of_mem mz, hzw⟩
          · exact ⟨⟨_, surf.lane.chain.order ▸ List.mem_map_of_mem mz, hzw⟩, _, surf.lane.chain.order ▸ List.mem_map_of_mem mCur, hltW⟩
        have hIoo : (w.eval τ).1 ∈ Ioo c.left.1 c.right.1 := exit_past p.edge p.origin hsideW hIn abW
        refine ⟨t, w :: vis, by rw [eqF]; exact (hsub.cons_cons w).trans (List.sublist_append_right pF _),
          fun v mv => (List.mem_cons.mp mv).elim (fun e => e ▸ ⟨clW,hIoo, hsideW⟩) (hvis v),
          (whileNeq_step ne rS rW).mono (by simp [Nat.mul_add]; omega) (by simp [Store.size, hu]),
          ht.trans hu, st.trans su, rrt, hit⟩

end DCH.Unified.Merger.TwoPhaseEngine.Wing
