module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.GapWalk
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay ColumnRay FingerTree24Mut Set
open TieBookWrapper (Heap)
open scoped Classical

def guardedRay (back : Bool) : Machine :=
  .seq (port 27) (Exact.launchAt back)
    (.seq (port 27) ((initRegsStep back).toRoutine (port 27))
      (.seq (port 27) (startGuarded back)
        (.seq (port 27) (walkClipped back) ((commitStep back).toRoutine (port 27)))))

def guardedBase (back : Bool) := startFee back + 61 + 2 * (stepFee back + 2)

theorem guardedRay_wide {S T : Finset Point} {H : Finset Shortcut} {x : Data} {sd back : Bool}
    {f : Heap} {τ : Params} {c : PointCertificate S T H} {j : ColumnRay.Shot} {guard : Word}
    {s : State} {v : ColumnRay.Window}
    (surf : ClippedSurface x sd f τ T H) (sg : ClippedSigns f x sd τ)
    (p : Setup x sd τ f c j back) (ends : Refine.Ends f j.line)
    (pr : Present s.heap j back) (inc : CertRefine.Seed.Contains f s.heap)
    (aim : Exact.Target s j back guard) (hl : bankRegs s 16 = .ptr v.l.addr)
    (hr : bankRegs s 17 = .ptr v.r.addr)
    (wings : Refine.Wings (x.lane sd) v) (edge : ClearGap (x.lane sd) τ v.l v.r) (brV : Exact.Bracket τ v c.origin) :
    ∃ (t : State) (vis : List Loc) (a : Loc) (b : Option Loc) (rt : Option ℕ),
      vis.Sublist (ColumnRay.order back (x.lane sd)) ∧
      (∀ w ∈ vis, w.shortcut = none ∧ (w.eval τ).1 ∈ Ioo c.left.1 c.right.1 ∧
        (if back then (w.eval τ).1 < c.origin.1 else c.origin.1 < (w.eval τ).1)) ∧
      (guardedRay back).Runs s t (guardedBase back + (stepFee back + 2) * vis.length) s.size ∧
      saved t = saved s ∧ Changes (j.cells back) s.heap t.heap ∧ ColumnRay.Done x sd τ c j back t.heap ∧
      t.heap.lookup j.line.addr = some (lineRow (Scan.record j.line a b rt)) ∧
      field t.heap j.site.addr 7 = j.startL back guard ∧ field t.heap j.site.addr 8 = j.startR back guard ∧
      Scan.Contact τ (if back then c.left else c.right) a b j.line ∧
      (∀ y ∈ b, ColumnRay.Oriented x sd a y) ∧ RayHit x sd a b rt := by
  obtain ⟨u, r0, su, _, hu, _⟩ := launchPinned_runs p pr inc aim
  have chg1 : Changes (j.cells back) s.heap u.heap := by
    rw [hu, Shot.armed, Shot.filled]
    obtain ⟨_, rdl, _⟩ := pr.line
    exact (Changes.write .refl (by simp [Shot.cells]) (Finmap.mem_of_lookup_eq_some rdl) _).write
      (by simp [Shot.cells]) (Finmap.mem_of_lookup_eq_some pr.site) _
  have szU : u.size = s.size := by
    change u.heap.keys.card = s.heap.keys.card
    exact congrArg Finset.card (Finset.ext fun i => by simp [Finmap.mem_keys, chg1.mem i])
  have incU : CertRefine.Seed.Contains f u.heap := chg1.contains inc p.off
  have hdU : u.heap.lookup j.site.addr = some (j.header (j.startL back guard) (j.startR back guard)) := by
    rw [hu]; exact Finmap.lookup_insert _
  have bdU : u.heap.lookup (j.bound back).addr = some (boundRow (j.bound back) j.stop) := by
    rw [hu]; exact (Finmap.lookup_insert_of_ne _ p.apart.symm).trans ((Finmap.lookup_insert_of_ne _ p.other).trans pr.bound)
  have lnU : u.heap.lookup j.line.addr = some (lineRow j.line) := by
    rw [hu]; exact (Finmap.lookup_insert_of_ne _ p.head.symm).trans (Finmap.lookup_insert _)
  obtain ⟨u1, r1, hu1, su1, rr1, p19, p20⟩ := initRegs_runs p hdU bdU lnU
    ((congrFun (bank_keep su) _).trans aim.1) ((congrFun (bank_keep su) _).trans hl) ((congrFun (bank_keep su) _).trans hr)
  obtain ⟨u2, r2, hu2, su2, rr2, out2⟩ := startGuarded_wide surf sg p ends wings edge brV rr1 p19 p20 (hu1.symm ▸ incU)
  have ⟨u3, vis, hsub, hvis, r3, hu3, su3, rr3, a, b, rt, hrt, ct, ori, wl⟩ :
      ∃ (u3 : State) (vis : List Loc), vis.Sublist (ColumnRay.order back (x.lane sd)) ∧
        (∀ w ∈ vis, w.shortcut = none ∧ (w.eval τ).1 ∈ Ioo c.left.1 c.right.1 ∧ (if back then (w.eval τ).1 < c.origin.1 else c.origin.1 < (w.eval τ).1)) ∧
        (walkClipped back).Runs u2 u3 ((stepFee back + 2) * (vis.length + 2) + 1) u2.size ∧
        u3.heap = u2.heap ∧ saved u3 = saved u2 ∧ RayRegs u3 j ∧
        ∃ a b rt, HitRegs u3 a b rt ∧ Scan.Contact τ (if back then c.left else c.right) a b j.line ∧
          (∀ y ∈ b, ColumnRay.Oriented x sd a y) ∧ RayHit x sd a b rt := by
    rcases out2 with ⟨a, b, rt, hrt, ct, ori, wl⟩ | ⟨cur, mCur, cl, side, ab, lp⟩
    · exact ⟨u2, [], List.nil_sublist _, by simp,
        (whileNeq_done (hrt.1.trans rr2.2.2.2.symm)).mono (by omega) le_rfl, rfl, rfl, rr2, a, b, rt, hrt, ct, ori, wl⟩
    · have mOrd : cur ∈ ColumnRay.order back (x.lane sd) := by cases back <;> simpa [ColumnRay.order] using mCur
      obtain ⟨pre, suf, eqOrd⟩ := List.append_of_mem mOrd
      obtain ⟨u3, vis, hsub, hvis, r3, hu3, su3, rr3, hit⟩ :=
        walkVisible_runs surf sg p ends suf.length le_rfl eqOrd cl side ab rr2 lp ((hu2.trans hu1).symm ▸ incU)
      exact ⟨u3, vis, by rw [eqOrd]; exact (hsub.trans (List.sublist_cons_self _ _)).trans (List.sublist_append_right _ _),
        hvis, r3, hu3, su3, rr3, hit⟩
  have heq : u3.heap = u.heap := hu3.trans (hu2.trans hu1)
  obtain ⟨t, r4, st, chg2, dn, lnT, f7, f8⟩ := commitClipped_runs p rr3 hrt (heq.symm ▸ hdU) (heq.symm ▸ bdU) (heq.symm ▸ lnU) ct ori
  have s34 := (Routine.seq_runs (port 27) r3 r4).mono le_rfl (by simp [Store.size, hu3] : max _ _ ≤ u2.size)
  have s24 := (Routine.seq_runs (port 27) r2 s34).mono le_rfl (by simp [Store.size, hu2] : max _ _ ≤ u1.size)
  have s14 := (Routine.seq_runs (port 27) r1 s24).mono le_rfl (by simp [Store.size, hu1] : max _ _ ≤ u.size)
  have s04 : (guardedRay back).Runs s t (guardedBase back + (stepFee back + 2) * vis.length) s.size :=
    (Routine.seq_runs (port 27) r0 s14).mono (by unfold guardedBase; simp only [Nat.mul_add]; omega) (by rw [szU]; exact max_le le_rfl le_rfl)
  exact ⟨t, vis, a, b, rt, hsub, hvis, s04, st.trans (su3.trans (su2.trans (su1.trans su))),
    sequence chg1 (heq ▸ chg2), dn, lnT, f7, f8, ct, ori, wl⟩

theorem guardedRay_runs {S T : Finset Point} {H : Finset Shortcut} {x : Data} {sd back : Bool}
    {f : Heap} {τ : Params} {c : PointCertificate S T H} {j : ColumnRay.Shot} {guard : Word}
    {s : State} {v : ColumnRay.Window}
    (surf : ClippedSurface x sd f τ T H) (sg : ClippedSigns f x sd τ)
    (p : Setup x sd τ f c j back) (ends : Refine.Ends f j.line)
    (pr : Present s.heap j back) (inc : CertRefine.Seed.Contains f s.heap)
    (aim : Exact.Target s j back guard) (hl : bankRegs s 16 = .ptr v.l.addr)
    (hr : bankRegs s 17 = .ptr v.r.addr)
    (wings : Refine.Wings (x.lane sd) v) (edge : Adjacent (ClippedChain T H) (v.l.eval τ) (v.r.eval τ)) (brV : Exact.Bracket τ v c.origin) :
    ∃ (t : State) (vis : List Loc) (a : Loc) (b : Option Loc) (rt : Option ℕ),
      vis.Sublist (ColumnRay.order back (x.lane sd)) ∧
      (∀ w ∈ vis, w.shortcut = none ∧ (w.eval τ).1 ∈ Ioo c.left.1 c.right.1 ∧
        (if back then (w.eval τ).1 < c.origin.1 else c.origin.1 < (w.eval τ).1)) ∧
      (guardedRay back).Runs s t (guardedBase back + (stepFee back + 2) * vis.length) s.size ∧
      saved t = saved s ∧ Changes (j.cells back) s.heap t.heap ∧ ColumnRay.Done x sd τ c j back t.heap ∧
      t.heap.lookup j.line.addr = some (lineRow (Scan.record j.line a b rt)) ∧
      field t.heap j.site.addr 7 = j.startL back guard ∧ field t.heap j.site.addr 8 = j.startR back guard ∧
      Scan.Contact τ (if back then c.left else c.right) a b j.line ∧
      (∀ y ∈ b, ColumnRay.Oriented x sd a y) ∧ RayHit x sd a b rt :=
  guardedRay_wide surf sg p ends pr inc aim hl hr wings (.of_adj surf wings edge) brV

end DCH.Unified.Merger.TwoPhaseEngine.Wing
