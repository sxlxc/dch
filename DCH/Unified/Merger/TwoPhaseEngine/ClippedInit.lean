module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedWalk
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay ColumnRay FingerTree24Mut Set
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open TieBookWrapper (Heap)
open scoped Classical

def initRegsStep (back : Bool) : Step R_tp 10 := .seqList [
  .copy (high (sitePort back)) (port 16), .read (port 16) (boundField back) (port 0),
  .read (port 0) 2 (port 1), .read (port 1) 0 (port 17), .read (port 1) 1 (port 18),
  .clear (port 31), .copy (high 16) (port 19), .copy (high 17) (port 20)]

def StartOut {S T : Finset Point} {H : Finset Shortcut} (x : Data) (sd back : Bool) (τ : Params)
    (c : PointCertificate S T H) (j : ColumnRay.Shot) (t : State) : Prop :=
  RayRegs t j ∧
  ((∃ a b rt, HitRegs t a b rt ∧ Scan.Contact τ (if back then c.left else c.right) a b j.line ∧
      (∀ y ∈ b, ColumnRay.Oriented x sd a y) ∧ RayHit x sd a b rt) ∨
   ∃ cur, cur ∈ x.lane sd ∧ cur.shortcut = none ∧
     (if back then (cur.eval τ).1 ≤ c.origin.1 else c.origin.1 ≤ (cur.eval τ).1) ∧
     lineYAt (j.line.a.eval τ) (j.line.b.eval τ) (cur.eval τ).1 < roof (UpperChain (discretize T H)) (cur.eval τ).1 ∧
     LoopRegs t cur)

private theorem pne' {i j : Fin 32} (h : i.val ≠ j.val) : port i ≠ port j := Fusion.ports (Fin.ne_of_val_ne h)
private theorem hpne (i j : Fin 32) : high i ≠ port j := apart _ _
private theorem phne (i j : Fin 32) : port i ≠ high j := (apart _ _).symm

theorem initRegs_runs {S T : Finset Point} {H : Finset Shortcut} {x : Data} {sd back : Bool}
    {f : Heap} {τ : Params} {c : PointCertificate S T H} {j : ColumnRay.Shot} {cur : Word}
    {s : State} {v : ColumnRay.Window} (p : Setup x sd τ f c j back)
    (hd : s.heap.lookup j.site.addr = some (j.header (j.startL back cur) (j.startR back cur)))
    (bd : s.heap.lookup (j.bound back).addr = some (boundRow (j.bound back) j.stop))
    (ln : s.heap.lookup j.line.addr = some (lineRow j.line))
    (hs : bankRegs s (sitePort back) = .ptr j.site.addr)
    (hl : bankRegs s 16 = .ptr v.l.addr) (hr : bankRegs s 17 = .ptr v.r.addr) :
    ∃ t, ((initRegsStep back).toRoutine (port 27)).Runs s t 15 s.size ∧ t.heap = s.heap ∧ saved t = saved s ∧
      RayRegs t j ∧ t.reg (port 19) = .ptr v.l.addr ∧ t.reg (port 20) = .ptr v.r.addr := by
  have hbf : j.header (j.startL back cur) (j.startR back cur) (boundField back) = .ptr (j.bound back).addr := by cases back <;> rfl
  have hln : boundRow (j.bound back) j.stop 2 = .ptr j.line.addr := by
    change JoinDelete.optPtr ((j.bound back).line.map Line.addr) = _; rw [p.line]; rfl
  change s.reg (high (sitePort back)) = _ at hs; change s.reg (high 16) = _ at hl; change s.reg (high 17) = _ at hr
  let u := (((((((s.put (port 16) (.ptr j.site.addr)).put (port 0) (.ptr (j.bound back).addr)).put
    (port 1) (.ptr j.line.addr)).put (port 17) (.ptr j.line.a.cache)).put (port 18) (.ptr j.line.b.cache)).put
    (port 31) .nil).put (port 19) (.ptr v.l.addr)).put (port 20) (.ptr v.r.addr)
  have ev : (initRegsStep back).exec s = some u := by
    simp (disch := first | exact hpne _ _ | exact phne _ _ | apply pne'; decide)
      [initRegsStep, Step.seqList, Step.exec, Store.put, u, hs, hl, hr, hd, hbf, bd, hln, ln, lineRow]
  refine ⟨u, (Step.sound _ _ ev).1.mono (by cases back <;> decide) le_rfl, rfl,
    by funext i; simp [u, Store.put, Fusion.reg_saved, apart],
    ⟨by simp (disch := apply pne'; decide) [u, Store.put], by simp (disch := apply pne'; decide) [u, Store.put],
     by simp (disch := apply pne'; decide) [u, Store.put], by simp (disch := apply pne'; decide) [u, Store.put]⟩,
    by simp (disch := apply pne'; decide) [u, Store.put], by simp [u, Store.put]⟩

theorem startCut_runs {S T : Finset Point} {H : Finset Shortcut} {x : Data} {sd back : Bool}
    {f : Heap} {τ : Params} {c : PointCertificate S T H} {j : ColumnRay.Shot} {s : State}
    {k : Cut} {a u₁ u₂ b : Loc} (surf : ClippedSurface x sd f τ T H) (sg : ClippedSigns f x sd τ)
    (p : Setup x sd τ f c j back) (ends : Refine.Ends f j.line) (mk : k ∈ x.cuts sd)
    (br : Contact.ClearBracket (x.lane sd) k a b)
    (c1 : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) a u₁)
    (c2 : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) u₂ b)
    (hu₁ : u₁.shortcut = some k.addr) (hu₂ : u₂.shortcut = some k.addr)
    (scope : ∀ w ∈ x.lane sd, w.shortcut = some k.addr ↔ (w.eval τ).1 ∈ Ioo (a.eval τ).1 (b.eval τ).1)
    (h12 : (u₁.eval τ).1 ≤ (u₂.eval τ).1)
    (rowK : ∃ row, f.lookup k.addr = some row ∧ row 8 = .ptr a.cache ∧ row 9 = .ptr b.cache)
    (hOrg : c.origin.1 ∈ Icc (a.eval τ).1 (b.eval τ).1)
    (rr : RayRegs s j) (hk : s.reg (port 25) = .ptr k.addr) (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (Routine.seq (port 27) (loadCutStep.toRoutine (port 27)) (testCut back)).Runs s t (cutFee back + 14) s.size ∧
      t.heap = s.heap ∧ saved t = saved s ∧ StartOut x sd back τ c j t := by
  obtain ⟨w, rL, hw, sw, p21, p22, p23, p24, keepW⟩ := loadCut_runs hk surf.lane.pin c1 c2
    (surf.lane.cache a br.left) (surf.lane.cache b br.right) rowK sub
  have rrw : RayRegs w j := ⟨(keepW 16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rr.1,
    (keepW 17 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rr.2.1,
    (keepW 18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rr.2.2.1,
    (keepW 31 (by decide) (by decide) (by decide) (by decide) (by decide)).trans rr.2.2.2⟩
  have ldw : CutLoaded w a u₁ u₂ b k := ⟨p21, p22, p23, p24, (keepW 25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hk⟩
  obtain ⟨t, rT, ht, st, rrt, res⟩ := testCut_runs surf sg p ends mk br c1 c2 hu₁ hu₂ scope h12 rrw ldw
    (hw.symm ▸ sub) (qTop := c.origin.1) hOrg (by cases back <;> exact le_rfl) (by cases back <;> intro h <;> exact (lt_irrefl _ h).elim)
    (origin_above p.edge p.origin)
  refine ⟨t, (Routine.seq_runs (port 27) rL rT).mono (by omega) (by simp [Store.size, hw]), ht.trans hw, st.trans sw, rrt, ?_⟩
  rcases res with hit | ⟨lpt, hgt⟩
  · exact .inl hit
  · exact .inr ⟨if back then a else b, by cases back <;> [exact br.right; exact br.left],
      by cases back <;> [exact br.clearRight; exact br.clearLeft],
      by cases back <;> [exact hOrg.2; exact hOrg.1], hgt, lpt⟩

end DCH.Unified.Merger.TwoPhaseEngine.Wing
