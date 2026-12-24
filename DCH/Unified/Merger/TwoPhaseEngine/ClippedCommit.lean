module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedLoad
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay ColumnRay FingerTree24Mut
open TieBookWrapper (Heap)
open scoped Classical

private theorem port_ne'' {i j : Fin 32} (h : i.val ≠ j.val) : port i ≠ port j := Fusion.ports (Fin.ne_of_val_ne h)

theorem setWall_runs {s : State} {f : Heap} {j : ColumnRay.Shot} {w : Loc} (rr : RayRegs s j)
    (pw : s.reg (port 19) = .ptr w.addr) (lw : ∃ r, f.lookup w.addr = some r ∧ r 2 = .ptr w.cache)
    (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (setWallStep.toRoutine (port 27)).Runs s t 9 s.size ∧ t.heap = s.heap ∧ saved t = saved s ∧
      RayRegs t j ∧ HitRegs t w none none := by
  obtain ⟨_, rdw, cw⟩ := lw
  let u := (((s.put (port 28) (.ptr w.cache)).put (port 29) .nil).put (port 30) .nil).put (port 26) .nil
  have ev : setWallStep.exec s = some u := by
    simp (disch := apply port_ne''; decide) [setWallStep, Step.seqList, Step.exec, Store.put, u, pw, sub _ _ rdw, cw]
  refine ⟨u, (Step.sound _ _ ev).1.mono (by decide) le_rfl, rfl,
    by funext i; simp [u, Store.put, Fusion.reg_saved, apart],
    ⟨by simp (disch := apply port_ne''; decide) [u, Store.put, rr.1], by simp (disch := apply port_ne''; decide) [u, Store.put, rr.2.1],
     by simp (disch := apply port_ne''; decide) [u, Store.put, rr.2.2.1], by simp (disch := apply port_ne''; decide) [u, Store.put, rr.2.2.2]⟩,
    ⟨by simp [u, Store.put], by simp (disch := apply port_ne''; decide) [u, Store.put],
     by simp (disch := apply port_ne''; decide) [u, Store.put, JoinDelete.optPtr], by simp (disch := apply port_ne''; decide) [u, Store.put, JoinDelete.optPtr]⟩⟩

theorem setCur_runs {s : State} {j : ColumnRay.Shot} {w : Loc} {r : Fin 32}
    (rr : RayRegs s j) (pw : s.reg (port r) = .ptr w.addr) :
    ∃ t, ((setCurStep r).toRoutine (port 27)).Runs s t 5 s.size ∧ t.heap = s.heap ∧ saved t = saved s ∧
      RayRegs t j ∧ LoopRegs t w := by
  let u := (s.put (port 19) (.ptr w.addr)).put (port 26) (.scalar 1)
  have ev : (setCurStep r).exec s = some u := by
    simp (disch := apply port_ne''; decide) [setCurStep, Step.seqList, Step.exec, Store.put, u, pw]
  refine ⟨u, (Step.sound _ _ ev).1.mono (by simp [setCurStep, Step.seqList, Step.cost]) le_rfl, rfl,
    by funext i; simp [u, Store.put, Fusion.reg_saved, apart],
    ⟨by simp (disch := apply port_ne''; decide) [u, Store.put, rr.1], by simp (disch := apply port_ne''; decide) [u, Store.put, rr.2.1],
     by simp (disch := apply port_ne''; decide) [u, Store.put, rr.2.2.1], by simp (disch := apply port_ne''; decide) [u, Store.put, rr.2.2.2]⟩,
    ⟨by simp [u, Store.put], by simp (disch := apply port_ne''; decide) [u, Store.put]⟩⟩

theorem commitClipped_runs {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
    {x : Data} {f : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot} {cur : Word}
    {s : State} {a : Loc} {b : Option Loc} {rt : Option ℕ}
    (p : Setup x sd τ f c j back) (rr : RayRegs s j) (hr : HitRegs s a b rt)
    (hd : s.heap.lookup j.site.addr = some (j.header (j.startL back cur) (j.startR back cur)))
    (bd : s.heap.lookup (j.bound back).addr = some (boundRow (j.bound back) j.stop))
    (ln : s.heap.lookup j.line.addr = some (lineRow j.line))
    (contact : Scan.Contact τ (if back then c.left else c.right) a b j.line)
    (ori : ∀ y ∈ b, ColumnRay.Oriented x sd a y) :
    ∃ t, ((commitStep back).toRoutine (port 27)).Runs s t 15 s.size ∧ saved t = saved s ∧
      Changes (j.cells back) s.heap t.heap ∧ ColumnRay.Done x sd τ c j back t.heap ∧
      t.heap.lookup j.line.addr = some (lineRow (Scan.record j.line a b rt)) ∧
      field t.heap j.site.addr 7 = j.startL back cur ∧ field t.heap j.site.addr 8 = j.startR back cur := by
  have hbf : j.header (j.startL back cur) (j.startR back cur) (boundField back) = .ptr (j.bound back).addr := by cases back <;> rfl
  have hln : boundRow (j.bound back) j.stop 2 = .ptr j.line.addr := by
    change JoinDelete.optPtr ((j.bound back).line.map Line.addr) = _; rw [p.line]; rfl
  let y := Scan.finished j.site back j.line a b rt
  have hline : Function.update (Function.update (Function.update (lineRow j.line) 2 (.ptr a.cache)) 3
      (JoinDelete.optPtr (b.map Loc.cache))) 4 (JoinDelete.optPtr rt) = lineRow (Scan.record j.line a b rt) := by
    funext i; fin_cases i <;> rfl
  have hbd : Function.update (boundRow (j.bound back) j.stop) 0 (.scalar 2) =
      boundRow (boundary y back) j.stop := by
    have eq : boundary y back = Scan.installHit (j.bound back) j.line a b rt := by cases back <;> rfl
    rw [eq]; funext i; fin_cases i <;> simp [boundRow, Scan.installHit, Kind.code, p.line, Scan.record]
  let h1 := s.heap.insert j.line.addr (lineRow (Scan.record j.line a b rt))
  let h2 := h1.insert (j.bound back).addr (boundRow (boundary y back) j.stop)
  let r' := (((s.put (port 6) (.ptr (j.bound back).addr)).put (port 4) (.ptr j.line.addr)).put (port 5) (.scalar 2)).reg
  let t : State := ⟨r', h2⟩
  have hbd1 : h1.lookup (j.bound back).addr = some (boundRow (j.bound back) j.stop) :=
    (Finmap.lookup_insert_of_ne _ p.other).trans bd
  have ev : (commitStep back).exec s = some t := by
    simp (disch := apply port_ne''; decide) [commitStep, Step.seqList, Step.exec, Store.put, rr.1,
      hr.2.1, hr.2.2.1, hr.2.2.2, hd, hbf, bd, hln, ln, hline, hbd1, hbd, t, r', h1, h2, Finmap.insert_insert]
  have chg : Changes (j.cells back) s.heap h2 :=
    (Changes.write .refl (by simp [Shot.cells]) (Finmap.mem_of_lookup_eq_some ln) _).write
      (by simp [Shot.cells]) (Finmap.mem_of_lookup_eq_some bd) _
  have hsit : h2.lookup j.site.addr = some (siteRow y j.p j.q (j.startL back cur) (j.startR back cur) j.work) := by
    have : siteRow y j.p j.q (j.startL back cur) (j.startR back cur) j.work =
        j.header (j.startL back cur) (j.startR back cur) := by cases back <;> rfl
    rw [this]; exact (Finmap.lookup_insert_of_ne _ p.apart).trans ((Finmap.lookup_insert_of_ne _ p.head).trans hd)
  have hln2 : h2.lookup j.line.addr = some (lineRow (Scan.record j.line a b rt)) :=
    (Finmap.lookup_insert_of_ne _ p.other.symm).trans (Finmap.lookup_insert _)
  have geom : Scan.Geometry τ j.site back j.line a b c := ⟨p.edge, p.vertex, p.origin, contact⟩
  have hy7 : field h2 j.site.addr 7 = j.startL back cur := by rw [field, hsit]; rfl
  have hy8 : field h2 j.site.addr 8 = j.startR back cur := by rw [field, hsit]; rfl
  refine ⟨t, (Step.sound _ _ ev).1.mono (by cases back <;> decide) le_rfl,
    by funext i; simp [t, r', Store.put, Fusion.reg_saved, apart], chg,
    ⟨a, b, rt, j.startL back cur, j.startR back cur, hsit, Finmap.lookup_insert _, hln2, geom.matches,
      by intro d md; have eq : boundary y back = Scan.installHit (j.bound back) j.line a b rt := by cases back <;> rfl
         rw [eq] at md; simp [Scan.installHit, Scan.record] at md; subst md; exact fun _ hu _ hv => by
           simp at hu hv; subst hu; exact ori _ hv⟩, hln2, hy7, hy8⟩

end DCH.Unified.Merger.TwoPhaseEngine.Wing
