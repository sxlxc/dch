module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedTests
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedLaunch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay ColumnRay FingerTree24Mut
open TieBookWrapper (Heap)
open scoped Classical

def RayRegs (s : State) (j : ColumnRay.Shot) : Prop :=
  s.reg (port 16) = .ptr j.site.addr ∧ s.reg (port 17) = .ptr j.line.a.cache ∧
  s.reg (port 18) = .ptr j.line.b.cache ∧ s.reg (port 31) = .nil

def HitRegs (s : State) (a : Loc) (b : Option Loc) (rt : Option ℕ) : Prop :=
  s.reg (port 26) = .nil ∧ s.reg (port 28) = .ptr a.cache ∧
  s.reg (port 29) = JoinDelete.optPtr (b.map Loc.cache) ∧ s.reg (port 30) = JoinDelete.optPtr rt

def LoopRegs (s : State) (cur : Loc) : Prop :=
  s.reg (port 26) = .scalar 1 ∧ s.reg (port 19) = .ptr cur.addr

theorem RayRegs.keep {s t : State} (r : RayRegs s j) (k : KeepHigh s t) : RayRegs t j :=
  ⟨(k.2.2 16 (by decide)).trans r.1, (k.2.2 17 (by decide)).trans r.2.1,
   (k.2.2 18 (by decide)).trans r.2.2.1, (k.2.2 31 (by decide)).trans r.2.2.2⟩

def loadCutStep : Step R_tp 10 := .seqList [
  .read (port 25) 8 (port 0), .read (port 0) 6 (port 21), .read (port 21) 1 (port 22),
  .read (port 25) 9 (port 0), .read (port 0) 6 (port 24), .read (port 24) 3 (port 23)]

def setWallStep : Step R_tp 10 := .seqList [
  .read (port 19) 2 (port 28), .clear (port 29), .clear (port 30), .clear (port 26)]

def setEdgeStep (rA rB : Fin 32) : Step R_tp 10 := .seqList [
  .read (port rA) 2 (port 28), .read (port rB) 2 (port 29), .clear (port 30), .clear (port 26)]

def setCutStep : Step R_tp 10 := .seqList [
  .read (port 25) 0 (port 28), .read (port 25) 1 (port 29), .copy (port 25) (port 30), .clear (port 26)]

def setCurStep (r : Fin 32) : Step R_tp 10 := .seqList [
  .copy (port r) (port 19), .const 1 (port 26)]

def commitStep (back : Bool) : Step R_tp 10 := .seqList [
  .read (port 16) (boundField back) (port 6), .read (port 6) 2 (port 4),
  .write (port 4) 2 (port 28), .write (port 4) 3 (port 29), .write (port 4) 4 (port 30),
  .const 2 (port 5), .write (port 6) 0 (port 5)]

private theorem port_ne' {i j : Fin 32} (h : i.val ≠ j.val) : port i ≠ port j := Fusion.ports (Fin.ne_of_val_ne h)

theorem loadCut_runs {s : State} {f : Heap} {x : Data} {sd : Bool} {k : Cut} {a u₁ u₂ b : Loc}
    (hk : s.reg (port 25) = .ptr k.addr) (pin : PinnedLane x f sd)
    (c1 : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) a u₁)
    (c2 : DisjointCoreCreate.Bridge.Consecutive (x.lane sd) u₂ b)
    (ca : Access.Cache f a) (cb : Access.Cache f b)
    (rowK : ∃ row, f.lookup k.addr = some row ∧ row 8 = .ptr a.cache ∧ row 9 = .ptr b.cache)
    (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (loadCutStep.toRoutine (port 27)).Runs s t 13 s.size ∧ t.heap = s.heap ∧ saved t = saved s ∧
      t.reg (port 21) = .ptr a.addr ∧ t.reg (port 22) = .ptr u₁.addr ∧
      t.reg (port 23) = .ptr u₂.addr ∧ t.reg (port 24) = .ptr b.addr ∧
      (∀ i : Fin 32, 16 ≤ i.val → i.val ≠ 21 → i.val ≠ 22 → i.val ≠ 23 → i.val ≠ 24 → t.reg (port i) = s.reg (port i)) := by
  obtain ⟨_, rdk, r8, r9⟩ := rowK
  obtain ⟨p1, t1, eq1⟩ := c1; obtain ⟨_, rda, nxta, _, _, _⟩ := pin.links p1 a (u₁ :: t1) eq1
  obtain ⟨p2, t2, eq2⟩ := c2; obtain ⟨_, rdb, _, _, prvb, _⟩ := pin.links (p2 ++ [u₂]) b t2 (by simpa using eq2)
  obtain ⟨_, lka, _, _, _, ha'⟩ := ca; obtain ⟨_, lkb, _, _, _, hb'⟩ := cb
  let u := (((((s.put (port 0) (.ptr a.cache)).put (port 21) (.ptr a.addr)).put (port 22) (.ptr u₁.addr)).put
    (port 0) (.ptr b.cache)).put (port 24) (.ptr b.addr)).put (port 23) (.ptr u₂.addr)
  have ev : loadCutStep.exec s = some u := by
    simp (disch := apply port_ne'; decide) [loadCutStep, Step.seqList, Step.exec, Store.put, u, hk, sub _ _ rdk, r8, r9,
      sub _ _ lka, ha', sub _ _ rda, nxta, sub _ _ lkb, hb', sub _ _ rdb, prvb, Direct.first, Direct.last, front, JoinDelete.optPtr]
  refine ⟨u, (Step.sound _ _ ev).1.mono (by decide) le_rfl, rfl,
    by funext j; simp [u, Store.put, Fusion.reg_saved, apart],
    by simp (disch := apply port_ne'; decide) [u, Store.put],
    by simp (disch := apply port_ne'; decide) [u, Store.put],
    by simp (disch := apply port_ne'; decide) [u, Store.put],
    by simp (disch := apply port_ne'; decide) [u, Store.put],
    fun i hi h21 h22 h23 h24 => by simp (disch := apply port_ne'; omega) [u, Store.put]⟩

theorem setEdge_runs {s : State} {f : Heap} {j : ColumnRay.Shot} {a b : Loc} {rA rB : Fin 32}
    (hB28 : rB.val ≠ 28) (rr : RayRegs s j)
    (pa : s.reg (port rA) = .ptr a.addr) (pb : s.reg (port rB) = .ptr b.addr)
    (la : ∃ r, f.lookup a.addr = some r ∧ r 2 = .ptr a.cache) (lb : ∃ r, f.lookup b.addr = some r ∧ r 2 = .ptr b.cache)
    (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, ((setEdgeStep rA rB).toRoutine (port 27)).Runs s t 9 s.size ∧ t.heap = s.heap ∧ saved t = saved s ∧
      RayRegs t j ∧ HitRegs t a (some b) none := by
  obtain ⟨_, rda, ca⟩ := la; obtain ⟨_, rdb, cb⟩ := lb
  let u := (((s.put (port 28) (.ptr a.cache)).put (port 29) (.ptr b.cache)).put (port 30) .nil).put (port 26) .nil
  have ev : (setEdgeStep rA rB).exec s = some u := by
    simp (disch := apply port_ne'; omega) [setEdgeStep, Step.seqList, Step.exec, Store.put, u, pa, pb, sub _ _ rda, sub _ _ rdb, ca, cb]
  refine ⟨u, (Step.sound _ _ ev).1.mono (by simp [setEdgeStep, Step.seqList, Step.cost]) le_rfl, rfl,
    by funext i; simp [u, Store.put, Fusion.reg_saved, apart],
    ⟨by simp (disch := apply port_ne'; decide) [u, Store.put, rr.1], by simp (disch := apply port_ne'; decide) [u, Store.put, rr.2.1],
     by simp (disch := apply port_ne'; decide) [u, Store.put, rr.2.2.1], by simp (disch := apply port_ne'; decide) [u, Store.put, rr.2.2.2]⟩,
    ⟨by simp [u, Store.put], by simp (disch := apply port_ne'; decide) [u, Store.put],
     by simp (disch := apply port_ne'; decide) [u, Store.put, JoinDelete.optPtr], by simp (disch := apply port_ne'; decide) [u, Store.put, JoinDelete.optPtr]⟩⟩

theorem setCut_runs {s : State} {f : Heap} {j : ColumnRay.Shot} {k : Cut} (rr : RayRegs s j)
    (pk : s.reg (port 25) = .ptr k.addr)
    (lk : ∃ r, f.lookup k.addr = some r ∧ r 0 = .ptr k.left.cache ∧ r 1 = .ptr k.right.cache)
    (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (setCutStep.toRoutine (port 27)).Runs s t 9 s.size ∧ t.heap = s.heap ∧ saved t = saved s ∧
      RayRegs t j ∧ HitRegs t k.left (some k.right) (some k.addr) := by
  obtain ⟨_, rdk, kl, kr⟩ := lk
  let u := (((s.put (port 28) (.ptr k.left.cache)).put (port 29) (.ptr k.right.cache)).put (port 30) (.ptr k.addr)).put (port 26) .nil
  have ev : setCutStep.exec s = some u := by
    simp (disch := apply port_ne'; decide) [setCutStep, Step.seqList, Step.exec, Store.put, u, pk, sub _ _ rdk, kl, kr]
  refine ⟨u, (Step.sound _ _ ev).1.mono (by decide) le_rfl, rfl,
    by funext i; simp [u, Store.put, Fusion.reg_saved, apart],
    ⟨by simp (disch := apply port_ne'; decide) [u, Store.put, rr.1], by simp (disch := apply port_ne'; decide) [u, Store.put, rr.2.1],
     by simp (disch := apply port_ne'; decide) [u, Store.put, rr.2.2.1], by simp (disch := apply port_ne'; decide) [u, Store.put, rr.2.2.2]⟩,
    ⟨by simp [u, Store.put], by simp (disch := apply port_ne'; decide) [u, Store.put],
     by simp (disch := apply port_ne'; decide) [u, Store.put, JoinDelete.optPtr], by simp (disch := apply port_ne'; decide) [u, Store.put, JoinDelete.optPtr]⟩⟩

end DCH.Unified.Merger.TwoPhaseEngine.Wing
