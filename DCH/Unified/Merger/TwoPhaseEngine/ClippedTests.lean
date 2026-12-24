module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedSigns
public import DCH.Unified.Merger.ColumnRay.Compare
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay ColumnRay FingerTree24Mut
open TieBookWrapper (Heap)
open scoped Classical

def orientCode := Shadow.check polyOrient ![0, 1, 2] true
def cornerSideCode := Shadow.check polySideOfMeet ![0, 1, 2, 3, 4, 5] true
def cornerXCode (back : Bool) := Shadow.check polyMeetXVsPt ![0, 1, 2, 3, 4] back

def prepOrient (rP : Fin 32) : Step R_tp 10 := .seqList [
  .copy (port 17) (port 0), .copy (port 18) (port 1), .read (port rP) 2 (port 2)]
def prepCornerSide (r1 r2 : Fin 32) : Step R_tp 10 := .seqList [
  .copy (port 17) (port 0), .copy (port 18) (port 1), .read (port r1) 2 (port 2),
  .read (port r2) 2 (port 3), .read (port 25) 0 (port 4), .read (port 25) 1 (port 5)]
def prepCornerX (r1 r2 : Fin 32) (back : Bool) : Step R_tp 10 := .seqList [
  .read (port r1) 2 (port 0), .read (port r2) 2 (port 1), .read (port 25) 0 (port 2),
  .read (port 25) 1 (port 3), .copy (port (if back then 17 else 18)) (port 4)]

def checkOrient (rP : Fin 32) : Machine :=
  .seq (port 27) ((prepOrient rP).toRoutine (port 27)) (embed (checkCode orientCode))
def checkCornerSide (r1 r2 : Fin 32) : Machine :=
  .seq (port 27) ((prepCornerSide r1 r2).toRoutine (port 27)) (embed (checkCode cornerSideCode))
def checkCornerX (r1 r2 : Fin 32) (back : Bool) : Machine :=
  .seq (port 27) ((prepCornerX r1 r2 back).toRoutine (port 27)) (embed (checkCode (cornerXCode back)))

def orientFee := 8 + orientCode.cost
def cornerSideFee := 14 + cornerSideCode.cost
def cornerXFee (back : Bool) := 12 + (cornerXCode back).cost

def KeepHigh (s t : State) : Prop :=
  t.heap = s.heap ∧ saved t = saved s ∧ ∀ i : Fin 32, 16 ≤ i.val → t.reg (port i) = s.reg (port i)

theorem KeepHigh.trans {s u t : State} (a : KeepHigh s u) (b : KeepHigh u t) : KeepHigh s t :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, fun i hi => (b.2.2 i hi).trans (a.2.2 i hi)⟩

private theorem port_ne {i j : Fin 32} (h : i.val ≠ j.val) : port i ≠ port j := Fusion.ports (Fin.ne_of_val_ne h)

private theorem has_of_tag {s : State} {f : Heap} {v : Loc} {i : Shadow.Slot}
    (r : (base16 (low s)).reg (Fin.castAdd 10 i) = .ptr v.cache) (c : SymbolicApply.TaggedPointRow f v.cache v.point)
    (sub : CertRefine.Seed.Contains f s.heap) : Shadow.Has (base16 (low s)) i v.point := by
  obtain ⟨row, rd, h0, h1, h2⟩ := c; exact ⟨v.cache, row, r, sub _ _ rd, h0, h1, h2⟩

private theorem run_check {s u : State} {p : Step R_tp 10} {c : Shadow.Code} {k : ℕ} {b : Bool}
    (prep : (p.toRoutine (port 27)).Runs s u k s.size) (ku : KeepHigh s u) (ret : Shadow.Returns c (base16 (low u)) b) :
    ∃ t, (Routine.seq (port 27) (p.toRoutine (port 27)) (embed (checkCode c))).Runs s t (k + 1 + c.cost) s.size ∧
      KeepHigh s t ∧ t.reg (port 14) = Shadow.bit b := by
  obtain ⟨y, run, hy, out, keep⟩ := check_runs (s := low u) ret; obtain ⟨t, call, e, kt⟩ := embed_runs (s := u) run
  have hkh : KeepHigh u t := ⟨(congrArg Store.heap e).trans hy, kt, fun i hi => by rw [← Fusion.reg_low, e, keep i hi, Fusion.reg_low]⟩
  exact ⟨t, (Routine.seq_runs (port 27) prep call).mono (by omega)
    (max_le le_rfl (by change u.heap.keys.card ≤ s.heap.keys.card; rw [ku.1])), ku.trans hkh, by rw [← Fusion.reg_low, e, out]⟩

theorem checkOrient_runs {s : State} {f : Heap} {d : Line} {w : Loc} {rP : Fin 32} (hr : 16 ≤ rP.val)
    (ha : s.reg (port 17) = .ptr d.a.cache) (hb : s.reg (port 18) = .ptr d.b.cache) (hp : s.reg (port rP) = .ptr w.addr)
    (lw : ∃ row, f.lookup w.addr = some row ∧ row 2 = .ptr w.cache)
    (ca : SymbolicApply.TaggedPointRow f d.a.cache d.a.point) (cb : SymbolicApply.TaggedPointRow f d.b.cache d.b.point) (cw : SymbolicApply.TaggedPointRow f w.cache w.point) (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (checkOrient rP).Runs s t orientFee s.size ∧ KeepHigh s t ∧
      t.reg (port 14) = Shadow.bit (Shadow.accepts true (decidePred polyOrient ![d.a.point, d.b.point, w.point])) := by
  obtain ⟨_, rd, cptr⟩ := lw
  let u := ((s.put (port 0) (.ptr d.a.cache)).put (port 1) (.ptr d.b.cache)).put (port 2) (.ptr w.cache)
  have ev : (prepOrient rP).exec s = some u := by
    simp (disch := apply port_ne; omega) [prepOrient, Step.seqList, Step.exec, Store.put, u, ha, hb, hp, sub _ _ rd, cptr]
  have prep : ((prepOrient rP).toRoutine (port 27)).Runs s u 7 s.size := (Step.sound _ _ ev).1.mono (by simp [prepOrient, Step.seqList, Step.cost]) le_rfl
  have ku : KeepHigh s u := ⟨rfl, by funext j; simp [u, Store.put, Fusion.reg_saved, apart], fun i hi => by simp (disch := apply port_ne; omega) [u, Store.put]⟩
  exact run_check prep ku (Shadow.check_exec polyOrient (ports := ![0, 1, 2]) (ps := ![d.a.point, d.b.point, w.point])
    (fun j => by fin_cases j <;> exact has_of_tag rfl (by assumption) sub) true)

theorem checkCornerSide_runs {s : State} {f : Heap} {d : Line} {u₁ u₂ : Loc} {k : Cut} {r1 r2 : Fin 32}
    (_h1 : 16 ≤ r1.val) (h2 : 16 ≤ r2.val) (ha : s.reg (port 17) = .ptr d.a.cache) (hb : s.reg (port 18) = .ptr d.b.cache)
    (hp1 : s.reg (port r1) = .ptr u₁.addr) (hp2 : s.reg (port r2) = .ptr u₂.addr) (hk : s.reg (port 25) = .ptr k.addr)
    (l1 : ∃ row, f.lookup u₁.addr = some row ∧ row 2 = .ptr u₁.cache) (l2 : ∃ row, f.lookup u₂.addr = some row ∧ row 2 = .ptr u₂.cache)
    (lk : ∃ row, f.lookup k.addr = some row ∧ row 0 = .ptr k.left.cache ∧ row 1 = .ptr k.right.cache)
    (ca : SymbolicApply.TaggedPointRow f d.a.cache d.a.point) (cb : SymbolicApply.TaggedPointRow f d.b.cache d.b.point) (c1 : SymbolicApply.TaggedPointRow f u₁.cache u₁.point)
    (c2 : SymbolicApply.TaggedPointRow f u₂.cache u₂.point) (cl : SymbolicApply.TaggedPointRow f k.left.cache k.left.point) (cr : SymbolicApply.TaggedPointRow f k.right.cache k.right.point) (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (checkCornerSide r1 r2).Runs s t cornerSideFee s.size ∧ KeepHigh s t ∧
      t.reg (port 14) = Shadow.bit (Shadow.accepts true (decidePred polySideOfMeet ![d.a.point, d.b.point, u₁.point, u₂.point, k.left.point, k.right.point])) := by
  obtain ⟨_, rd1, cp1⟩ := l1; obtain ⟨_, rd2, cp2⟩ := l2; obtain ⟨_, rdk, kl, kr⟩ := lk
  let u := (((((s.put (port 0) (.ptr d.a.cache)).put (port 1) (.ptr d.b.cache)).put (port 2) (.ptr u₁.cache)).put
    (port 3) (.ptr u₂.cache)).put (port 4) (.ptr k.left.cache)).put (port 5) (.ptr k.right.cache)
  have ev : (prepCornerSide r1 r2).exec s = some u := by
    simp (disch := apply port_ne; omega) [prepCornerSide, Step.seqList, Step.exec, Store.put, u, ha, hb, hp1, hp2, hk, sub _ _ rd1, sub _ _ rd2, sub _ _ rdk, cp1, cp2, kl, kr]
  have prep : ((prepCornerSide r1 r2).toRoutine (port 27)).Runs s u 13 s.size := (Step.sound _ _ ev).1.mono (by simp [prepCornerSide, Step.seqList, Step.cost]) le_rfl
  have ku : KeepHigh s u := ⟨rfl, by funext j; simp [u, Store.put, Fusion.reg_saved, apart], fun i hi => by simp (disch := apply port_ne; omega) [u, Store.put]⟩
  exact run_check prep ku (Shadow.check_exec polySideOfMeet (ports := ![0, 1, 2, 3, 4, 5]) (ps := ![d.a.point, d.b.point, u₁.point, u₂.point, k.left.point, k.right.point])
    (fun j => by fin_cases j <;> exact has_of_tag rfl (by assumption) sub) true)

theorem checkCornerX_runs {s : State} {f : Heap} {d : Line} {u₁ u₂ : Loc} {k : Cut} {r1 r2 : Fin 32} {back : Bool}
    (_h1 : 16 ≤ r1.val) (h2 : 16 ≤ r2.val) (ha : s.reg (port 17) = .ptr d.a.cache) (hb : s.reg (port 18) = .ptr d.b.cache)
    (hp1 : s.reg (port r1) = .ptr u₁.addr) (hp2 : s.reg (port r2) = .ptr u₂.addr) (hk : s.reg (port 25) = .ptr k.addr)
    (l1 : ∃ row, f.lookup u₁.addr = some row ∧ row 2 = .ptr u₁.cache) (l2 : ∃ row, f.lookup u₂.addr = some row ∧ row 2 = .ptr u₂.cache)
    (lk : ∃ row, f.lookup k.addr = some row ∧ row 0 = .ptr k.left.cache ∧ row 1 = .ptr k.right.cache)
    (c1 : SymbolicApply.TaggedPointRow f u₁.cache u₁.point) (c2 : SymbolicApply.TaggedPointRow f u₂.cache u₂.point) (cl : SymbolicApply.TaggedPointRow f k.left.cache k.left.point)
    (cr : SymbolicApply.TaggedPointRow f k.right.cache k.right.point) (co : SymbolicApply.TaggedPointRow f (DisjointCoreCreate.Anchors.endpoint back d.a d.b).cache (DisjointCoreCreate.Anchors.endpoint back d.a d.b).point) (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (checkCornerX r1 r2 back).Runs s t (cornerXFee back) s.size ∧ KeepHigh s t ∧
      t.reg (port 14) = Shadow.bit (Shadow.accepts back (decidePred polyMeetXVsPt ![u₁.point, u₂.point, k.left.point, k.right.point, (DisjointCoreCreate.Anchors.endpoint back d.a d.b).point])) := by
  obtain ⟨_, rd1, cp1⟩ := l1; obtain ⟨_, rd2, cp2⟩ := l2; obtain ⟨_, rdk, kl, kr⟩ := lk
  let u := ((((s.put (port 0) (.ptr u₁.cache)).put (port 1) (.ptr u₂.cache)).put (port 2) (.ptr k.left.cache)).put
    (port 3) (.ptr k.right.cache)).put (port 4) (.ptr (DisjointCoreCreate.Anchors.endpoint back d.a d.b).cache)
  have ev : (prepCornerX r1 r2 back).exec s = some u := by
    cases back <;> simp (disch := apply port_ne; omega) [prepCornerX, Step.seqList, Step.exec, Store.put, u, ha, hb, hp1, hp2, hk,
      sub _ _ rd1, sub _ _ rd2, sub _ _ rdk, cp1, cp2, kl, kr, DisjointCoreCreate.Anchors.endpoint]
  have prep : ((prepCornerX r1 r2 back).toRoutine (port 27)).Runs s u 11 s.size := (Step.sound _ _ ev).1.mono (by cases back <;> simp [prepCornerX, Step.seqList, Step.cost]) le_rfl
  have ku : KeepHigh s u := ⟨rfl, by funext j; simp [u, Store.put, Fusion.reg_saved, apart], fun i hi => by simp (disch := apply port_ne; omega) [u, Store.put]⟩
  exact run_check prep ku (Shadow.check_exec polyMeetXVsPt (ports := ![0, 1, 2, 3, 4])
    (ps := ![u₁.point, u₂.point, k.left.point, k.right.point, (DisjointCoreCreate.Anchors.endpoint back d.a d.b).point])
    (fun j => by fin_cases j <;> exact has_of_tag rfl (by assumption) sub) back)

end DCH.Unified.Merger.TwoPhaseEngine.Wing
