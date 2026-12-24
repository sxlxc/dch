module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Shoulder
import Mathlib.Tactic

/-! Test both virtual ends of a run. A failed test charges a newly passed column. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Ribbon
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open TieBookWrapper (Heap)
open ColumnRay Wing
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {x : Data} {sd : Bool} {f : Heap} {τ : Params} {S T : Finset Point} {H : Finset Shortcut}
  {a b c d : Loc} {k j : Cut}

open FingerTree24Mut
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {back : Bool} {cert : PointCertificate S T H} {j₀ : ColumnRay.Shot}
  {P Q : Point} {s t : State} {r r' : Fin 32}

open DisjointCoreCreate.Bridge (Consecutive)
variable {u v w m n : Loc} {R : State → Prop}

def full (back : Bool) : Machine :=
  testCutNear (if back then 23 else 21) (if back then 24 else 22) back
    ((setEdgeStep (if back then 23 else 21) (if back then 24 else 22)).toRoutine (port 27))
    (far back)

def Progress (back : Bool) (cert : PointCertificate S T H) (τ : Params)
    (a : Loc) (P : Point) (u : Loc) (Q : Point) :=
  col τ back a < col τ back u ∧ axis back P.1 < axis back Q.1 ∧ (axis back cert.origin.1 < axis back Q.1 ∨ a.shortcut = none)

theorem Probe.full_runs (probe : Probe x sd f τ cert j₀ back) (arm : Armed f j₀ s)
    (run : Run x sd back τ f k a u v b) (ld : loaded back s a u v b k)
    (mark : Mark x sd back τ a P) (under : Below back cert τ j₀ P)
    (side : axis back cert.origin.1 ≤ col τ back u) :
    Good (full back) s (Wing.cutFee back + 3)
      (Result x sd back τ cert j₀ (Advance x sd back τ cert j₀ (Progress back cert τ a P))) := by
  let cont := Advance x sd back τ cert j₀ (Progress back cert τ a P)
  have entry := run.entry probe.surface mark
  have win (t) (keep : KeepHigh s t) (reach : Reach back cert τ j₀ (cross τ back a u k)) :
      Good ((setEdgeStep (if back then 23 else 21) (if back then 24 else 22)).toRoutine (port 27))
        t 9 (Result x sd back τ cert j₀ cont) := by
    have stored := ld.keep keep
    cases back <;> simp only [loaded,↓reduceIte,Bool.false_eq_true] at stored
    · exact probe.on_edge (arm.keep keep) run.first entry under reach (by decide) stored.1 stored.2.1 cont
    exact probe.on_edge (arm.keep keep) run.first entry under reach
      (by decide) stored.2.2.1 stored.2.2.2.1 cont
  have uv := (run.first.lt probe.surface).trans_le run.ordered
  have bound := (mark.before probe.surface run.first).trans run.ordered
  have vb := run.last.lt probe.surface
  have tip := (run.corners probe.surface).2.1
  have next (t) (keep : KeepHigh s t) (pass : Below back cert τ j₀ (cross τ back a u k)) :=
    probe.far_runs (more:=Progress back cert τ a P) (arm.keep keep) run (ld.keep keep)
      pass (side.trans (run.ordered.trans vb.le))
      ⟨uv.trans vb,bound.trans_lt vb,.inl ((side.trans run.ordered).trans_lt vb)⟩
      ⟨uv,bound.trans_lt tip,.inl ((side.trans run.ordered).trans_lt tip)⟩
  have eq : nearFee back 9 (farFee back) = Wing.cutFee back + 3 := by
    unfold farFee nearFee Wing.cutFee cutTailFee
    omega
  rw [←eq]
  cases back <;> simp only [loaded,↓reduceIte,Bool.false_eq_true] at ld
  · exact probe.inspect arm run.first run.mem
      (probe.surface.left_crossing run.first run.mem run.left run.firstMark).1
      (by decide) (by decide) ld.1 ld.2.1 ld.2.2.2.2 win next
  exact probe.inspect arm run.first run.mem
    (probe.surface.right_crossing run.first run.mem run.firstMark run.left).1
    (by decide) (by decide) ld.2.2.1 ld.2.2.2.1 ld.2.2.2.2 win next

theorem Probe.load (probe : Probe x sd f τ cert j₀ back) (arm : Armed f j₀ s)
    (run : Run x sd back τ f k a u v b) (own : s.reg (port 25) = .ptr k.addr)
    {op : Machine} {n : ℕ} {R : State → Prop}
    (go : ∀ t, Armed f j₀ t → loaded back t a u v b k → Good op t n R) :
    Good (.seq (port 27) (loadCutStep.toRoutine (port 27)) op) s (14+n) R := by
  have first : ∃ t, (loadCutStep.toRoutine (port 27)).Runs s t 13 s.size ∧
      t.heap = s.heap ∧ saved t = saved s ∧ RayRegs t j₀ ∧ loaded back t a u v b k := by
    have lane := probe.surface.lane
    cases back
    · obtain ⟨t,read,hp,sv,pa,pu,pv,pb,keep⟩ := loadCut_runs own lane.pin run.first run.last
        (lane.cache _ run.first.mem.1) (lane.cache _ run.last.mem.2) run.row arm.sub
      refine ⟨t,read,hp,sv,⟨?_,?_,?_,?_⟩,?_⟩
      · exact (keep 16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans arm.regs.1
      · exact (keep 17 (by decide) (by decide) (by decide) (by decide) (by decide)).trans arm.regs.2.1
      · exact (keep 18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans arm.regs.2.2.1
      · exact (keep 31 (by decide) (by decide) (by decide) (by decide) (by decide)).trans arm.regs.2.2.2
      exact ⟨pa,pu,pv,pb,(keep 25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans own⟩
    obtain ⟨t,read,hp,sv,pb,pv,pu,pa,keep⟩ := loadCut_runs own lane.pin run.last run.first
      (lane.cache _ run.last.mem.2) (lane.cache _ run.first.mem.1) run.row arm.sub
    refine ⟨t,read,hp,sv,⟨?_,?_,?_,?_⟩,?_⟩
    · exact (keep 16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans arm.regs.1
    · exact (keep 17 (by decide) (by decide) (by decide) (by decide) (by decide)).trans arm.regs.2.1
    · exact (keep 18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans arm.regs.2.2.1
    · exact (keep 31 (by decide) (by decide) (by decide) (by decide) (by decide)).trans arm.regs.2.2.2
    exact ⟨pb,pv,pu,pa,(keep 25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans own⟩
  obtain ⟨t,read,hp,sv,rr,ld⟩ := first
  obtain ⟨q,run',hp',sv',result⟩ := go t ⟨rr,by rw [hp];exact arm.sub⟩ ld
  exact ⟨q,(Routine.seq_runs (port 27) read run').mono (by omega) (by simp [Store.size,hp]),
    hp'.trans hp,sv'.trans sv,result⟩

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
