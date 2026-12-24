module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Run
import Mathlib.Tactic

/-! At a covered guard, leave the physical cursor on the last marked point. The next scan begins on the exposed interval between the two cuts. -/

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

def loaded (back : Bool) (s : State) (a u v b : Loc) (k : Cut) :=
  if back then CutLoaded s b v u a k else CutLoaded s a u v b k

theorem loaded.keep (l : loaded back s a u v b k) (keep : KeepHigh s t) :
    loaded back t a u v b k := by
  cases back
  · exact CutLoaded.keep l keep
  exact CutLoaded.keep l keep

def shoulder (back : Bool) : Machine :=
  if back then tail 21 22 21 22 else tail 23 24 24 23

variable {more : Loc → Point → Prop}

theorem Probe.shoulder_runs (probe : Probe x sd f τ cert j₀ back) (arm : Armed f j₀ s)
    (run : Run x sd back τ f k a u v b) (ld : loaded back s a u v b k)
    (under : Below back cert τ j₀ (cross τ back v b k))
    (side : axis back cert.origin.1 ≤ col τ back b)
    (raw : more b (b.eval τ)) (tip : more v (cross τ back v b k)) :
    Good (shoulder back) s (cutTailFee+3)
      (Result x sd back τ cert j₀ (Advance x sd back τ cert j₀ more)) := by
  have first (cl : b.shortcut = none) (t : State) (lp : LoopRegs t b)
      (low : Below back cert τ j₀ (b.eval τ)) :
      Advance x sd back τ cert j₀ more t :=
    ⟨_,_,lp,⟨.clear run.last.mem.2 cl,low,.inl side⟩,raw⟩
  have last (cl : b.shortcut ≠ none) (t : State) (lp : LoopRegs t v) :
      Advance x sd back τ cert j₀ more t :=
    ⟨_,_,lp,⟨.between run.last run.mem run.lastMark run.right cl,under,.inr ⟨_,run.last,by simp [run.lastMark],side⟩⟩,tip⟩
  have edge := run.exit probe.surface
  cases back <;> simp only [loaded,↓reduceIte,Bool.false_eq_true] at ld
  · exact probe.tail_runs arm run.last run.last.mem.2 edge under side
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ld.2.2.1 ld.2.2.2.1 ld.2.2.2.1 ld.2.2.1 first last
  exact probe.tail_runs arm run.last run.last.mem.2 edge under side
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ld.1 ld.2.1 ld.1 ld.2.1 first last

def far (back : Bool) : Machine :=
  testCutNear (if back then 21 else 23) (if back then 22 else 24) back
    (setCutStep.toRoutine (port 27)) (shoulder back)

def farFee (back : Bool) := nearFee back 9 (cutTailFee + 3)

theorem Probe.far_runs (probe : Probe x sd f τ cert j₀ back) (arm : Armed f j₀ s)
    (run : Run x sd back τ f k a u v b) (ld : loaded back s a u v b k)
    (under : Below back cert τ j₀ (cross τ back a u k))
    (side : axis back cert.origin.1 ≤ col τ back b)
    (raw : more b (b.eval τ)) (tip : more v (cross τ back v b k)) :
    Good (far back) s (farFee back)
      (Result x sd back τ cert j₀ (Advance x sd back τ cert j₀ more)) := by
  have win (t) (keep : KeepHigh s t) (reach : Reach back cert τ j₀ (cross τ back v b k)) :=
    probe.on_cut (arm.keep keep) run.mem (run.corners probe.surface).2.2.2 under reach
      (show t.reg (port 25) = .ptr k.addr from by
        have stored := ld.keep keep
        cases back <;> simp only [loaded,↓reduceIte,Bool.false_eq_true] at stored <;>
          exact stored.2.2.2.2) (Advance x sd back τ cert j₀ more)
  have next (t) (keep : KeepHigh s t) (pass : Below back cert τ j₀ (cross τ back v b k)) :=
    probe.shoulder_runs (arm.keep keep) run (ld.keep keep) pass side raw tip
  cases back <;> simp only [loaded,↓reduceIte,Bool.false_eq_true] at ld
  · exact probe.inspect arm run.last run.mem
      (probe.surface.right_crossing run.last run.mem run.lastMark run.right).1
      (by decide) (by decide) ld.2.2.1 ld.2.2.2.1 ld.2.2.2.2 win next
  exact probe.inspect arm run.last run.mem
    (probe.surface.left_crossing run.last run.mem run.right run.lastMark).1
    (by decide) (by decide) ld.1 ld.2.1 ld.2.2.2.2 win next

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
