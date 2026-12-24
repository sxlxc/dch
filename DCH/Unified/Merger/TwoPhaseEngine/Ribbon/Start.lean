module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Gap
import Mathlib.Tactic

/-! Use the enclosing pair to initialize the ray, including an origin on the shared edge of two runs. -/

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

def beginAt (back : Bool) : Machine :=
  let i := if back then 20 else 19
  .seq (port 27) ((Step.read (port i) 7 (port 25)).toRoutine (port 27))
    (ifEq (port 25) (port 31)
      (.seq (port 27) ((Step.copy (port i) (port 19)).toRoutine (port 27)) (step back))
      (.seq (port 27) (loadCutStep.toRoutine (port 27)) (far back)))

theorem Probe.begin_runs (probe : Probe x sd f τ cert j₀ back) (arm : Armed f j₀ s)
    (init : Start x sd back τ cert.origin m n)
    (ptr : s.reg (port (if back then 20 else 19)) = .ptr m.addr) :
    Good (beginAt back) s (Wing.startFee back)
      (Result x sd back τ cert j₀ (Advance x sd back τ cert j₀ (fun _ _ => True))) := by
  let i : Fin 32 := if back then 20 else 19
  have ne : i.val ≠ 25 := by cases back <;> decide
  obtain ⟨row,rd,key⟩ := probe.surface.read init.near init.read
  let y := s.put (port 25) (JoinDelete.optPtr m.shortcut)
  have load : ((Step.read (port i) 7 (port 25)).toRoutine (port 27)).Runs s y 1 s.size :=
    (Step.sound _ _ (by simp [i,Step.exec,ptr,arm.sub _ _ rd,key,y])).1
  have keep : saved y = saved s := by funext z;simp [y,Store.put,Fusion.reg_saved,apart]
  have ry : Armed f j₀ y := by
    refine ⟨⟨?_,?_,?_,?_⟩,arm.sub⟩
    all_goals simp (disch := apply Fusion.ports;decide)
      [y,Store.put,arm.regs.1,arm.regs.2.1,arm.regs.2.2.1,arm.regs.2.2.2]
  have own : y.reg (port 25) = JoinDelete.optPtr m.shortcut := by simp [y,Store.put]
  cases eq : m.shortcut with
  | none =>
    have yes : y.reg (port 25) = y.reg (port 31) := by rw [own,eq,ry.regs.2.2.2];rfl
    let z := y.put (port 19) (.ptr m.addr)
    have copy : ((Step.copy (port i) (port 19)).toRoutine (port 27)).Runs y z 1 y.size := by
      have hi : y.reg (port i) = .ptr m.addr := by
        exact (Function.update_of_ne (Fusion.ports (Fin.ne_of_val_ne ne)) _ _).trans ptr
      exact (Step.sound _ _ (by simp [Step.exec,hi,z])).1
    have rz : Armed f j₀ z := by
      refine ⟨⟨?_,?_,?_,?_⟩,ry.sub⟩
      all_goals simp (disch := apply Fusion.ports;decide)
        [z,Store.put,ry.regs.1,ry.regs.2.1,ry.regs.2.2.1,ry.regs.2.2.2]
    have adj : Pair (x.lane sd) back m n := init.link.resolve_right
      (fun ⟨_,mark,_⟩ => by rw [eq] at mark;contradiction)
    have mark : Mark x sd back τ m (m.eval τ) := .clear init.near eq
    have low := probe.below_start (mark.vertex probe.surface).1 init.le
    obtain ⟨t,go,hp,sv,rr,result⟩ := probe.step_runs rz (by simp [z,Store.put]) mark low
      (.inr ⟨_,adj,init.ge⟩)
    have branch := Routine.seq_runs (port 27) copy go
    refine ⟨t,(Routine.seq_runs (port 27) load (ifEq_true yes branch)).mono
      (by unfold Wing.startFee Wing.stepFee;omega) (by simp [z,y,Store.size,Store.put]),
      hp,sv.trans ?_,rr,?_⟩
    · exact Eq.trans (by funext w;simp [z,Store.put,Fusion.reg_saved,apart]) keep
    rcases result with hit|⟨u,Q,loop,state,_⟩
    · exact .inl hit
    exact .inr ⟨_,_,loop,state,trivial⟩
  | some key =>
    obtain ⟨k,mk,rfl⟩ := probe.surface.lane.pin.owner _ init.near _ eq
    obtain ⟨a,u,v,b,run⟩ := probe.surface.run back mk
    obtain ⟨before,after_⟩ := init.bound probe.surface eq run
    have low : Below back cert τ j₀ (cross τ back a u k) := fun side =>
      (before.not_ge side).elim
    have no : y.reg (port 25) ≠ y.reg (port 31) := by
      rw [own,eq,ry.regs.2.2.2];simp [JoinDelete.optPtr]
    obtain ⟨t,go,hp,sv,result⟩ := probe.load ry run (by rw [own,eq];rfl)
      (fun _ az ld => probe.far_runs (more:=fun _ _ => True) az run ld low after_ trivial trivial)
    exact ⟨t,(Routine.seq_runs (port 27) load (ifEq_false no go)).mono
      (by unfold Wing.startFee Wing.cutFee farFee nearFee cutTailFee;omega)
      (by simp [y,Store.size,Store.put]),hp,sv.trans keep,result⟩

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
