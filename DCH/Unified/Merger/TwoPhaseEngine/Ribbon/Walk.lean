module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Meter
import Mathlib.Tactic

/-! A complete ray walk with the same budget as the clear-guard algorithm. -/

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

def walk (back : Bool) := repeatWhileNeq (port 26) (port 31) (port 27) (step back)

def Finished (x : Data) (sd back : Bool) (τ : Params) (cert : PointCertificate S T H)
    (j : ColumnRay.Shot) (t : State) := RayRegs t j ∧ Found x sd back τ cert j t

def fee (back : Bool) (n : ℕ) := (Wing.stepFee back+2)*n+1

theorem stop (done : Finished x sd back τ cert j₀ s) :
    Good (walk back) s (fee back 0) (Finished x sd back τ cert j₀) := by
  have eq : s.reg (port 26) = s.reg (port 31) := by
    obtain ⟨rr,_,_,_,hr,_⟩ := done
    exact hr.1.trans rr.2.2.2.symm
  exact ⟨s,(whileNeq_done eq).mono (by simp [fee]) le_rfl,rfl,rfl,done⟩

theorem follow {n : ℕ} (rr : RayRegs s j₀) (lp : LoopRegs s a)
    (go : (step back).Runs s t (Wing.stepFee back) s.size) (hp : t.heap = s.heap)
    (sv : saved t = saved s)
    (rest : Good (walk back) t (fee back n) R) :
    Good (walk back) s (fee back (n+1)) R := by
  obtain ⟨u,run,hp',sv',q⟩ := rest
  have ne : s.reg (port 26) ≠ s.reg (port 31) := by rw [lp.1,rr.2.2.2];decide
  exact ⟨u,(whileNeq_step ne go run).mono (by simp [fee,Nat.mul_add];omega)
    (by simp [Store.size,hp]),hp'.trans hp,sv'.trans sv,q⟩

theorem Probe.walk_runs (probe : Probe x sd f τ cert j₀ back)
    (arm : Armed f j₀ s) (lp : LoopRegs s a)
    (live : Positioned x sd back τ cert j₀ a P) :
    Good (walk back) s (fee back (rank back cert P+2)) (Finished x sd back τ cert j₀) := by
  generalize eq : rank back cert P = i
  induction i using Nat.strong_induction_on generalizing P a s with
  | h i ih =>
  obtain ⟨t,go,hp,sv,rr,hit⟩ := probe.leap arm lp live
  apply follow arm.regs lp go hp sv
  rcases hit with done|⟨u,Q,cur,next,lt,pos⟩
  · exact (stop ⟨rr,done⟩).mono (by simp [fee]) (fun _ p => p)
  have armed : Armed f j₀ t := ⟨rr,by rw [hp];exact arm.sub⟩
  by_cases interiorQ : InnerSpan (UpperChain T) Q.1
  · have le := (probe.smaller lt pos next interiorQ).trans_eq eq
    exact (ih _ le armed cur next rfl).mono
      (by unfold fee;exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _) (fun _ p => p)
  obtain ⟨z,go',hp',sv',rr',hit'⟩ := probe.leap armed cur next
  rcases hit' with done|⟨w,Z,_,visit,right,_⟩
  · exact (follow rr cur go' hp' sv' (stop ⟨rr',done⟩)).mono
      (by unfold fee;exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _) (fun _ p => p)
  exact (interiorQ (Ribbon.interior (live.1.vertex probe.surface).1
    (visit.1.vertex probe.surface).1 lt right)).elim

def budget (back : Bool) (c : PointCertificate S T H) :=
  (steps back c (axis back c.origin.1)).card

theorem walk_runs (probe : Probe x sd f τ cert j₀ back)
    (sub : CertRefine.Seed.Contains f s.heap)
    (enter : Result x sd back τ cert j₀ (Advance x sd back τ cert j₀ (fun _ _ => True)) s) :
    Good (walk back) s (fee back (budget back cert+2)) (Finished x sd back τ cert j₀) := by
  obtain ⟨rr,ready⟩ := enter
  rcases ready with hit|⟨a,P,cur,live,_⟩
  · exact (stop ⟨rr,hit⟩).mono (by simp [fee]) (fun _ p => p)
  have le : rank back cert P ≤ budget back cert := Finset.card_le_card (steps_mono (le_max_left ..))
  exact (probe.walk_runs ⟨rr,sub⟩ cur live).mono (by
    unfold fee;exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _) (fun _ p => p)

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
