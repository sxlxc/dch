module

public import DCH.Lower.Amortized
public import DCH.Hull

/-! Transport correctness and logarithmic trace costs through a simulation of
the insertion and extreme-point entry points of a physical hull program. -/

@[expose] public section

namespace DCH.RealRAM

/-- A successful RAM call determines the return bit, final registers and cost. -/
theorem Call.unique {C : Type} {p : Program C} {s t u b b' c d}
    (one : Call p s b t c) (two : Call p s b' u d) : b = b' ∧ t = u ∧ c = d := by
  induction one generalizing b' u d with
  | halt h =>
    cases two with
    | halt h' => exact ⟨Command.halt.inj (h.symm.trans h'),rfl,rfl⟩
    | next h' _ => simp [step,h] at h'
  | next h _ ih =>
    cases two with
    | halt h' => simp [step,h'] at h
    | next h' rest =>
      obtain rfl := Sum.inr.inj (Option.some.inj (h.symm.trans h'))
      obtain ⟨rfl,rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl,rfl⟩

end DCH.RealRAM

namespace DCH.Lower

open RealRAM

/-- Each returning pointer call can be simulated starting from any matching
RAM configuration, including the cost of moving arguments and results. -/
structure Simulation (P : HullProgram) {C : Type} (Q : ExtremeProgram C) where
  Matches : P.machine.State → Config C → Prop
  init : Matches P.empty Q.empty
  run : ∀ {s x} (op : ExtremeOp) {t} (call : P.machine.Call (P.start s op.hullOp) t)
    (a : Answer), Matches s x → P.returns t a →
    (if op.query then (a = .empty ∨ ∃ p, a = .extreme p) else a = .done) →
    ∃ b y c, Call Q.code (Q.start x op) b y c ∧ Matches t y ∧ c ≤ 2 * call.time + 10 ∧
      a = (if op.query then (if b then .extreme (Q.result y) else .empty) else .done)

namespace Simulation

variable {P : HullProgram} {C : Type} {Q : ExtremeProgram C}
  {rep : P.machine.State → Finset Point → Prop} {K : ℕ}

private theorem matched (sim : Simulation P Q) (spec : P.Spec rep K) {s x S}
    (op : ExtremeOp) (rel : sim.Matches s x) (ok : rep s S) (legal : op.hullOp.legal S) :
    ∃ t, ∃ call : P.machine.Call (P.start s op.hullOp) t, ∃ b y c,
      Call Q.code (Q.start x op) b y c ∧ sim.Matches t y ∧ c ≤ 2 * call.time + 10 ∧
      rep t (op.hullOp.apply S) ∧ ValidAnswer S op.hullOp
        (if op.query then (if b then .extreme (Q.result y) else .empty) else .done) := by
  obtain ⟨t,⟨call⟩⟩ := spec.total _ _ _ ok legal
  obtain ⟨next,⟨a,returned,valid⟩,_⟩ := spec.correct _ _ _ _ ok legal call
  have shape : if op.query then (a = .empty ∨ ∃ p, a = .extreme p) else a = .done := by
    cases h : op.query <;> cases a <;> simp [ExtremeOp.hullOp,h,ValidAnswer] at valid ⊢
  obtain ⟨b,y,c,run,rel',bound,rfl⟩ := sim.run op call a rel returned shape
  exact ⟨t,call,b,y,c,run,rel',bound,next,valid⟩

/-- Recover a pointer execution for the given RAM execution. Each charge is
at least one, so its ten units of overhead fit in ten times the trace budget. -/
private theorem batch (sim : Simulation P Q) (spec : P.Spec rep K)
    {s x S ops ans z cost} (rel : sim.Matches s x) (ok : rep s S)
    (legal : ExtremeOp.legalTrace S ops) (runs : ExtremeBatch Q x ops ans z cost) :
    ∃ labels final states, CostedTrace P.operations (s,S) labels final states ∧
      cost ≤ 2 * traceTime labels + 10 * traceBudget (fun k _ => logBudget k.2.card) states labels ∧
      (traceBudget (fun k _ => logBudget k.2.card) states labels : ℝ) =
        ExtremeOp.traceCharge (fun n => ↑(logBudget n)) (fun n => ↑(logBudget n)) S ops := by
  induction runs generalizing s S with
  | nil => exact ⟨[],_,_,.refl _,by simp [traceTime,traceBudget],by simp [traceBudget,ExtremeOp.traceCharge]⟩
  | @cons x y z op ops b ans c d first _ ih =>
    obtain ⟨leg,rest⟩ := legal
    obtain ⟨t,call,_,_,_,run,rel',bound,next,_⟩ := sim.matched spec op rel ok leg
    obtain ⟨rfl,rfl,rfl⟩ := run.unique first
    obtain ⟨labels,final,states,trace,pay,charge⟩ := ih rel' next rest
    refine ⟨(op.hullOp,call.time) :: labels,final,(s,S) :: states,
      .stepL ⟨leg,rfl,call,rfl⟩ trace,?_,?_⟩
    · have pos : 1 ≤ logBudget S.card := Nat.le_add_right 1 _
      change _ + d ≤ 2 * (call.time + traceTime labels) + 10 * (logBudget S.card + _)
      omega
    · simp [traceBudget,ExtremeOp.traceCharge,charge]

/-- Simulating the physical program gives a correct RAM implementation
with a uniform logarithmic budget on every legal insertion/query trace. -/
theorem transfer (sim : Simulation P Q) (spec : P.Spec rep K) :
    ∃ rep', ExtremeSpec Q rep' ∧
      ExtremeAmortizedBound Q (fun n => ↑(logBudget n)) (fun n => ↑(logBudget n)) := by
  refine ⟨fun x S => ∃ s, sim.Matches s x ∧ rep s S,⟨⟨_,sim.init,spec.init⟩,?_,?_⟩,?_⟩
  · rintro x S op ⟨s,rel,ok⟩ legal
    obtain ⟨_,_,b,y,c,run,_⟩ := sim.matched spec op rel ok legal
    exact ⟨b,y,c,run⟩
  · rintro x S op ⟨s,rel,ok⟩ legal b y c actual
    obtain ⟨t,_,_,_,_,run,rel',_,next,valid⟩ := sim.matched spec op rel ok legal
    obtain ⟨rfl,rfl,rfl⟩ := run.unique actual
    exact ⟨⟨t,rel',next⟩,valid⟩
  · obtain ⟨startup,factor,budget⟩ := spec.amortized
    refine ⟨2 * startup,2 * factor + 10,by positivity,by linarith [Nat.cast_nonneg factor (α := ℝ)],?_⟩
    intro ops legal ans z cost runs
    obtain ⟨labels,final,states,trace,pay,charge⟩ := sim.batch spec sim.init spec.init legal runs
    rw [← charge]
    have total := budget labels final states trace
    have bound : cost ≤ 2 * startup + (2 * factor + 10) *
        traceBudget (fun k _ => logBudget k.2.card) states labels := by
      rw [Nat.add_mul,Nat.mul_assoc]
      omega
    exact_mod_cast bound

end Simulation
end DCH.Lower
