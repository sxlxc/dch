module

public import DCH.Hull
public import DCH.Opaque.Model

/-! The public hull specification with arbitrary fresh allocation. A bounded
simulation of calls also simulates mixed traces. For the update bound we only
charge the simulation overhead on insertions and deletions. -/

@[expose] public section
noncomputable section
namespace DCH

namespace HullProgram

def opaqueOperations (P : HullProgram) : Cslib.LTS (P.machine.State × Finset Point) (HullOp × ℕ) :=
  ⟨fun (s,S) (op,cost) (t,T) =>
    op.legal S ∧ T = op.apply S ∧ ∃ call : P.machine.OpaqueCall (P.start s op) t, cost = call.time⟩

/-- Totality includes every choice of fresh addresses, even choices made after
observing earlier steps. Correctness and costs hold for all resulting calls. -/
structure OpaqueSpec (P : HullProgram) (rep : P.machine.State → Finset Point → Prop)
    (C : ℕ) : Prop where
  init : rep P.empty ∅
  total : ∀ s S (op : HullOp), rep s S → op.legal S →
    ∃ time, P.machine.Must (fun _ => True) (C * (1 + S.card)) time (P.start s op)
  correct : ∀ s S (op : HullOp) t, rep s S → op.legal S → ∀ call : P.machine.OpaqueCall (P.start s op) t,
    rep t (op.apply S) ∧ (∃ a, P.returns t a ∧ ValidAnswer S op a) ∧
      call.space ≤ C * (1 + S.card) ∧ (IsQuery op → call.time ≤ C * logBudget S.card)
  amortized : AmortizedBound P.opaqueOperations (P.empty, ∅) (fun s _ => logBudget s.2.card)
  amortizedUpdates : ∃ startup factor : ℕ, ∀ labels t states,
    CostedTrace P.opaqueOperations (P.empty, ∅) labels t states →
      updateTime labels ≤ startup + factor *
        traceBudget (fun s op => updateCharge op (logBudget s.2.card)) states labels

/-- A legal operation can be appended to any history, even if the allocator
uses that history to select the next address. -/
theorem OpaqueSpec.run {P : HullProgram} {rep C} (spec : P.OpaqueSpec rep C)
    {s S op} (h : rep s S) (legal : HullOp.legal op S)
    (choose : P.machine.Allocator) (past : List P.machine.State) :
    ∃ t, ∃ call : P.machine.OpaqueCall (P.start s op) t,
      PointerMachine.Follows choose past call.states ∧ rep t (op.apply S) ∧
      (∃ a, P.returns t a ∧ ValidAnswer S op a) ∧ call.space ≤ C * (1 + S.card) ∧
      (IsQuery op → call.time ≤ C * logBudget S.card) := by
  obtain ⟨_,must⟩ := spec.total s S op h legal
  obtain ⟨t,call,follow,_⟩ := must.realize choose past
  exact ⟨t,call,follow,spec.correct s S op t h legal call⟩

def OpaqueExistsWithBounds : Prop :=
  ∃ (P : HullProgram) (rep : P.machine.State → Finset Point → Prop) (C : ℕ), P.OpaqueSpec rep C

/-- A fixed physical program Q implements the virtual program P. The same
constant bounds both overheads, uniformly over virtual and physical states. -/
structure Simulation (P Q : HullProgram) (K : ℕ) where
  rel : P.machine.State → Q.machine.State → Prop
  empty : rel P.empty Q.empty
  returns : ∀ {s t a}, rel s t → P.returns s a → Q.returns t a
  run : ∀ {s t u}, rel s u → ∀ (op : HullOp) (c : P.machine.Call (P.start s op) t),
    Q.machine.Must (rel t) (K * (1 + c.space)) (K * (1 + c.time)) (Q.start u op)

private theorem scale {cost n C : ℕ} (K : ℕ) (h : cost ≤ C * n) (pos : 1 ≤ n) :
    K * (1 + cost) ≤ K * (1 + C) * n := by
  rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add pos h)

private theorem overhead {cost time n K : ℕ} (h : cost ≤ K * (1 + time)) (op : HullOp) :
    cost ≤ K * (logBudget n + time) ∧
      updateCharge op cost ≤ K * (updateCharge op (logBudget n) + updateCharge op time) := by
  have total : cost ≤ K * (logBudget n + time) := h.trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.le_add_right ..) _))
  exact ⟨total, by cases op <;> first | exact total | exact Nat.zero_le _⟩

variable {P Q : HullProgram} {K : ℕ} {rep : P.machine.State → Finset Point → Prop} {C : ℕ}

private theorem Simulation.trace (sim : Simulation P Q K) (h : P.Spec rep C)
    {x y : Q.machine.State × Finset Point} {ops states}
    (e : CostedTrace Q.opaqueOperations x ops y states)
    {s : P.machine.State} (old : rep s x.2) (related : sim.rel s x.1) :
    ∃ labels z path, CostedTrace P.operations (s, x.2) labels z path ∧
      traceBudget (fun k _ => logBudget k.2.card) path labels =
        traceBudget (fun k _ => logBudget k.2.card) states ops ∧
      traceBudget (fun k op => updateCharge op (logBudget k.2.card)) path labels =
        traceBudget (fun k op => updateCharge op (logBudget k.2.card)) states ops ∧
      traceTime ops ≤ K * (traceBudget (fun k _ => logBudget k.2.card) states ops + traceTime labels) ∧
      updateTime ops ≤ K * (traceBudget (fun k op => updateCharge op (logBudget k.2.card)) states ops +
        updateTime labels) := by
  induction e generalizing s with
  | refl =>
    exact ⟨_, _, _, .refl _, rfl, rfl, Nat.zero_le _, Nat.zero_le _⟩
  | @stepL x y z label rest states link _ ih =>
    obtain ⟨op, cost⟩ := label
    obtain ⟨legal, next, call, rfl⟩ := link
    obtain ⟨t, ⟨c⟩⟩ := h.total s x.2 op old legal
    have after : rep t y.2 := by rw [next]; exact (h.correct s x.2 op t old legal c).1
    obtain ⟨rel, time, _⟩ := (sim.run related op c).check call
    obtain ⟨labels, end_, path, run, allEq, updEq, total, updates⟩ := ih after rel
    have tr : P.operations.Tr (s, x.2) (op, c.time) (t, y.2) := ⟨legal, next, c, rfl⟩
    refine ⟨_, _, _, .stepL tr run, ?_, ?_, ?_, ?_⟩
    · exact congrArg (logBudget x.2.card + ·) allEq
    · exact congrArg (updateCharge op (logBudget x.2.card) + ·) updEq
    · have bound := (overhead (n := x.2.card) time op).1
      simp only [traceTime, List.map_cons, List.sum_cons, traceBudget, Nat.mul_add] at bound total ⊢
      omega
    · have bound := (overhead (n := x.2.card) time op).2
      simp only [updateTime, List.map_cons, List.sum_cons, traceBudget, Nat.mul_add] at bound updates ⊢
      omega

private theorem transport_cost {v t budget K startup factor : ℕ}
    (cost : t ≤ K * (budget + v)) (bound : v ≤ startup + factor * budget) :
    t ≤ K * startup + K * (1 + factor) * budget := by
  rw [Nat.mul_assoc, ← Nat.mul_add, Nat.add_mul, Nat.one_mul]
  exact cost.trans (Nat.mul_le_mul_left _ (by omega))

theorem transfer (sim : Simulation P Q K) (h : P.Spec rep C) : OpaqueExistsWithBounds := by
  let physical := fun (u : Q.machine.State) S => ∃ s, rep s S ∧ sim.rel s u
  refine ⟨Q, physical, K * (1 + C), ⟨⟨_, h.init, sim.empty⟩, ?_, ?_, ?_, ?_⟩⟩
  · rintro u S op ⟨s, old, rel⟩ legal
    obtain ⟨t, ⟨c⟩⟩ := h.total s S op old legal
    have space := (h.correct s S op t old legal c).2.2.1
    exact ⟨_, (sim.run rel op c).weaken (fun _ _ => trivial) (scale K space (Nat.le_add_right ..))⟩
  · rintro u S op v ⟨s, old, rel⟩ legal call
    obtain ⟨t, ⟨c⟩⟩ := h.total s S op old legal
    obtain ⟨post, ⟨ans, out, valid⟩, space, query⟩ := h.correct s S op t old legal c
    obtain ⟨next, tm, peak⟩ := (sim.run rel op c).check call
    exact ⟨⟨_, post, next⟩, ⟨ans, sim.returns next out, valid⟩, peak.trans (scale K space (Nat.le_add_right ..)),
      fun is => tm.trans (scale K (query is) (Nat.le_add_right ..))⟩
  · obtain ⟨a, b, pay⟩ := h.amortized
    refine ⟨K * a, K * (1 + b), fun _ _ _ e => ?_⟩
    obtain ⟨_, _, _, run, eq, _, total, _⟩ := sim.trace h e h.init sim.empty
    have bound := pay _ _ _ run
    rw [eq] at bound
    exact transport_cost total bound
  · obtain ⟨a, b, pay⟩ := h.amortizedUpdates
    refine ⟨K * a, K * (1 + b), fun _ _ _ e => ?_⟩
    obtain ⟨_, _, _, run, _, eq, _, updates⟩ := sim.trace h e h.init sim.empty
    have bound := pay _ _ _ run
    rw [eq] at bound
    exact transport_cost updates bound

end HullProgram
end DCH
