module

public import DCH.Opaque.Interface
public import DCH.Opaque.Transfer

/-! Lifting the local block proofs to a single finite hull program, including
its entry and return code. Every primitive step has a bounded simulation
regardless of the physical names chosen during its execution. -/

@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine

theorem Finish.WP.mono {R F L : Type} {s : Mem R F} {e : Finish R L}
    {stop stop' : Prop} {next next' : L → Prop}
    (h : e.WP stop next s) (hs : stop → stop') (hn : ∀ j, next j → next' j) :
    e.WP stop' next' s := by
  cases e with
  | halt => exact hs h
  | jump j => exact hn j h
  | eq x y i j =>
    simp only [Finish.WP] at h ⊢
    split at h <;> rename_i eq <;> simp only [eq, ite_true, ite_false] <;> exact hn _ h
  | lt x y i j =>
    obtain ⟨a, b, ha, hb, hp⟩ := h
    refine ⟨a, b, ha, hb, ?_⟩
    by_cases less : a < b
    · rw [ite_eq_left less] at hp ⊢; exact hn i hp
    · rw [ite_eq_right less] at hp ⊢; exact hn j hp

namespace Interpreter

local instance {R : Type} : Nonempty (Reg R) := ⟨.io 0⟩

variable {P : HullProgram} (I : Interpreter P)

def physical : HullProgram where
  machine := I.prog.machine
  entry := I.prog.entry none
  port := ⟨fun i => I.prog.port (.io i), fun _ _ h => Reg.io.inj (I.prog.port.injective h)⟩

/-- At a call boundary the next call discards the previous program counter.
Only scalar results in the virtual ports need to be copied out. -/
def related (s : P.machine.State) (u : I.physical.machine.State) : Prop :=
  (∃ p, I.rep s p ∧ {u with pc := I.physical.entry} = I.prog.state none p) ∧
    ∀ i x, s.reg (P.port i) = .scalar x → u.reg (I.physical.port i) = .scalar x

theorem initial : I.related P.empty I.physical.empty := by
  refine ⟨⟨_, I.init, (I.prog.state_empty none).symm⟩, ?_⟩
  intro i x h
  cases h

theorem output {s u a} (h : I.related s u) (out : P.returns s a) : I.physical.returns u a := by
  refine ⟨h.2 _ _ out.1, fun i hi => ?_⟩
  exact ⟨h.2 _ _ (out.2 i hi).1, h.2 _ _ (out.2 i hi).2⟩

theorem supply_state {p : Memory P} {u : I.physical.machine.State}
    (h : {u with pc := I.physical.entry} = I.prog.state none p) (op : HullOp) :
    I.physical.start u op = I.prog.state none (supply P p op) := by
  unfold supply
  rw [Program.state_put, Program.state_put, Program.state_put, ← h]
  rfl

def factor : ℕ := P.machine.registers + (P.machine.fields + 1) + 2 * I.prog.cost

theorem room {s p} (h : I.rep s p) {limit : ℕ} (le : s.heap.keys.card ≤ limit) :
    p.heap.keys.card + I.prog.cost ≤ I.factor * (1 + limit) := by
  have size := I.bound h
  have scaled := Nat.mul_le_mul (show P.machine.fields + 1 ≤ I.factor by unfold factor; omega) le
  rw [Nat.mul_add, Nat.mul_one]
  unfold factor at *
  omega

private theorem sim_exec {s t : P.machine.State} {ops states} {p : Memory P} {limit : ℕ}
    (run : P.machine.transitions.Execution s ops t states) (stop : P.machine.code t.pc = .halt)
    (space : ∀ x ∈ states, x.heap.keys.card ≤ limit) (rep : I.rep s p) :
    I.prog.machine.Must (I.related t) (I.factor * (1 + limit))
      (I.prog.cost * (1 + ops.length)) (I.prog.state (some s.pc) p) := by
  induction run generalizing p with
  | refl s =>
    rw [List.length_nil, Nat.add_zero, Nat.mul_one, ← Nat.zero_add I.prog.cost]
    refine I.prog.sound (I.room rep (space s List.mem_cons_self)) ?_
    refine (I.halt rep stop).mono fun q h => h.mono ?_ (fun _ => False.elim)
    rintro ⟨hq, reg⟩
    refine ⟨⟨q, hq, (I.prog.state_pc none q).symm⟩, ?_⟩
    intro i x hx
    exact (I.prog.final_reg (some s.pc) q (.io i)).trans (reg i x hx)
  | @stepL s u t pc ops states link _ ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.mul_add I.prog.cost, Nat.mul_one]
    refine I.prog.sound (I.room rep (space s List.mem_cons_self)) ?_
    refine (I.step rep link.2).mono fun q h => h.mono False.elim ?_
    rintro _ ⟨rfl, hq⟩
    exact ih stop (fun x hx => space x (.tail s hx)) hq

private theorem peak_all (xs : List P.machine.State) (acc : ℕ) :
    let m := xs.foldl (fun a x => max a x.heap.keys.card) acc
    acc ≤ m ∧ ∀ x ∈ xs, x.heap.keys.card ≤ m := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := ih (max acc x.heap.keys.card)
    refine ⟨(le_max_left ..).trans head, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | ys
    · exact (le_max_right ..).trans head
    · exact tail y ys

private theorem start_mem {s t : P.machine.State} {ops states}
    (run : P.machine.transitions.Execution s ops t states) : s ∈ states := by
  cases run <;> exact List.mem_cons_self

theorem run {s t u} (h : I.related s u) (op : HullOp) (c : P.machine.Call (P.start s op) t) :
    I.physical.machine.Must (I.related t) (I.factor * (1 + c.space))
      (I.factor * (1 + c.time)) (I.physical.start u op) := by
  obtain ⟨⟨p, rep, shape⟩, _⟩ := h
  rw [I.supply_state shape op]
  have space : ∀ x ∈ c.states, x.heap.keys.card ≤ c.space := (peak_all c.states 0).2
  have before : s.heap.keys.card ≤ c.space := space (P.start s op) (start_mem c.exec)
  have enter : (supply P p op).heap.keys.card + I.prog.cost ≤ I.factor * (1 + c.space) :=
    I.room rep before
  have time : I.prog.cost * (1 + c.time) + I.prog.cost ≤ I.factor * (1 + c.time) := by
    have scaled := Nat.mul_le_mul_right c.time (show I.prog.cost ≤ I.factor by unfold factor; omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
    unfold factor at *
    omega
  refine Must.mono (I.prog.sound enter ?_) time
  refine (I.enter rep op).mono fun q hq => hq.mono False.elim ?_
  rintro _ ⟨rfl, rep'⟩
  exact I.sim_exec c.exec c.halted space rep'

include I in
/-- Compile the interpreter once, independently of the operations and of
all choices the physical allocator will make. -/
theorem simulation : ∃ Q K, Nonempty (HullProgram.Simulation P Q K) :=
  ⟨I.physical, I.factor, ⟨⟨I.related, I.initial, I.output, I.run⟩⟩⟩

end Interpreter
end DCH.Opaque
