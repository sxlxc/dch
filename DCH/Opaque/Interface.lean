module

public import DCH.Hull
public import DCH.Opaque.Backend
public import DCH.Opaque.Layout

/-! Local proof obligations for interpreting a hull program. -/
@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine

abbrev Memory (P : HullProgram) := Phys (Fin P.machine.registers) (Fin P.machine.fields)
abbrev Body (P : HullProgram) := Code (Fin P.machine.registers) (Fin P.machine.fields)
abbrev PC (P : HullProgram) := Option (Fin P.machine.labels)

def supply (P : HullProgram) (p : Memory P) (op : HullOp) : Memory P :=
  let x := HullProgram.input op
  ((p.put (.io 0) (.scalar x.1)).put (.io 1) (.scalar x.2.1)).put (.io 2) (.scalar x.2.2)

/-- The label none is the input phase. A source halt executes the output block. -/
structure Interpreter (P : HullProgram) where
  prog : Program (Reg (Fin P.machine.registers)) (Field (Fin P.machine.fields)) (PC P)
  rep : P.machine.State → Memory P → Prop
  init : rep P.empty ⟨fun _ => .nil, ∅⟩
  bound : ∀ {s p}, rep s p → p.heap.keys.card ≤
    P.machine.registers + (P.machine.fields + 1) * s.heap.keys.card
  enter : ∀ {s p}, rep s p → ∀ op, (prog.body none).WP (supply P p op)
    (fun q => (prog.exit none).WP False (fun j => j = some P.entry ∧ rep (P.start s op) q) q)
  step : ∀ {s p t}, rep s p → P.machine.step s = some t →
    (prog.body (some s.pc)).WP p (fun q => (prog.exit (some s.pc)).WP False
      (fun j => j = some t.pc ∧ rep t q) q)
  halt : ∀ {s p}, rep s p → P.machine.code s.pc = .halt →
    (prog.body (some s.pc)).WP p (fun q => (prog.exit (some s.pc)).WP
      (rep s q ∧ ∀ i x, s.reg (P.port i) = .scalar x → q.reg (.io i) = .scalar x)
      (fun _ => False) q)

end DCH.Opaque
