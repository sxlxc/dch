module

public import DCH.Opaque.Instructions
public import DCH.Opaque.Ports
public import DCH.Opaque.Simulate

/-! Compile any virtual hull program once. In particular, a comparison
of two pointers becomes a comparison of their slot pointers. This works
even for a virtual address that was released and later allocated again. -/

@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine HeapFrame

abbrev Inst (P : HullProgram) :=
  Instruction (Fin P.machine.registers) (Fin P.machine.fields) (Fin P.machine.labels)

def body (P : HullProgram) : Inst P → Body P
  | .halt => leave P
  | .clear d _ => .seq (.clear (.tmp 13)) (.seq (.clear (.tmp 14)) (assign d))
  | .constant v d _ => .seq (.const v (.tmp 13)) (.seq (.clear (.tmp 14)) (assign d))
  | .copy x d _ => move x (assign d)
  | .arithmetic op x y d _ => compute op x y d
  | .equal .. | .less .. => .skip
  | .alloc d _ => allocate d
  | .release r _ => retire r
  | .read r f d _ => load r f d
  | .write r f x _ => move x (store r f)

def exit (P : HullProgram) : Inst P → Finish (Reg (Fin P.machine.registers)) (PC P)
  | .halt => .halt
  | .equal x y i j => .eq (.val x) (.val y) (some i) (some j)
  | .less x y i j => .lt (.val x) (.val y) (some i) (some j)
  | .clear _ k | .constant _ _ k | .copy _ _ k | .arithmetic _ _ _ _ k
  | .alloc _ k | .release _ k | .read _ _ _ k | .write _ _ _ k => .jump (some k)

def program (P : HullProgram) :
    Program (Reg (Fin P.machine.registers)) (Field (Fin P.machine.fields)) (PC P) where
  body
    | none => enter P
    | some i => body P (P.machine.code i)
  exit
    | none => .jump (some P.entry)
    | some i => exit P (P.machine.code i)

variable {P : HullProgram} {s t : P.machine.State} {p : Memory P}

theorem relation.step (h : relation P s p) (st : P.machine.step s = some t) :
    ((program P).body (some s.pc)).WP p (fun q => ((program P).exit (some s.pc)).WP False
      (fun j => j = some t.pc ∧ relation P t q) q) := by
  obtain ⟨e,v⟩ := h
  change (body P (P.machine.code s.pc)).WP p (fun q => (exit P (P.machine.code s.pc)).WP False
    (fun j => j = some t.pc ∧ relation P t q) q)
  have reg (x) : p.reg (.val x) = word e (s.reg x) := v.contents.val x
  cases op : P.machine.code s.pc with
  | halt => simp [PointerMachine.step,op] at st
  | clear d k =>
    simp [PointerMachine.step,op] at st; subst t
    exact (v.staged d .nil (by simp)).mono fun _ next => ⟨rfl,e,next⟩
  | constant r d k =>
    simp [PointerMachine.step,op] at st; subst t
    exact (v.staged d (.scalar r) (by simp)).mono fun _ next => ⟨rfl,e,next⟩
  | copy x d k =>
    simp [PointerMachine.step,op] at st; subst t
    apply v.move
    exact (v.staged d _ (reg_support _ x)).mono fun _ next => ⟨rfl,e,next⟩
  | arithmetic ar x y d k =>
    cases hx : s.reg x <;> cases hy : s.reg y <;> simp [PointerMachine.step,op,hx,hy] at st
    subst t
    exact (v.compute ar hx hy d).mono fun _ next => ⟨rfl,e,next⟩
  | equal x y i j =>
    simp [PointerMachine.step,op] at st; subst t
    simp only [body,Block.WP,exit,Finish.WP,reg,(word_inj e).eq_iff]
    split <;> exact ⟨rfl,e,v⟩
  | less x y i j =>
    cases hx : s.reg x <;> cases hy : s.reg y <;> simp [PointerMachine.step,op,hx,hy] at st
    subst t
    rename_i a b
    simp only [body,Block.WP,exit,Finish.WP,reg,hx,hy,word]
    refine ⟨a,b,rfl,rfl,?_⟩
    split <;> exact ⟨rfl,e,v⟩
  | alloc d k =>
    simp [PointerMachine.step,op] at st; subst t
    exact (v.allocate d).mono fun _ next => ⟨rfl,next⟩
  | release r k =>
    cases ptr : s.reg r <;> simp [PointerMachine.step,op,ptr] at st
    rename_i a
    by_cases alive : a ∈ s.heap <;> simp [guard,alive] at st
    subst t
    exact (v.retire ptr (Finmap.mem_keys.mpr alive)).mono fun _ next => ⟨rfl,e,next⟩
  | read r f d k =>
    cases ptr : s.reg r <;> simp [PointerMachine.step,op,ptr] at st
    rename_i a
    cases rd : s.heap.lookup a <;> simp [rd] at st
    subst t
    exact (v.load ptr rd f d).mono fun _ next => ⟨rfl,e,next⟩
  | write r f x k =>
    cases ptr : s.reg r <;> simp [PointerMachine.step,op,ptr] at st
    rename_i a
    cases rd : s.heap.lookup a <;> simp [rd] at st
    subst t
    exact (v.save ptr rd f x).mono fun _ next => ⟨rfl,e,next⟩

def interpreter (P : HullProgram) : Interpreter P where
  prog := program P
  rep := relation P
  init := relation.init P
  bound := relation.bound
  enter h op := (h.enter op).mono fun _ next => ⟨rfl,next⟩
  step := relation.step
  halt h stop := by
    simp only [program, stop, body, exit, Finish.WP]
    exact h.leave

theorem compile (h : HullProgram.ExistsWithBounds) : HullProgram.OpaqueExistsWithBounds := by
  obtain ⟨P,_,_,spec⟩ := h
  obtain ⟨_,_,⟨sim⟩⟩ := (interpreter P).simulation
  exact HullProgram.transfer sim spec

end DCH.Opaque
