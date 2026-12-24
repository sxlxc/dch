module

public import DCH.Lower.Pointer
import Mathlib.Tactic

/-! Each successful pointer instruction takes one RAM step, or two for
a real comparison (subtraction followed by a sign test). -/

@[expose] public section
noncomputable section
namespace DCH.Lower.Pointer
open PointerMachine RealRAM

variable {P : HullProgram} {f : Frame P.machine} {x : Registers} {s t : P.machine.State}

def Advance (P : HullProgram) (f : Frame P.machine) (x : Registers) (t : P.machine.State) :=
  ∃ g y, OK g y t ∧
    (RealRAM.step (code P) (.exec f,x) = some (.inr (.exec g,y)) ∨
      ∃ z, RealRAM.step (code P) (.exec f,x) = some (.inr z) ∧
        RealRAM.step (code P) z = some (.inr (.exec g,y)))

theorem Holds.read {n a v} (h : Holds x n a (.scalar v)) : x a.index = v := by
  cases h; rfl

theorem Holds.address {n a v} (h : Holds x n a (.ptr v)) : a.addr = v := by
  cases h; rfl

private theorem scalar_compare {i j : ℕ} {y n : Fin P.machine.labels}
    (h : OK f x s) (pred : AlgebraicTree.Test)
    (cmd : code P (.exec f) = .compute (.binary .sub (.reg i) j) 3
      (.test pred {f with pc := y} {f with pc := n})) :
    Advance P f x {s with pc := if pred.eval (x i - x j) then y else n} := by
  refine ⟨_,_,(h.scratch (i:=3) (by decide) (by decide) (x i - x j)).jump _,Or.inr ⟨(.test pred {f with pc := y} {f with pc := n}, Function.update x 3 (x i - x j)),?_,?_⟩⟩
  · simp only [RealRAM.step,cmd,AlgebraicTree.Instruction.eval,AlgebraicTree.Operand.read,
      Option.map_some]
  · simp only [RealRAM.step,code,Function.update_self]
    split <;> rfl

private theorem equal_step {i j : Fin P.machine.registers} {y n : Fin P.machine.labels}
    (h : OK f x s) (cmd : code P (.exec f) = instruction P f (.equal i j y n)) :
    Advance P f x {s with pc := if s.reg i = s.reg j then y else n} := by
  generalize hi : f.reg i = a at *
  generalize hj : f.reg j = b at *
  have u := h.regs i
  have v := h.regs j
  rw [hi] at u
  rw [hj] at v
  simp only [instruction,hi,hj] at cmd
  generalize hsi : s.reg i = c at *
  generalize hsj : s.reg j = d at *
  cases u <;> cases v
  all_goals try
    refine ⟨_,_,h.jump _,Or.inl ?_⟩
    solve | simp [RealRAM.step,cmd]
  simpa [AlgebraicTree.Test.eval,sub_eq_zero] using scalar_compare h .zero cmd

theorem advance (h : OK f x s) (hs : P.machine.step s = some t) : Advance P f x t := by
  generalize ec : P.machine.code s.pc = op
  have cmd : code P (.exec f) = instruction P f op := by rw [code,h.pc,ec]
  simp only [PointerMachine.step,ec] at hs
  cases op with
  | halt => contradiction
  | clear d k =>
    cases hs
    exact ⟨_,_,h.put k d .nil,Or.inl (by simp [RealRAM.step,cmd,instruction])⟩
  | copy i d k =>
    cases hs
    exact ⟨_,_,h.put k d (h.regs i),Or.inl (by simp [RealRAM.step,cmd,instruction])⟩
  | constant v d k =>
    cases hs
    refine ⟨_,_,h.save k d v,Or.inl ?_⟩
    simp [RealRAM.step,cmd,instruction,AlgebraicTree.Instruction.eval,AlgebraicTree.Operand.read,h.zero]
  | arithmetic op i j d k =>
    cases hi : s.reg i <;> simp [hi] at hs
    cases hj : s.reg j <;> simp [hj] at hs
    subst t
    have a := h.regs i
    have b := h.regs j
    rw [hi] at a
    rw [hj] at b
    refine ⟨_,_,h.save k d _,Or.inl ?_⟩
    cases op <;> simp [RealRAM.step,cmd,instruction,arithmetic,Arithmetic.eval,
      AlgebraicTree.Instruction.eval,AlgebraicTree.Operand.read,a.read,b.read]
  | equal i j y n =>
    cases hs
    exact equal_step h cmd
  | less i j y n =>
    cases hi : s.reg i <;> simp [hi] at hs
    cases hj : s.reg j <;> simp [hj] at hs
    subst t
    have a := h.regs i
    have b := h.regs j
    rw [hi] at a
    rw [hj] at b
    simpa [AlgebraicTree.Test.eval,a.read,b.read,sub_pos] using
      scalar_compare (i := (f.reg j).index) (j := (f.reg i).index) (y := y) (n := n) h .positive cmd
  | alloc d k =>
    cases hs
    have eq : s.fresh = f.fresh := by rw [State.fresh,Frame.fresh,h.keys]
    rw [eq]
    refine ⟨_,_,(h.put k d (.ptr f.fresh)).insert f.fresh (u := fun _ => .nil) (fun _ => .nil),Or.inl ?_⟩
    simp [RealRAM.step,cmd,instruction,Frame.put]
  | release i k =>
    cases hi : s.reg i <;> simp [hi] at hs
    rename_i a
    by_cases ha : a ∈ s.heap <;> simp [ha,guard] at hs
    subst t
    have hp := h.regs i
    rw [hi] at hp
    refine ⟨_,_,(h.jump k).erase a,Or.inl ?_⟩
    simp [RealRAM.step,cmd,instruction,hp.address]
  | read i l d k =>
    cases hi : s.reg i <;> simp [hi] at hs
    rename_i a
    cases hr : s.heap.lookup a <;> simp [hr] at hs
    subst t
    have hp := h.regs i
    rw [hi] at hp
    obtain ⟨u,hu,hv⟩ := h.rows _ _ hr
    refine ⟨_,_,h.put k d (hv l),Or.inl ?_⟩
    simp [RealRAM.step,cmd,instruction]; rw [hp.address,hu]; rfl
  | write i l j k =>
    cases hi : s.reg i <;> simp [hi] at hs
    rename_i a
    cases hr : s.heap.lookup a <;> simp [hr] at hs
    subst t
    have hp := h.regs i
    rw [hi] at hp
    obtain ⟨u,hu,hv⟩ := h.rows _ _ hr
    refine ⟨_,_,(h.jump k).insert a (u := Function.update u l (f.reg j)) ?_,Or.inl ?_⟩
    · intro z
      by_cases e : z = l
      · subst z; simpa using h.regs j
      · simpa [Function.update_of_ne e] using hv z
    · simp [RealRAM.step,cmd,instruction]; rw [hp.address,hu]; rfl

end DCH.Lower.Pointer
