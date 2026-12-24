module

public import DCH.Lower.PointerStep
public import DCH.Lower.Transfer
import Mathlib.Tactic

/-! Translate the public argument and answer registers for the two
operations of the semidynamic lower bound. -/

@[expose] public section
noncomputable section
namespace DCH.Lower.Pointer
open PointerMachine RealRAM

variable {P : HullProgram} {f : Frame P.machine} {x : Registers} {s t : P.machine.State}

def matchesState (P : HullProgram) (s : P.machine.State) (z : Config (Control P.machine)) :=
  ∃ f b, z.1 = .done f b ∧ OK f z.2 s

def Returns (P : HullProgram) (t : P.machine.State) (q : Bool) (a : Answer)
    (z : Config (Control P.machine)) (bound : ℕ) :=
  ∃ b y c, RealRAM.Call (code P) z b y c ∧ matchesState P t y ∧ c ≤ bound ∧
    a = (if q then (if b then .extreme ((program P).result y) else .empty) else .done)

private theorem finish {a : Answer} {q : Bool} (h : OK f x t)
    (halt : P.machine.code t.pc = .halt) (out : P.returns t a)
    (shape : if q then (a = .empty ∨ ∃ p, a = .extreme p) else a = .done) :
    Returns P t q a (.exec f,x) 5 := by
  have tag := h.regs (P.port 0)
  rw [out.1] at tag
  have first : RealRAM.step (code P) (.exec f,x) =
      some (.inr (.tag f,Function.update x 3 (2 - (HullProgram.answerFields a).1))) := by
    simp [RealRAM.step,code,h.pc,halt,instruction,AlgebraicTree.Instruction.eval,
      AlgebraicTree.Operand.read,tag.read]
  have short (ne : (HullProgram.answerFields a).1 ≠ 2)
      (result : a = if q then .empty else .done) : Returns P t q a (.exec f,x) 5 := by
    let y := Function.update x 3 (2 - ((HullProgram.answerFields a).1 : ℝ))
    have nz : (2 : ℝ) ≠ (HullProgram.answerFields a).1 := by exact_mod_cast ne.symm
    have second : RealRAM.step (code P) (.tag f,y) = some (.inr (.done f false,y)) := by
      simp [RealRAM.step,code,y,AlgebraicTree.Test.eval,sub_eq_zero,nz]
    exact ⟨false,_,_,.next first (.next second (.halt rfl)),
      ⟨_,_,rfl,h.scratch (by decide) (by decide) _⟩,by decide,result⟩
  cases q with
  | false =>
    change a = .done at shape
    subst a
    exact short (by decide) rfl
  | true =>
    change a = .empty ∨ ∃ p, a = .extreme p at shape
    rcases shape with rfl | ⟨p,rfl⟩
    · exact short (by decide) rfl
    have second : RealRAM.step (code P) (.tag f,Function.update x 3 (2 -
        (HullProgram.answerFields (.extreme p)).1)) = some (.inr (.outX f,Function.update x 3 0)) := by
      simp [RealRAM.step,code,HullProgram.answerFields,AlgebraicTree.Test.eval]
    have h₀ := h.scratch (i:=3) (by decide) (by decide) 0
    have h₁ := h₀.scratch (i:=1) (by decide) (by decide) p.1
    have h₂ := h₁.scratch (i:=2) (by decide) (by decide) p.2
    have coords : t.reg (P.port 1) = .scalar p.1 ∧ t.reg (P.port 2) = .scalar p.2 :=
      out.2 0 (by simp [HullProgram.answerFields])
    have hx := h₀.regs (P.port 1)
    have hy := h₁.regs (P.port 2)
    rw [coords.1] at hx
    rw [coords.2] at hy
    let y := Function.update (Function.update x 3 0) 1 p.1
    have third : RealRAM.step (code P) (.outX f,Function.update x 3 0) =
        some (.inr (.outY f,y)) := by rw [RealRAM.step,code]; simp only [hx.read]; rfl
    have fourth : RealRAM.step (code P) (.outY f,y) =
        some (.inr (.done f true,Function.update y 2 p.2)) := by
      rw [RealRAM.step,code]; simp only [y,hy.read]
    refine ⟨true,_,_,.next first (.next second (.next third (.next fourth (.halt rfl)))),
      ⟨_,_,rfl,h₂⟩,by decide,?_⟩
    simp [ExtremeProgram.result,program,y]

private theorem execute {ops states} {a : Answer} {q : Bool} (h : OK f x s)
    (steps : P.machine.transitions.Execution s ops t states)
    (halt : P.machine.code t.pc = .halt) (out : P.returns t a)
    (shape : if q then (a = .empty ∨ ∃ p, a = .extreme p) else a = .done) :
    Returns P t q a (.exec f,x) (2 * ops.length + 5) := by
  induction steps generalizing f x with
  | refl => exact finish h halt out shape
  | stepL step _ ih =>
    obtain ⟨g,y,ok,path⟩ := advance h step.2
    obtain ⟨b,v,c,call,rel,cost,ans⟩ := ih ok halt out
    rcases path with first | ⟨z,first,second⟩
    · exact ⟨_,_,_,.next first call,rel,by simp; omega,ans⟩
    · exact ⟨_,_,_,.next first (.next second call),rel,by simp; omega,ans⟩

/-- The RAM uses three instructions to copy arguments into fresh slots,
at most two per pointer instruction and at most five for the return. -/
def simulation (P : HullProgram) : Simulation P (program P) where
  Matches := matchesState P
  init := ⟨initial P,false,rfl,⟨⟨rfl,by intro a r hr; simp [HullProgram.empty] at hr⟩,
    rfl,fun _ => .nil,rfl,le_rfl⟩⟩
  run := by
    rintro s z op t call a ⟨f,b,hf,h⟩ out shape
    let x := (program P).writeArgs z.2 op.argument.1 op.argument.2
    let v : ℝ := if op.query then 2 else 0
    let g := f.save P.entry (P.port 0)
    let j := g.save P.entry (P.port 1)
    let y := Function.update x f.free v
    let w := Function.update y g.free op.argument.1
    have h₀ : OK f x s :=
      (h.scratch (i:=1) (by decide) (by decide) _).scratch (i:=2) (by decide) (by decide) _
    have h₁ := h₀.save P.entry (P.port 0) v
    have h₂ := h₁.save P.entry (P.port 1) op.argument.1
    have ready : OK (j.save P.entry (P.port 2)) (Function.update w j.free op.argument.2)
        (P.start s op.hullOp) := by
      have res := h₂.save P.entry (P.port 2) op.argument.2
      cases eq : op.query <;>
        simpa [HullProgram.start,HullProgram.input,ExtremeOp.hullOp,eq,j,g,w,y,v] using res
    have first : RealRAM.step (code P) ((program P).start z op) =
        some (.inr (.argX g,y)) := by
      simp [ExtremeProgram.start,program,hf,RealRAM.step,code,AlgebraicTree.Instruction.eval,
        AlgebraicTree.Operand.read,g,y,v,x,ExtremeProgram.writeArgs,h.zero]
    have lo := h.low
    have second : RealRAM.step (code P) (.argX g,y) = some (.inr (.argY j,w)) := by
      simp [RealRAM.step,code,w,j,y,Function.update_of_ne (by omega : 1 ≠ f.free),
        x,ExtremeProgram.writeArgs,program]
    have third : RealRAM.step (code P) (.argY j,w) =
        some (.inr (.exec (j.save P.entry (P.port 2)),Function.update w j.free op.argument.2)) := by
      have gl : 4 ≤ g.free := h₁.low
      simp [RealRAM.step,code,w,y,Function.update_of_ne (by omega : 2 ≠ f.free),
        Function.update_of_ne (by omega : 2 ≠ g.free),x,ExtremeProgram.writeArgs,program]
    obtain ⟨_,_,_,ret,rel,cost,ans⟩ := execute ready call.exec call.halted out shape
    exact ⟨_,_,_,.next first (.next second (.next third ret)),rel,
      by unfold PointerMachine.Call.time; omega,ans⟩

end DCH.Lower.Pointer
