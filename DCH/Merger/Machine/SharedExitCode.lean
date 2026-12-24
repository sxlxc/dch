module

public import DCH.Merger.Machine.CreateGate
import Mathlib.Tactic

/-! A live opposite base returned by retirement means that the designated
coordinate still belongs to the union. The replacement then leaves its
upper closure unchanged and the visibility scan can be skipped. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource.SharedExit
open PointerMachine FingerTree.Code FingerTree.Code.Flow SharedHandle.Creation
open HullRefresh (len)

abbrev tails := Branch.eitherCode finishCode nilCode
abbrev scanAt (i : Fin (len finishCode)) := Link.right 1 (Link.left 1 i)
abbrev nilAt := Link.right 1 (Link.right (len finishCode) (0 : Fin 1))
def code : Link.Bytecode (1+len tails) :=
  Fin.addCases (fun _ => .equal 7 2 (scanAt finishStart) nilAt) (fun i => Link.rename (Link.right 1) (tails i))
abbrev start : Fin (1+len tails) := Link.left (len tails) (0 : Fin 1)
abbrev program := standard code start

theorem entry : code start=.equal 7 2 (scanAt finishStart) nilAt := by simp [code,start,Link.left]
theorem scan_code (i : Fin (len finishCode)) : code (scanAt i)=Link.rename scanAt (finishCode i) := by
  simp only [code,scanAt,Link.right,Fin.addCases_right,tails,Branch.either_left]
  cases finishCode i <;> rfl
theorem stop : code nilAt=.halt := by simp [code,nilAt,Link.right,tails,Branch.eitherCode,Link.rename]

theorem step (m : Memory) : let dest := if m.regs 7=m.regs 2 then scanAt finishStart else nilAt
    Trace program.machine ⟨start,m.regs,m.heap⟩ ⟨dest,m.regs,m.heap⟩ 1 m.heap.keys.card := by
  dsimp only
  have go : program.machine.step ⟨start,m.regs,m.heap⟩=
      some ⟨if m.regs 7=m.regs 2 then scanAt finishStart else nilAt,m.regs,m.heap⟩ := by
    change (withCode code).step ⟨start,m.regs,m.heap⟩=_
    simp [PointerMachine.step,withCode,entry]
  simpa using Trace.step go (Trace.refl _)

theorem empty (m : Memory) (nil_ : m.regs 2=.nil) (found : m.regs 7≠.nil) :
    ∃ res : CallResult program.machine.State,program.evaluates ⟨start,m.regs,m.heap⟩ res ∧
      res.state.reg=m.regs ∧ res.state.heap=m.heap ∧ res.output=[] ∧ res.time≤1 ∧ res.peak≤m.heap.keys.card := by
  have go : Trace program.machine ⟨start,m.regs,m.heap⟩ ⟨nilAt,m.regs,m.heap⟩ 1 m.heap.keys.card := by simpa [nil_,found] using step m
  obtain ⟨c,time,peak⟩ := go.call stop
  let last : program.machine.State := ⟨nilAt,m.regs,m.heap⟩
  let res : CallResult program.machine.State := ⟨last,[],c.time,c.space⟩
  exact ⟨res,⟨last,c,⟨[],by change Nodes program m.heap (m.regs 2) [] [];rw [nil_];exact Nodes.nil,.nil,rfl⟩,rfl,rfl⟩,rfl,rfl,rfl,time,peak⟩

end DCH.Merger.Physical.TwoSource.SharedExit
