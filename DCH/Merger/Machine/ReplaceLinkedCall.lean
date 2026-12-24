module

public import DCH.Merger.Machine.BridgeTransaction
public import DCH.Merger.Machine.BranchCode
public import DCH.Machine.Call

/-! Link the charged prefix of Replace to the evaluated report routine. The
callee's output is transferred once, at the end of the combined execution. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code BridgeCode

theorem prefix_evaluation {P Q : Routine R F} {s t : Mem} {work peak}
    (run : P.Runs s t work peak) {res : CallResult (interface Q).machine.State}
    (eval_ : (interface Q).evaluates (Q.state Q.first t) res) :
    let W := Routine.seq 5 P Q
    ∃ out : CallResult (interface W).machine.State,
      (interface W).evaluates (W.state W.first s) out ∧ out.output=res.output ∧
      out.state.heap=res.state.heap ∧ out.state.reg=res.state.reg ∧
      out.time≤work+1+res.time ∧ out.peak≤max peak res.peak := by
  obtain ⟨last,c,⟨ids,packet,nd,state⟩,time,space⟩ := eval_
  have rr : Q.Runs t (Q.memory last) res.time res.peak :=
    ⟨last.pc,c.halted,time ▸ space ▸ Branch.trace_call c⟩
  let W := Routine.seq 5 P Q
  obtain ⟨z,store,call_,tm,pk⟩ := (Routine.seq_runs 5 run rr).call
  have regs : z.reg=last.reg := congrArg Store.reg store
  have heap : z.heap=last.heap := congrArg Store.heap store
  let out : CallResult (interface W).machine.State := ⟨{z with heap:=res.state.heap},res.output,call_.time,call_.space⟩
  refine ⟨out,⟨z,call_,⟨ids,?_,nd,?_⟩,rfl,rfl⟩,rfl,rfl,?_,tm,pk⟩
  · change Nodes (interface W) z.heap (z.reg 2) ids res.output
    rw [heap,regs];exact nodes_port packet
  · change ({z with heap:=res.state.heap} : W.machine.State)=_
    rw [heap,state]
    rfl
  · change z.reg=res.state.reg
    rw [regs,state]

end DCH.Merger.Physical.PaperReplace
