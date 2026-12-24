module

public import DCH.Machine.Branch

/-! A finite while loop. Each completed body jumps back to the same
test instruction. The certificate accounts for every branch and jump. -/

@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Routine
open FingerTree.Code.Flow

def repeatWhile (test : Comparison R) (guardReg : Fin R) (body : Routine R F) : Routine R F where
  labels := body.labels+2
  first := 0
  code := Fin.cases (test.instr body.first.succ.succ 1) (Fin.cases .halt (fun i =>
    match body.code i with
    | .halt => .equal guardReg guardReg 0 0
    | op => FingerTree.Code.Link.rename (fun x => x.succ.succ) op))

private theorem test_jump (test : Comparison R) (reg : Fin R) (body : Routine R F) (s : Store R F)
    (b : Bool) (typed : test.target s=some b) :
    let W := repeatWhile test reg body
    W.machine.step (W.state W.first s)=some (W.state (if b then body.first.succ.succ else (1 : Fin (body.labels+2))) s) := by
  cases test with
  | equal x y => by_cases eq : s.reg x=s.reg y <;> simp_all [repeatWhile,machine,state,PointerMachine.step,Comparison.instr,Comparison.target]
  | less x y =>
    cases hx : s.reg x <;> cases hy : s.reg y <;> simp [Comparison.target,hx,hy] at typed
    subst b;simp [repeatWhile,machine,state,PointerMachine.step,Comparison.instr,hx,hy]

theorem while_done {test : Comparison R} {reg : Fin R} {body : Routine R F} {s : Store R F}
    (done_ : test.target s=some false) : (repeatWhile test reg body).Runs s s 1 s.size := by
  let W := repeatWhile test reg body
  have step := test_jump test reg body s false done_
  refine ⟨(1 : Fin (body.labels+2)),rfl,?_⟩
  exact (Trace.step step (Trace.refl _)).weaken le_rfl (by simp [state,Store.size])

theorem while_step {test : Comparison R} {reg : Fin R} {body : Routine R F} {s t u : Store R F}
    {kt pt ku pu} (go : test.target s=some true) (first : body.Runs s t kt pt)
    (rest : (repeatWhile test reg body).Runs t u ku pu) :
    (repeatWhile test reg body).Runs s u (kt+2+ku) (max (max s.size pt) (max t.size pu)) := by
  let W := repeatWhile test reg body
  obtain ⟨last,halt,walk⟩ := first
  obtain ⟨finish,stopped,suffix⟩ := rest
  let embed := fun i : Fin body.labels => i.succ.succ
  have enter := test_jump test reg body s true go
  have mid := lift_trace body W embed (fun i h => by cases e : body.code i <;> simp_all [W,repeatWhile,embed]) walk
  have back : W.machine.step (W.state (embed last) t)=some (W.state W.first t) := by
    simp [W,repeatWhile,machine,state,embed,halt,PointerMachine.step]
  have out := (Trace.step enter mid).then_ (Trace.step back suffix)
  exact ⟨finish,stopped,out.weaken (by omega) (by rfl)⟩

end DCH.PointerMachine.Routine
