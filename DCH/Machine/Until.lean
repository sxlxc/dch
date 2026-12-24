module

public import DCH.Machine.Branch

/-! A list traversal stops on pointer equality with the sentinel.
Both the empty check and the back edge count in the running time. -/

@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Routine
open FingerTree.Code.Flow

def repeatUntil (test : Comparison R) (guardReg : Fin R) (body : Routine R F) : Routine R F where
  labels := body.labels+2
  first := 0
  code := Fin.cases (test.instr 1 body.first.succ.succ) (Fin.cases .halt (fun i =>
    match body.code i with
    | .halt => .equal guardReg guardReg 0 0
    | op => FingerTree.Code.Link.rename (fun x => x.succ.succ) op))

private theorem until_jump (test : Comparison R) (reg : Fin R) (body : Routine R F) (s : Store R F)
    (b : Bool) (typed : test.target s=some b) :
    let W := repeatUntil test reg body
    W.machine.step (W.state W.first s)=some (W.state (if b then (1 : Fin (body.labels+2)) else body.first.succ.succ) s) := by
  cases test with
  | equal x y => by_cases eq : s.reg x=s.reg y <;> simp_all [repeatUntil,machine,state,PointerMachine.step,Comparison.instr,Comparison.target]
  | less x y =>
    cases hx : s.reg x <;> cases hy : s.reg y <;> simp [Comparison.target,hx,hy] at typed
    subst b;simp [repeatUntil,machine,state,PointerMachine.step,Comparison.instr,hx,hy]

theorem until_done {test : Comparison R} {reg : Fin R} {body : Routine R F} {s : Store R F}
    (done_ : test.target s=some true) : (repeatUntil test reg body).Runs s s 1 s.size := by
  let W := repeatUntil test reg body
  have step := until_jump test reg body s true done_
  refine ⟨(1 : Fin (body.labels+2)),rfl,?_⟩
  exact (Trace.step step (Trace.refl _)).weaken le_rfl (by simp [state,Store.size])

theorem until_step {test : Comparison R} {reg : Fin R} {body : Routine R F} {s t u : Store R F}
    {kt pt ku pu} (go : test.target s=some false) (first : body.Runs s t kt pt)
    (rest : (repeatUntil test reg body).Runs t u ku pu) :
    (repeatUntil test reg body).Runs s u (kt+2+ku) (max (max s.size pt) (max t.size pu)) := by
  let W := repeatUntil test reg body
  obtain ⟨last,halt,walk⟩ := first
  obtain ⟨finish,stopped,suffix⟩ := rest
  let embed := fun i : Fin body.labels => i.succ.succ
  have enter := until_jump test reg body s false go
  have mid := lift_trace body W embed (fun i h => by cases e : body.code i <;> simp_all [W,repeatUntil,embed]) walk
  have back : W.machine.step (W.state (embed last) t)=some (W.state W.first t) := by
    simp [W,repeatUntil,machine,state,embed,halt,PointerMachine.step]
  have out := (Trace.step enter mid).then_ (Trace.step back suffix)
  exact ⟨finish,stopped,out.weaken (by omega) (by rfl)⟩

end DCH.PointerMachine.Routine
