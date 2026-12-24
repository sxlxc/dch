module

public import DCH.Machine.Routine
import Mathlib.Tactic

/-! A terminating pointer program has a unique state sequence and
instruction count from its call state, including every peak allocation. -/

@[expose] public section
namespace DCH.PointerMachine

private theorem no_step {M : PointerMachine} {s : M.State} (halt : M.code s.pc=.halt) :
    M.step s=none := by simp [step,halt]

private theorem path_unique {M : PointerMachine} {s t : M.State} {ops states}
    (e : M.transitions.Execution s ops t states) (halt : M.code t.pc=.halt) {u ops' states'}
    (f : M.transitions.Execution s ops' u states') (halt' : M.code u.pc=.halt) :
    t=u ∧ ops=ops' ∧ states=states' := by
  induction e generalizing u ops' states' with
  | refl s =>
    cases f with
    | refl => exact ⟨rfl,rfl,rfl⟩
    | stepL h _ => have bad := (no_step halt).symm.trans h.2; contradiction
  | @stepL s mid t pc ops states st _ ih =>
    cases f with
    | refl => have bad := (no_step halt').symm.trans st.2; contradiction
    | stepL st' tail =>
      have eql := Option.some.inj (st.2.symm.trans st'.2)
      subst_vars
      obtain ⟨same,labels,frames⟩ := ih halt tail halt'
      exact ⟨same,congrArg₂ List.cons (st.1.trans st'.1.symm) labels,congrArg _ frames⟩

theorem Call.unique {M : PointerMachine} {s t u : M.State} (c : M.Call s t) (d : M.Call s u) :
    t=u ∧ c.time=d.time ∧ c.space=d.space := by
  obtain ⟨last,labels,states⟩ := path_unique c.exec c.halted d.exec d.halted
  exact ⟨last,congrArg List.length labels,by simp only [space,states]⟩

namespace Routine

def memory (P : Routine R F) (s : P.machine.State) : Store R F := ⟨s.reg,s.heap⟩

theorem Runs.call {P : Routine R F} {s t : Store R F} {time peak} (run : P.Runs s t time peak) :
    ∃ z : P.machine.State, P.memory z=t ∧ ∃ c : P.machine.Call (P.state P.first s) z,
      c.time ≤ time ∧ c.space ≤ peak := by
  obtain ⟨last,halt,walk⟩ := run
  exact ⟨_,rfl,walk.call halt⟩

end Routine
end DCH.PointerMachine
