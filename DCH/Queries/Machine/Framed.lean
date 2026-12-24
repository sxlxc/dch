module

public import DCH.Queries.Machine.Public
public import DCH.Machine.FramedCalls
import Mathlib.Tactic

/-! The chart controller runs in the same finite machine as its host.
Unrelated caller records and registers are preserved, and every public
answer field still contains its original real coordinate. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.Framed
open PointerMachine HeapFrame Workspace

variable {K F : ℕ}

theorem output (frame : Rows F) {s : Memory K F} {a : Answer} (ok : Output s a) : Output (placeStore frame s) a := by
  have scalar {j : Fin (9+K)} {x : ℝ} (v : s.reg j=.scalar x) : (placeStore frame s).reg j=.scalar x := by
    change word (shift frame) (s.reg j)=_;rw [v];rfl
  exact ⟨scalar ok.1,fun i hi => ⟨scalar (ok.2 i hi).1,scalar (ok.2 i hi).2⟩⟩

theorem extreme (frame : Rows F) (extra : Fin R→Word) {C : Kernel K F} {I S time space}
    (vertical : VerticalSpec C I S time space) {s : OuterMem K F} {q : Point} (arg : Argument s.base q)
    (rep : I (saved s.base)) :
    ∃ u a, ((queryProgram C true).bank R).Runs ((placeStore frame s).extend extra) ((placeStore frame u).extend extra)
      (queryConstant*(time+1)) (max s.size space+frame.keys.card) ∧ I (saved u.base) ∧
      Output (placeStore frame u).base a ∧ ValidAnswer S (.extreme q) a := by
  obtain ⟨u,a,call,rep',answer,raw⟩ := extreme_outer vertical arg rep
  exact ⟨u,a,bank _ frame extra call,rep',output frame answer,raw⟩

theorem boundary (frame : Rows F) (extra : Fin R→Word) {C : Kernel K F} {I S time space}
    (vertical : VerticalSpec C I S time space) (contact : ContactSpec C I S time space) {s : OuterMem K F} {q : Point}
    (arg : Argument s.base q) (rep : I (saved s.base)) :
    ∃ u a, ((queryProgram C false).bank R).Runs ((placeStore frame s).extend extra) ((placeStore frame u).extend extra)
      (queryConstant*(time+1)) (max s.size space+frame.keys.card) ∧ I (saved u.base) ∧
      Output (placeStore frame u).base a ∧ ValidAnswer S (.tangent q) a ∧ ((HullOp.neighbor q).legal S → ValidAnswer S (.neighbor q) a) := by
  obtain ⟨u,a,call,rep',answer,tan,next⟩ := boundary_outer vertical contact arg rep
  exact ⟨u,a,bank _ frame extra call,rep',output frame answer,tan,next⟩

end DCH.Primal.Physical.Framed
