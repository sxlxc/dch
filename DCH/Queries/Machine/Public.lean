module

public import DCH.Queries.Machine.Extreme
public import DCH.Queries.Machine.Tangent
public import DCH.Queries.Machine.Initialize
import Mathlib.Tactic

/-! All three public queries as linked finite instruction programs over
the same mutable chart store. Scratch registers can contain arbitrary
words on entry. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical
open PointerMachine Workspace Sampling

/-- Keep resource arithmetic symbolic when composing this fixed finite program. -/
opaque fixedController : {p : Plan count // p=tangentPlan} := ⟨tangentPlan,rfl⟩

abbrev fixedPlan := fixedController.val
abbrev Temps := fixedPlan.need
abbrev OuterMem (K F : ℕ) := Mem K (count+count) Temps F
abbrev OuterRegs (K : ℕ) := Registers K (count+count) Temps

def boundaryProgram (C : Kernel K F) : Routine (OuterRegs K) F :=
  Routine.seq (io 0) (initializePoint K Temps F (index original)) (fixedPlan.compile C Temps)

def boundaryTime (time : ℕ) := 2*(count+count)+6+fixedPlan.work time

theorem boundary_runs {C : Kernel K F} {I S time space} (vertical : VerticalSpec C I S time space)
    (contact : ContactSpec C I S time space) {s : OuterMem K F} {q : Point} (arg : Argument s.base q)
    (rep : I (saved s.base)) :
    ∃ u a, (boundaryProgram C).Runs s u (boundaryTime time) (max s.size space) ∧
      I (saved u.base) ∧ Output u.base a ∧ ValidAnswer S (.tangent q) a ∧ (S=∅ → a=.empty) := by
  obtain ⟨m,cp,me,typed⟩ := initializePoint_runs (index original) arg
  obtain ⟨u,a,search,pres,out,seen⟩ := fixedPlan.compiled C vertical contact _ typed (me ▸ rep) (Nat.le_succ _)
  change Plan.Evaluation _ fixedController.val _ _ at seen
  rw [fixedController.property] at seen
  have result := tangentPlan_result _ seen
  rw [get_self] at result
  have sm : m.size=s.size := congrArg (fun b : Memory K F => b.heap.keys.card) me
  exact ⟨u,a,(Routine.seq_runs (io 0) cp search).mono (by simp [boundaryTime]) (by omega),
    pres,out,result⟩

def queryProgram (C : Kernel K F) (extreme : Bool) : Routine (OuterRegs K) F :=
  if extreme then (extremeProgram C).bank _ else boundaryProgram C

def queryConstant := 2*(count+count)+fixedPlan.work 1+54

theorem query_time (n : ℕ) : max (boundaryTime n) (n+47) ≤ queryConstant*(n+1) := by
  have h := fixedPlan.work_linear n
  unfold queryConstant boundaryTime
  rw [Nat.mul_add]
  apply max_le <;> nlinarith [Nat.zero_le ((2*(count+count))*n)]

theorem extreme_outer {C : Kernel K F} {I S time space} (vertical : VerticalSpec C I S time space)
    {s : OuterMem K F} {d : Point} (arg : Argument s.base d) (rep : I (saved s.base)) :
    ∃ u a, (queryProgram C true).Runs s u (queryConstant*(time+1)) (max s.size space) ∧
      I (saved u.base) ∧ Output u.base a ∧ ValidAnswer S (.extreme d) a := by
  obtain ⟨m,a,call,pres,output,ok⟩ := extreme_runs vertical arg rep
  have run := (extremeProgram C).bank_runs s.extra call
  rw [Store.extend_base] at run
  exact ⟨_,a,run.mono ((le_max_right ..).trans (query_time time)) (le_max_right ..),
    by simpa using pres,by simpa using output,ok⟩

theorem boundary_outer {C : Kernel K F} {I S time space} (vertical : VerticalSpec C I S time space)
    (contact : ContactSpec C I S time space) {s : OuterMem K F} {q : Point} (arg : Argument s.base q)
    (rep : I (saved s.base)) :
    ∃ u a, (queryProgram C false).Runs s u (queryConstant*(time+1)) (max s.size space) ∧
      I (saved u.base) ∧ Output u.base a ∧ ValidAnswer S (.tangent q) a ∧
      ((HullOp.neighbor q).legal S → ValidAnswer S (.neighbor q) a) := by
  obtain ⟨u,a,run,pres,output,ok,empty⟩ := boundary_runs vertical contact arg rep
  exact ⟨u,a,run.mono ((le_max_left ..).trans (query_time time)) le_rfl,pres,output,ok,
    fun legal => neighbor_of_tangent legal ok empty⟩

end DCH.Primal.Physical
