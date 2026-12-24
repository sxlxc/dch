module

public import DCH.Hull.StaticQueries
public import DCH.Hull.Assemble
import Mathlib.Tactic

/-! A single finite program for all public queries on static hulls. A snapshot
of any finite set supplies an initial state. Calls use the public ABI, and
the returned state is ready for subsequent queries on the same set. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.StaticQueries
open PointerMachine Workspace Sampling

def routine : Routine (OuterRegs 11) 4 :=
  dispatcher (.skip _ _) (.skip _ _) (queryProgram kernel true) (queryProgram kernel false)

def program : HullProgram := extendedProgram routine

def represents (S : Finset Point) (s : program.machine.State) :=
  Fits S (saved (routine.memory s).base)

theorem represented (S : Finset Point) : ∃ s, represents S s := by
  obtain ⟨m,ok⟩ := snapshot S
  let ports : Store 9 4 := ⟨fun _ => .nil,m.heap⟩
  let b := ports.extend m.reg
  let s : OuterMem 11 4 := b.extend (fun _ => .nil)
  refine ⟨routine.state routine.first s,?_⟩
  have base : s.base=b := Store.base_extend b _
  change Fits S (saved s.base)
  rw [base]
  change Fits S (saved (ports.extend m.reg))
  rw [saved_extend]
  exact ok

/-- For each legal public query, the finite machine halts with the specified
answer. Time counts actual instructions and space includes intermediate states. -/
theorem call {S : Finset Point} {s : program.machine.State} (h : represents S s) (op : HullOp)
    (query : HullProgram.IsQuery op) (legal : op.legal S) :
    ∃ t, ∃ c : program.machine.Call (program.start s op) t,
      represents S t ∧ (∃ a, program.returns t a ∧ ValidAnswer S op a) ∧
      c.time ≤ queryConstant*(190*logBudget S.card+1)+9 ∧ c.space ≤ 48*(1+S.card) := by
  let m := routine.memory (program.start s op)
  obtain ⟨keep,arg,tag⟩ := start_arguments (Q:=routine) s op
  have init : Fits S (saved m.base) := keep ▸ h
  let post (u : OuterMem 11 4) := Fits S (saved u.base) ∧ ∃ a, Output u.base a ∧ ValidAnswer S op a
  have go : ∃ u, routine.Runs m u (queryConstant*(190*logBudget S.card+1)+9) (48*(1+S.card)) ∧ post u := by
    apply dispatcher_runs op tag
    intro z hz
    have inp : Argument z.base (HullProgram.input op).2 := hz ▸ arg
    have fit : Fits S (saved z.base) := hz ▸ init
    cases op with
    | insert _ | delete _ => contradiction
    | extreme q =>
      obtain ⟨u,a,r,next,out,ok⟩ := public_queries fit inp true
      exact ⟨u,r,next,a,out,ok⟩
    | tangent q =>
      obtain ⟨u,a,r,next,out,ok,neighbors⟩ := public_queries fit inp false
      exact ⟨u,r,next,a,out,ok⟩
    | neighbor q =>
      obtain ⟨u,a,r,next,out,ok,neighbors⟩ := public_queries fit inp false
      exact ⟨u,r,next,a,out,neighbors legal⟩
  obtain ⟨u,run,fit,a,out,answer⟩ := go
  obtain ⟨t,eq,c,time,space⟩ := run.call
  refine ⟨t,c,?_,⟨a,?_,answer⟩,time,space⟩
  · change Fits S (saved (routine.memory t).base)
    rwa [eq]
  · change Output (routine.memory t).base a
    rwa [eq]

end DCH.Primal.Physical.StaticQueries
