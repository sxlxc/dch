module

public import DCH.Hull.ChartStore
import Mathlib.Tactic

/-! The final public pointer-machine reduction. A mutable eight-chart
store with its edit and search bounds supplies a single finite program
satisfying the exact mixed-trace specification of Theorem 1. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical
open PointerMachine Workspace Sampling

private theorem io_ne_saved (j : Fin K) (i : Fin 9) :
    baseReg (V:=count+count) (T:=Temps) (Fin.natAdd 9 j) ≠ io i := by
  intro e
  have h := congrArg Fin.val (Fin.castAdd_inj.mp e)
  simp [port] at h
  omega

private theorem abi_arguments (M : HullProgram) (s : M.machine.State) (op : HullOp) :
    let m := M.start s op
    (m.reg (M.port 1)=.scalar (HullProgram.input op).2.1 ∧ m.reg (M.port 2)=.scalar (HullProgram.input op).2.2) ∧
      m.reg (M.port 0)=.scalar (HullProgram.input op).1 := by
  simp [HullProgram.start]

theorem start_arguments {Q : Routine (OuterRegs K) F} (s : Q.machine.State) (op : HullOp) :
    let P := extendedProgram Q
    let m := Q.memory (P.start s op)
    saved m.base=saved (Q.memory s).base ∧ Argument m.base (HullProgram.input op).2 ∧
      m.reg (io 0)=.scalar (HullProgram.input op).1 := by
  dsimp only
  constructor
  · simp only [saved,Store.mk.injEq]
    constructor
    swap
    · rfl
    funext j
    exact (Function.update_of_ne (io_ne_saved j 2) ..).trans ((Function.update_of_ne (io_ne_saved j 1) ..).trans
      (Function.update_of_ne (io_ne_saved j 0) ..))
  · exact abi_arguments (extendedProgram Q) s op

def Packed (P : ChartStore K F) (I : Rep K F) (cr : ℕ) (s : P.program.machine.State) (S : Finset Point) :=
  I S cr (saved (P.program.memory s).base)

theorem native_call (P : ChartStore K F) {I C} (spec : P.Spec I C) {s S cr}
    (h : Packed P I cr s S) (op : HullOp) (leg : op.legal S) :
    ∃ t credit, ∃ call : P.program.machine.Call ((extendedProgram P.program).start s op) t,
      Packed P I credit t (op.apply S) ∧
      (∃ a, (extendedProgram P.program).returns t a ∧ ValidAnswer S op a) ∧
      call.space ≤ C*(1+S.card) ∧ call.time+credit ≤ cr+chartFactor C*logBudget S.card ∧
      (HullProgram.IsQuery op → credit = cr ∧ call.time≤chartFactor C*logBudget S.card) := by
  let M := extendedProgram P.program
  let st := M.start s op
  obtain ⟨sv,arg,tag⟩ := start_arguments (Q:=P.program) s op
  unfold Packed at h
  obtain ⟨u,credit,cost,run,⟨next,ans,out,valid⟩,pay,query⟩ :=
    program_ready P spec (P.program.memory st) op (sv ▸ h) leg arg tag
  obtain ⟨t,eq,c,steps,peak⟩ := run.call
  refine ⟨t,credit,c,?_,⟨ans,?_,valid⟩,peak,(Nat.add_le_add_right steps credit).trans pay,
    fun is => ⟨(query is).1,steps.trans (query is).2⟩⟩
  · unfold Packed; rwa [eq]
  · change Output (P.program.memory t).base ans
    rwa [eq]

open HullProgram (updateCharge updateTime)

private theorem update_payment (op : HullOp) {time credit cr factor budget : ℕ}
    (bound : time + credit ≤ cr + factor * budget)
    (preserve : HullProgram.IsQuery op → credit = cr) :
    updateCharge op time + credit ≤ cr + factor * updateCharge op budget := by
  cases op <;> simp [updateCharge, HullProgram.IsQuery] at preserve ⊢ <;> omega

theorem ChartStore.realizes (P : ChartStore K F) {I C} (spec : P.Spec I C) : HullProgram.ExistsWithBounds := by
  let M := extendedProgram P.program
  let rep := fun (s : M.machine.State) (S : Finset Point) => ∃ cr, Packed P I cr s S
  obtain ⟨initialCredit,init⟩ := spec.initial
  have start : Packed P I initialCredit M.empty ∅ := init
  have bounds {x y : M.machine.State × Finset Point} {ops states}
      (e : CostedTrace M.operations x ops y states) (cr : ℕ) (r : Packed P I cr x.1 x.2) :
      traceTime ops ≤ cr + chartFactor C * traceBudget (fun k _ => logBudget k.2.card) states ops ∧
      updateTime ops ≤ cr + chartFactor C *
        traceBudget (fun k op => updateCharge op (logBudget k.2.card)) states ops := by
    induction e generalizing cr with
    | refl => simp [traceTime,updateTime,traceBudget]
    | @stepL x y z label rest states link _ ih =>
      obtain ⟨op,time⟩ := label
      obtain ⟨leg,next,c,clock⟩ := link
      obtain ⟨t,credit,d,post,_,_,bound,query⟩ := native_call P spec r op leg
      obtain ⟨eq,ct,_⟩ := c.unique d
      obtain ⟨total,updates⟩ := ih credit (show Packed P I credit y.1 y.2 by rw [eq,next]; exact post)
      have bd : time+credit≤cr+chartFactor C*logBudget x.2.card :=
        (congrArg (·+credit) (clock.trans ct)).le.trans bound
      have upd := update_payment op bd (fun is => (query is).1)
      constructor
      · change time+traceTime rest≤cr+chartFactor C*(logBudget x.2.card+_)
        rw [Nat.mul_add]
        omega
      · change updateCharge op time + updateTime rest ≤
          cr + chartFactor C * (updateCharge op (logBudget x.2.card) + _)
        rw [Nat.mul_add]
        omega
  refine ⟨M,rep,max C (chartFactor C),⟨⟨_,start⟩,?_,?_,
    ⟨initialCredit,chartFactor C,fun _ _ _ run => (bounds run initialCredit start).1⟩,
    ⟨initialCredit,chartFactor C,fun _ _ _ run => (bounds run initialCredit start).2⟩⟩⟩
  · intro s S op hr leg
    obtain ⟨cr,h⟩ := hr
    obtain ⟨t,_,c,_⟩ := native_call P spec h op leg
    exact ⟨t,⟨c⟩⟩
  · rintro s S op t ⟨cr,h⟩ leg c
    obtain ⟨u,cr',d,post,out,peak,_,query⟩ := native_call P spec h op leg
    obtain ⟨eq,time,space⟩ := c.unique d
    subst u
    refine ⟨⟨cr',post⟩,out,space ▸ peak.trans (Nat.mul_le_mul_right _ (le_max_left ..)),?_⟩
    intro is
    exact time ▸ (query is).2.trans (Nat.mul_le_mul_right _ (le_max_right ..))

end DCH.Primal.Physical
