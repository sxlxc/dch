module

public import DCH.Hull.Dispatch
import Mathlib.Tactic

/-! Mutable chart storage sufficient for the public dynamic hull. Its edit
contract charges all instructions and permits arbitrary nonnegative
amortization credits. The linked public routines account separately for
the dispatch and public result. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical
open PointerMachine Workspace Sampling

structure ChartStore (K F : ℕ) extends Kernel K F where
  edit : Bool → Routine (9+K) F

def editOp (erase : Bool) (p : Point) := if erase then HullOp.delete p else HullOp.insert p

abbrev Rep (K F : ℕ) := Finset Point → ℕ → Store K F → Prop

structure ChartStore.Spec (P : ChartStore K F) (I : Rep K F) (C : ℕ) : Prop where
  initial : ∃ credit, I ∅ credit ⟨fun _ => .nil,∅⟩
  size : ∀ S cr m, I S cr m → m.size≤C*(1+S.card)
  vertical : ∀ S cr, VerticalSpec P.toKernel (I S cr) S (C*logBudget S.card) (C*(1+S.card))
  contact : ∀ S cr, ContactSpec P.toKernel (I S cr) S (C*logBudget S.card) (C*(1+S.card))
  update : ∀ erase S cr s p, I S cr (saved s) → (editOp erase p).legal S → Argument s p →
    ∃ u credit cost, (P.edit erase).Runs s u cost (C*(1+S.card)) ∧
      I ((editOp erase p).apply S) credit (saved u) ∧ cost+credit≤cr+C*logBudget S.card

def editProgram (P : ChartStore K F) (erase : Bool) : Routine (OuterRegs K) F :=
  (Routine.seq (port 0) (P.edit erase) (setConstant 0 0 K F)).bank _

def ChartStore.program (P : ChartStore K F) : Routine (OuterRegs K) F :=
  dispatcher (editProgram P false) (editProgram P true) (queryProgram P.toKernel true) (queryProgram P.toKernel false)

def chartFactor (C : ℕ) := (queryConstant+16)*(C+1)

private theorem budget_arithmetic (C n cr credit cost : ℕ)
    (bound : cost+credit≤cr+C*logBudget n) :
    cost+2+9+credit≤cr+chartFactor C*logBudget n := by
  have pos : 1≤logBudget n := Nat.le_add_right 1 _
  unfold chartFactor
  nlinarith [Nat.zero_le (queryConstant*((C+1)*logBudget n)),Nat.zero_le (C*logBudget n)]

private theorem query_arithmetic (C n : ℕ) : queryConstant*(C*logBudget n+1)+9≤chartFactor C*logBudget n := by
  have pos : 1≤logBudget n := Nat.le_add_right 1 _
  unfold chartFactor
  nlinarith [Nat.mul_le_mul_left queryConstant pos,Nat.zero_le (C*logBudget n)]

def Post (I : Rep K F) (S : Finset Point) (op : HullOp) (cr : ℕ) (u : OuterMem K F) :=
  I (op.apply S) cr (saved u.base) ∧ ∃ a, Output u.base a ∧ ValidAnswer S op a

private theorem edit_ready (P : ChartStore K F) {I C} (h : P.Spec I C) (er : Bool) {S cr}
    (s : OuterMem K F) (p : Point) (rep : I S cr (saved s.base)) (leg : (editOp er p).legal S) (arg : Argument s.base p) :
    ∃ credit cost, cost+9+credit≤cr+chartFactor C*logBudget S.card ∧
      ∀ z : OuterMem K F, z.base=s.base → ∃ u, (editProgram P er).Runs z u cost (C*(1+S.card)) ∧
        Post I S (editOp er p) credit u := by
  obtain ⟨m,credit,cost,edit,valid,bound⟩ := h.update er S cr _ p rep leg arg
  let w := load 0 0 m
  have typed : Output w .done := ⟨by simp [w,load,Store.put,HullProgram.answerFields],fun _ hx => by simp [HullProgram.answerFields] at hx⟩
  have cap := edit.output_size
  have commit := Routine.seq_runs (port 0) edit (setConstant_runs 0 0 m)
  have done_ : (Routine.seq (port 0) (P.edit er) (setConstant 0 0 K F)).Runs s.base w (cost+2) (C*(1+S.card)) :=
    commit.mono (by omega) (by omega)
  refine ⟨credit,cost+2,budget_arithmetic _ _ _ _ _ bound,fun z hz => ?_⟩
  have run := (Routine.seq (port 0) (P.edit er) (setConstant 0 0 K F)).bank_runs z.extra done_
  rw [←hz,Store.extend_base] at run
  refine ⟨_,run,?_,.done,by simpa using typed,?_⟩
  · simpa [w,saved_load] using valid
  · cases er <;> trivial

theorem program_ready (P : ChartStore K F) {I C} (h : P.Spec I C) {S cr} (s : OuterMem K F) (op : HullOp)
    (rep : I S cr (saved s.base)) (leg : op.legal S) (arg : Argument s.base (HullProgram.input op).2)
    (tag : s.reg (io 0)=.scalar (HullProgram.input op).1) :
    ∃ u credit cost, (P.program).Runs s u cost (C*(1+S.card)) ∧ Post I S op credit u ∧
      cost+credit≤cr+chartFactor C*logBudget S.card ∧
      (HullProgram.IsQuery op → credit = cr ∧ cost≤chartFactor C*logBudget S.card) := by
  have size : s.size≤C*(1+S.card) := h.size _ _ _ rep
  have queries {op : HullOp} (go : ∀ z : OuterMem K F, z.base=s.base →
      ∃ u, (selectOp (editProgram P false) (editProgram P true) (queryProgram P.toKernel true)
        (queryProgram P.toKernel false) op).Runs z u (queryConstant*(C*logBudget S.card+1)) (C*(1+S.card)) ∧ Post I S op cr u)
      (ht : s.reg (io 0)=.scalar (HullProgram.input op).1) :
      ∃ u credit cost, P.program.Runs s u cost (C*(1+S.card)) ∧ Post I S op credit u ∧
      cost+credit≤cr+chartFactor C*logBudget S.card ∧
      (HullProgram.IsQuery op → credit = cr ∧ cost≤chartFactor C*logBudget S.card) := by
    obtain ⟨u,run,rest⟩ := dispatcher_runs op ht go
    have paid := query_arithmetic C S.card
    exact ⟨u,cr,_,run,rest,by omega,fun _ => ⟨rfl,paid⟩⟩
  cases op with
  | insert p =>
    obtain ⟨credit,cost,pay,go⟩ := edit_ready P h false s p rep leg arg
    have route : ∀ z : OuterMem K F, z.base=s.base → ∃ u,
        (selectOp (editProgram P false) (editProgram P true) (queryProgram P.toKernel true)
          (queryProgram P.toKernel false) (.insert p)).Runs z u cost (C*(1+S.card)) ∧ Post I S (.insert p) credit u := go
    obtain ⟨u,run,post⟩ := dispatcher_runs (.insert p) tag route
    exact ⟨u,credit,_,run,post,pay,fun e => False.elim e⟩
  | delete p =>
    obtain ⟨credit,cost,pay,go⟩ := edit_ready P h true s p rep leg arg
    have route : ∀ z : OuterMem K F, z.base=s.base → ∃ u,
        (selectOp (editProgram P false) (editProgram P true) (queryProgram P.toKernel true)
          (queryProgram P.toKernel false) (.delete p)).Runs z u cost (C*(1+S.card)) ∧ Post I S (.delete p) credit u := go
    obtain ⟨u,run,post⟩ := dispatcher_runs (.delete p) tag route
    exact ⟨u,credit,_,run,post,pay,fun e => False.elim e⟩
  | extreme p =>
    apply queries _ tag
    intro z hz
    obtain ⟨u,a,run,pres,out,valid⟩ := extreme_outer (h.vertical S cr) (hz ▸ arg) (hz ▸ rep)
    have sz : z.size=s.size := congrArg (fun b : Memory K F => b.heap.keys.card) hz
    exact ⟨u,run.mono le_rfl (by omega),pres,a,out,valid⟩
  | tangent p | neighbor p =>
    apply queries _ tag
    intro z hz
    obtain ⟨u,a,run,pres,out,t,n⟩ := boundary_outer (h.vertical S cr) (h.contact S cr) (hz ▸ arg) (hz ▸ rep)
    have sz : z.size=s.size := congrArg (fun b : Memory K F => b.heap.keys.card) hz
    exact ⟨u,run.mono le_rfl (by omega),pres,a,out,by first | exact t | exact n leg⟩

end DCH.Primal.Physical
