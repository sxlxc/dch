module

public import DCH.Hull.ChartBucketRisePatchCascadeLogQueue
import Mathlib.Tactic

/-! Register relocation for a routine with an auxiliary output bank. Only the chart registers move. The appended words stay in their own bank. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

namespace Terminal.Mutable.Relocate
variable {R L F size : ℕ}
def append (f : Fin R ↪ Fin L) (size : ℕ) : Fin (R+size) ↪ Fin (L+size) where
  toFun := Fin.addCases (fun i => Fin.castAdd size (f i)) (Fin.natAdd L)
  inj' := by
    intro a b
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> simp
    all_goals intro e;have := congrArg Fin.val e;simp at this;omega

theorem gather (f : Fin R ↪ Fin L) (s : PointerMachine.Store L F) (old : Fin size → Word) :
    RegisterMap.gather (append f size) (s.extend old)=(RegisterMap.gather f s).extend old := by
  unfold RegisterMap.gather Store.extend
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [append]

theorem apply {m peak : ℕ} {s : PointerMachine.Store L F} {t : PointerMachine.Store R F}
    {old result : Fin size → Word} {P : Routine (R+size) F}
    (f : Fin R ↪ Fin L)
    (go : P.Runs ((RegisterMap.gather f s).extend old) (t.extend result) m peak) :
    ∃v, (RegisterMap.program P (append f size)).Runs (s.extend old) (v.extend result) m peak ∧
      RegisterMap.gather f v=t := by
  rw [←gather] at go
  let y := RegisterMap.store (append f size) (s.extend old).reg (t.extend result)
  have run := RegisterMap.runs P (append f size) (s.extend old).reg go
  rw [RegisterMap.store_gather] at run
  have eq : RegisterMap.gather (append f size) y=t.extend result := RegisterMap.gather_store ..
  refine ⟨y.base,?_,?_⟩
  · have same := congrArg (fun h : PointerMachine.Store (R+size) F => h.extra) eq
    have kept : (y.base (R:=L) (K:=size)).extend result=y := by
      convert (PointerMachine.Store.extend_base (R:=L) (K:=size) y) using 2
      funext i
      simpa [RegisterMap.gather,Store.extra,Store.extend,append] using (congrFun same i).symm
    rw [kept];exact run
  have out := congrArg (fun h : PointerMachine.Store (R+size) F => h.base) eq
  rw [Store.base_extend] at out
  rw [←out]
  simp [Store.base,RegisterMap.gather,append,Function.comp_def]

end Terminal.Mutable.Relocate
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
