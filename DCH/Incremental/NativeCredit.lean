module

public import DCH.Incremental.AddPointMachine
public import DCH.Incremental.Credit
import Mathlib.Tactic

/-! Amortized instruction and peak-space bounds for native upper-chain
insertion, including all hidden vertices erased in one update. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.AddPointMachine
open PointerMachine RBTree RBNode Columns.TreeMachine NeighborPayload Kinetic Rebuild
open scoped Classical

theorem height_log (n : ℕ) : heightLimit n ≤ 7*logBudget n := by
  have h := Nat.log_le_clog 2 (n+4)
  rw [←Nat.log2_eq_log_two] at h
  have up := logBudget_twice (n:=n+1) (m:=n+3) (by omega)
  have more := logBudget_twice (n:=n) (m:=n+1) (by omega)
  have lg : (n+4).log2≤logBudget (n+3) := by change _ ≤ 1+Nat.clog 2 (n+4);omega
  have pos : 1≤logBudget n := Nat.le_add_right ..
  unfold heightLimit;omega

def factor := 7*insertRate
def potential (T : Incremental.Tree) (n : ℕ) := factor*searchBank n T.size

theorem native_account {T S} (rep : Rep T S) (p : Point) (fresh : p∉S) :
    let k := removed T S p
    insertRate*heightLimit S.card*(k+1)+potential (addPoint T p).1 (S.card+1) ≤
      potential T S.card+26*factor*logBudget S.card := by
  let k := removed T S p
  have amort : k*logBudget S.card+searchBank (S.card+1) (addPoint T p).1.size≤searchBank S.card T.size+12*logBudget (S.card+1) := by
    apply bank_edit rep.size_le
    · by_cases out : p∉upperClosure S
      · simpa [k,removed,out] using (publish_account rep fresh).1
      · simp [k,removed,out]
    · by_cases out : p∉upperClosure S
      · simpa [k,removed,out,addPoint,(bracket_correct rep p).mpr out] using (publish_account rep fresh).2.1
      · simp [k,removed,out,addPoint,mt (bracket_correct rep p).mp out]
  have hl := Nat.mul_le_mul_right (k+1) (Nat.mul_le_mul_left insertRate (height_log S.card))
  have bank := Nat.mul_le_mul_left factor amort
  have next := logBudget_twice (n:=S.card) (m:=S.card+1) (by omega)
  have positive : 1≤logBudget S.card := Nat.le_add_right 1 _
  have next' := Nat.mul_le_mul_left (12*factor) (show logBudget (S.card+1)≤2*logBudget S.card by omega)
  change insertRate*heightLimit S.card*(k+1)+factor*searchBank (S.card+1) (addPoint T p).1.size≤_
  unfold potential
  rw [show insertRate*(7*logBudget S.card)=factor*logBudget S.card by unfold factor;ring] at hl
  nlinarith only [hl,bank,next',Nat.zero_le (factor*logBudget S.card)]

/-- The same resident tree supports another insertion or either query.
Starting at the empty index, each input increases peak storage by at
most six rows and increases the payload catalog by at most three. -/
theorem insert_runs {ids read t S} (s : Work) (p : Point) (chain : Chain s.heap ids read t)
    (rep : Rep (contents read t) S) (fresh : p∉S) (ptr : s.reg 0=root t) (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2) :
    ∃ u w js g cost,step.Runs s u cost (s.size+6) ∧ u.reg 0=root w ∧ Change s.heap ids read t u.heap js g w ∧
      Rep (contents g w) (insert p S) ∧ js.card ≤ ids.card+3 ∧
      cost+potential (contents g w) (insert p S).card≤potential (contents read t) S.card+26*factor*logBudget S.card := by
  obtain ⟨u,w,js,g,run,rt,state,val,cap⟩ := step_runs s p chain rep fresh ptr x y
  refine ⟨u,w,js,g,_,run,rt,state,val ▸ addPoint_correct rep fresh,cap,?_⟩
  rw [val,Finset.card_insert_of_notMem fresh]
  exact native_account rep p fresh

end DCH.Incremental.AddPointMachine
