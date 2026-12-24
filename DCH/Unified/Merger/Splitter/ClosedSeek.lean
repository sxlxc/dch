module
public import DCH.Unified.Merger.Splitter.ClosedCode
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.ClosedTree
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut CertRefine
open OracleArray.ProbeTree ProtectedSearch
open scoped Classical

structure Keep (n : ℕ) (s t : Mem) : Prop where
  heap : t.heap = s.heap
  reg : ∀ i : Fin 32, i.val < n ∨ 24 ≤ i.val → t.reg i = s.reg i

variable {s t u : Mem} {n m : ℕ}
theorem Keep.trans (x : Keep n s t) (y : Keep m t u) (h : n ≤ m) : Keep n s u :=
  ⟨y.heap.trans x.heap,fun i hi => (y.reg i (by omega)).trans (x.reg i hi)⟩
theorem Keep.size (x : Keep n s t) : t.size = s.size := by rw [Store.size,x.heap];rfl

def advanceOp := ops [.micro (forward 11 11),.ar .add 10 28 10,.ar .add 10 10 15,.ar .add 15 28 15]
def retreatOp := ops [.micro (.read 13 prevField 13),.ar .sub 12 28 12]
def advanceLoop := Routine.repeatWhile (.less 15 14) 27 advanceOp.code
def retreatLoop := Routine.repeatWhile (.less 14 12) 27 retreatOp.code

variable {xs : List Item} {i j g : ℕ}

theorem advance_runs {s : Mem} {i : ℕ} (d : DLLAt s.heap (xs.map Item.addr))
    (lo : i ≤ j) (hi : j ≤ xs.length) (end_ : 2*j ≤ g ∧ g ≤ 2*j+1)
    (atI : s.reg 10 = num i) (finger : s.reg 11 = ptr xs i)
    (goal : s.reg 14 = num g) (cur : s.reg 15 = num (2*i+1))
    (left : s.reg 24 = firstPtr xs) (nil : s.reg 27 = .nil) (one : s.reg 28 = .scalar 1) :
    ∃ t, advanceLoop.Runs s t (10*(j-i)+1) s.size ∧ Keep 10 s t ∧
      t.reg 10 = num j ∧ t.reg 11 = ptr xs j := by
  by_cases e : i = j
  · subst j
    have stop : (Comparison.less 15 14).target s = some false := by
      simp [Comparison.target,cur,goal,num]
      norm_cast;omega
    exact ⟨s,(Routine.while_done stop).mono (by omega) le_rfl,⟨rfl,fun _ _ => rfl⟩,atI,finger⟩
  have go : (Comparison.less 15 14).target s = some true := by
    simp [Comparison.target,cur,goal,num]
    norm_cast;omega
  let v := (((s.put 11 (ptr xs (i+1))).put 10 (num (i+1))).put 15 (num (2*(i+1)))).put 15 (num (2*(i+1)+1))
  have fv := forward_runs (y:=11) d (lo.trans hi) finger left nil
  have run : advanceOp.code.Runs s v 8 s.size := by
    apply Op.sound
    simp +decide [advanceOp,ops,Op.eval,fv,Assignment.eval,Store.put,one,atI,v,num,Arithmetic.eval,two_mul]
  have keep : Keep 10 s v := by
    refine ⟨rfl,fun k hk => ?_⟩
    simp [v,Store.put,Function.update_of_ne (show k ≠ 15 by omega),
      Function.update_of_ne (show k ≠ 10 by omega),Function.update_of_ne (show k ≠ 11 by omega)]
  obtain ⟨t,r,h,a,b⟩ := advance_runs (s:=v) (i:=i+1) d (by omega) hi end_
    (by simp +decide [v,Store.put]) (by simp +decide [v,Store.put])
    (by simp +decide [v,Store.put,goal]) (by simp [v,Store.put])
    ((keep.reg 24 (by decide)).trans left) ((keep.reg 27 (by decide)).trans nil)
    ((keep.reg 28 (by decide)).trans one)
  exact ⟨t,(Routine.while_step go run r).mono (by omega) (by rw [keep.size];simp),
    keep.trans h le_rfl,a,b⟩
termination_by j-i
decreasing_by omega

theorem retreat_runs {s : Mem} {i : ℕ} (d : DLLAt s.heap (xs.map Item.addr))
    (lo : j ≤ i) (hi : i ≤ xs.length) (pos : 0 < j ∨ i = 0)
    (atI : s.reg 12 = num i) (finger : s.reg 13 = ptr xs i)
    (goal : s.reg 14 = num j) (one : s.reg 28 = .scalar 1) :
    ∃ t, retreatLoop.Runs s t (5*(i-j)+1) s.size ∧ Keep 12 s t ∧
      t.reg 12 = num j ∧ t.reg 13 = ptr xs j := by
  by_cases e : i = j
  · subst j
    have stop : (Comparison.less 14 12).target s = some false := by
      simp [Comparison.target,atI,goal,num]
    exact ⟨s,(Routine.while_done stop).mono (by omega) le_rfl,⟨rfl,fun _ _ => rfl⟩,atI,finger⟩
  have go : (Comparison.less 14 12).target s = some true := by
    simp [Comparison.target,atI,goal,num];omega
  let v := (s.put 13 (ptr xs (i-1))).put 12 (num (i-1))
  obtain ⟨_,_,p,l,_,pr⟩ := links d (by omega : 0 < i) hi
  have run : retreatOp.code.Runs s v 3 s.size := by
    apply Op.sound
    simp +decide [retreatOp,ops,Op.eval,Step.exec,finger,p,l,pr (by omega),Assignment.eval,
      Store.put,one,atI,v,num,Arithmetic.eval,Nat.cast_sub (by omega : 1 ≤ i)]
  have keep : Keep 12 s v := by
    refine ⟨rfl,fun k hk => ?_⟩
    simp [v,Store.put,Function.update_of_ne (show k ≠ 12 by omega),
      Function.update_of_ne (show k ≠ 13 by omega)]
  obtain ⟨t,r,h,a,b⟩ := retreat_runs (s:=v) (i:=i-1) d (by omega : j ≤ i-1) (by omega)
    (by omega) (by simp [v,Store.put]) (by simp +decide [v,Store.put])
    (by simp +decide [v,Store.put,goal]) ((keep.reg 28 (by decide)).trans one)
  exact ⟨t,(Routine.while_step go run r).mono (by omega) (by rw [keep.size];simp),
    keep.trans h le_rfl,a,b⟩
termination_by i-j
decreasing_by omega

end DCH.Unified.Merger.Splitter.ClosedTree
