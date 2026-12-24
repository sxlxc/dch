module
public import DCH.Unified.Merger.DisjointCoreCreate.ScanChoose
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

namespace Sweep
variable {s : Mem} {h : Heap} {xs ys : List Loc}

def run := loop 2 8 body

theorem run_aux (n : ℕ) (bound : 2*xs.length + ys.length ≤ n)
    (a : At s h xs ys) (ok : Valid h xs ys) :
    ∃ t out, Run run s t ((rate+2)*n+1) s.size ∧ At t h [] out ∧ Valid h [] out ∧
      result xs ys = out.map Loc.point ∧ out ⊆ xs ++ ys := by
  induction n using Nat.strong_induction_on generalizing s xs ys with
  | h n ih =>
    cases xs with
    | nil =>
      have z : s.reg 2 = s.reg 8 := a.input.trans a.nil.symm
      exact ⟨s,ys,(MergerInit.Machine.done z).mono (by omega) le_rfl,a,ok,rfl,List.Subset.refl _⟩
    | cons x xs =>
      have ne : s.reg 2 ≠ s.reg 8 := by simp [a.input,a.nil,first,front,optPtr]
      obtain ⟨u,us,vs,go,mid,valid,same,sub,lt⟩ := progress a ok
      obtain ⟨t,out,rest,post,final_,eq,inc⟩ := ih _ (lt.trans_le bound) le_rfl mid valid
      have le := Nat.mul_le_mul_left (rate+2) (Nat.succ_le_of_lt (lt.trans_le bound))
      rw [Nat.mul_succ] at le
      have sz := mid.size.trans a.size.symm
      exact ⟨_,_,(more ne go rest).mono (by omega) (by omega),post,final_,
        same.trans eq,fun _ m => sub (inc m)⟩

theorem result_eq (xs : List Loc) :
    result xs.reverse [] = CertRefine.PerturbBridge.scan (xs.map Loc.point) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,CertRefine.PerturbBridge.scan,← ih]
    simp [result,List.foldl_append]

def program := seq (lift (rConst (-1) 7)) run

theorem program_runs (a : Merge.At s h [] [] xs.reverse) (ok : Valid h xs.reverse []) :
    ∃ t out, Run program s t ((rate+2)*(2*xs.length)+3) s.size ∧
      At t h [] out ∧ Valid h [] out ∧
      out.map Loc.point = CertRefine.PerturbBridge.scan (xs.map Loc.point) ∧ out ⊆ xs := by
  let u := s.put 7 (.scalar (-1))
  have start : At u h xs.reverse [] :=
    ⟨a.heap,by simp +decide [u,Store.put,a.stack],by simp +decide [u,Store.put,a.right],
      by simp +decide [u,Store.put,a.nil],by simp [u,Store.put,value,DCH.Perturb.Sparse.Physical.encode]⟩
  obtain ⟨t,out,go,post,valid,same,sub⟩ := run_aux (2*xs.length) (by simp) start ok
  have one : Run (lift (rConst (-1) 7)) s u 1 s.size := bank (rConst_runs ..)
  rw [result_eq] at same
  exact ⟨_,_,(one.then go).mono (by omega) (max_le le_rfl le_rfl),post,valid,same.symm,
    fun _ m => by simpa using sub m⟩

end Sweep

end DCH.Unified.Merger.DisjointCoreCreate
