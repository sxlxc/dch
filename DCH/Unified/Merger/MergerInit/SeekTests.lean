module

public import DCH.Unified.Merger.MergerInit.SeekLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Sweep
open DCH.Perturb.Sparse.Physical (encode)

open Machine Ray

def merge (d : Bool) : Step 16 10 :=
  if d then .ifEq 12 14 (.seq (.const 1 12) (.ifEq 13 12 (.clear 13) (.copy 14 13))) (.copy 14 13)
  else .ifEq 12 14 .skip (.clear 13)

def probeCode (b : Ports) (d : Bool) (a z : R) :=
  seq (compareX b.cur 0 13) (seq (orient a z b.cur 12) (lift ((merge d).toRoutine 15)))

variable {s : Mem} {p a z : TaggedPoint} {b : Ports}

theorem mid_check (pt : point s.heap (s.reg 0) p) :
    Check mid (fun q => cmp q p == .lt) (compareX mid.cur 0 13) s := by
  intro u heap low ctx q h
  have at0 : point u.heap (u.reg 0) p := by rw [heap,low 0 (by decide)];exact pt
  refine ⟨_,(compareX_runs 13 h at0).mono (by unfold checkCost;omega) le_rfl,
    ⟨rfl,by intro i _ ne;simp [Store.put,ne]⟩,?_⟩
  simp +decide [Store.put,ctx.lt,value_inj]

theorem merge_runs (d : Bool) (x y : Ordering) (l : s.reg 14 = value .lt) :
    let v := (s.put 13 (value x)).put 12 (value y)
    ∃ t, Run (lift ((merge d).toRoutine 15)) v t 5 v.size ∧ Fixed s t ∧
      (t.reg 13 = t.reg 14 ↔ (if d then x != .gt || y != .lt else x == .lt && y == .lt) = true) := by
  let v := (s.put 13 (value x)).put 12 (value y)
  let u := if d && y == .lt then v.put 12 (value .gt) else v
  let t := if d then u.put 13 (if x == .gt && y == .lt then .nil else value .lt)
    else if y == .lt then u else u.put 13 .nil
  have ev : (merge d).exec v = some t := by
    cases d <;> cases x <;> cases y <;>
      norm_num [merge,Step.exec,v,t,u,Store.put,l,value,encode]
  refine ⟨t,?_,?_,?_⟩
  · cases d
    · exact (bank (Step.sound _ _ ev).1).mono (by decide) le_rfl
    exact bank (Step.sound _ _ ev).1
  · constructor
    · unfold t u v;split_ifs <;> rfl
    intro i h k
    unfold t u v;split_ifs <;> simp [Store.put,h,k]
  cases d <;> cases x <;> cases y <;> norm_num [v,t,u,Store.put,l,value,encode]

private theorem compare_budget (x y : ℕ) : x+15+1+(y+21+1+5) ≤ y+x+45 := by omega

private theorem combine (q a z : TaggedPoint) (d : Bool) :
    (if d then cmp q (if d then z else a) != .gt || turn a z q != .lt
      else cmp q (if d then z else a) == .lt && turn a z q == .lt) = test d a z q := by
  unfold test before
  split <;> simp only [*]

theorem probe_check (d : Bool) (i j : R) (il : i ≤ 2) (jl : j ≤ 2)
    (x : point s.heap (s.reg i) a) (y : point s.heap (s.reg j) z)
    (o : point s.heap (s.reg 0) (if d then z else a)) :
    Check b (test d a z) (probeCode b d i j) s := by
  intro u heap low ctx q h
  have at0 : point u.heap (u.reg 0) (if d then z else a) := by rw [heap,low 0 (by decide)];exact o
  let v := u.put 13 (value (cmp q (if d then z else a)))
  have a0 : point v.heap (v.reg i) a := by
    have ne : i ≠ 13 := by change i.val ≤ 2 at il;simp [Fin.ext_iff];omega
    simpa [v,Store.put,ne,low i il,heap] using x
  have b0 : point v.heap (v.reg j) z := by
    have ne : j ≠ 13 := by change j.val ≤ 2 at jl;simp [Fin.ext_iff];omega
    simpa [v,Store.put,ne,low j jl,heap] using y
  have q0 : point v.heap (v.reg b.cur) q := by
    have ne : b.cur ≠ 13 := by
      have hi : b.prev.val ≤ 7 := b.hi
      have n := b.next
      simp [Fin.ext_iff];omega
    simpa [v,Store.put,ne] using h
  obtain ⟨t,go,save,flag⟩ := merge_runs d (cmp q (if d then z else a)) (turn a z q) ctx.lt
  refine ⟨t,((compareX_runs 13 h at0).then ((orient_runs 12 a0 b0 q0).then go)).mono
    (compare_budget _ _) (max_le le_rfl (max_le le_rfl le_rfl)),save,?_⟩
  rw [combine] at flag
  exact flag

end Sweep
end DCH.Unified.Merger.MergerInit
