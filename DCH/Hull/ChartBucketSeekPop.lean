module

public import DCH.Hull.ChartBucketSeekDispatch
import Mathlib.Tactic

/-! Recover a parent from the generated return stack. The physical
arity determines whether this is a split. Both the ordinary pack count
and the right split count are computed by scalar instructions. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open HierarchySeekMachine (Handles Stack frameRow)
open Split.Log (Mem Code pin high)
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

def pop : Split.Log.Code := ops [
    .read 28 0 45,.read 28 1 40,.read 28 2 55,.read 28 3 56,
    .assignment (.constant 1 41),.assignment (.arithmetic .add 40 41 40),
    .assignment (.arithmetic .sub 40 26 48),.assignment (.arithmetic .add 26 26 41)]
def check : Comparison 63 := .less 41 40

structure Popped (addr : Handles) (s t : Split.Log.Mem) (g : ℕ) (f : HierarchySeekMachine.Frame) (fs : List HierarchySeekMachine.Frame) : Prop where
  same : t.heap=s.heap
  page : t.reg 45=.ptr (addr (f.height+1) f.tree)
  arity : t.reg 40=.scalar ((f.tree.2.arity+1:ℕ):ℝ)
  degree : t.reg 26=.scalar (g:ℝ)
  right : 2*g≤f.tree.2.arity → t.reg 48=.scalar ((f.tree.2.arity+1-g:ℕ):ℝ)
  full : check.target t=some (decide (2*g≤f.tree.2.arity))
  zipper : PageEditMachine.Frames (addr f.height) (Arena.project t.heap) (t.reg 55) f.focus.path
  rest : Stack addr (Arena.project t.heap) (t.reg 56) fs
  keep : ∀j : Fin 63,j≠45 → j≠40 → j≠41 → j≠48 → j≠55 → j≠56 → t.reg j=s.reg j

theorem pop_runs (s : Split.Log.Mem) {g : ℕ} {addr : Handles} {f : HierarchySeekMachine.Frame} {fs : List HierarchySeekMachine.Frame}
    (degree : s.reg 26=.scalar (g:ℝ)) (stack : Stack addr (Arena.project s.heap) (s.reg 28) (f::fs)) :
    ∃t,(pop.code 62).Runs s t 16 s.size ∧ Popped addr s t g f fs := by
  generalize h : s.reg 28=w at stack
  cases stack with
  | @cons a _ _ y tail rd zip rest =>
    obtain ⟨row,hit,eq⟩ := LeafPage.Numeric.physical rd
    let r := addr (f.height+1) f.tree
    let n := f.tree.2.arity
    have page : row 0=.ptr r := congrFun eq 0
    have arity : row 1=.scalar (n:ℝ) := congrFun eq 1
    have path : row 2=y := congrFun eq 2
    have next : row 3=tail := congrFun eq 3
    let u := (((s.put 45 (.ptr r)).put 40 (.scalar (n:ℝ))).put 55 y).put 56 tail
    let v := (u.put 41 (.scalar 1)).put 40 (.scalar ((n:ℝ)+1))
    let t := (v.put 48 (.scalar ((n:ℝ)+1-g))).put 41 (.scalar ((g:ℝ)+g))
    have exec : pop.exec s=some t := by
      simp [pop,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,
        h,hit,page,arity,path,next,degree,t,v,u]
    have keep (j : Fin 63) (a : j≠45) (b : j≠40) (c : j≠41) (d : j≠48) (e : j≠55) (f' : j≠56) :
        t.reg j=s.reg j := by simp [t,v,u,Store.put,a,b,c,d,e,f']
    have count : t.reg 40=.scalar ((n+1:ℕ):ℝ) := by simp [t,v,Store.put]
    have twice : t.reg 41=.scalar ((2*g:ℕ):ℝ) := by simp [t,Store.put,two_mul]
    refine ⟨t,(pop.sound 62 exec).1.mono (by decide) le_rfl,rfl,?_,count,
      (keep 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans degree,
      ?_,?_,?_,?_,keep⟩
    · simp [t,v,u,Store.put,r]
    · intro ge
      have le : g≤n+1 := by unfold n;omega
      change t.reg 48=.scalar ((n+1-g:ℕ):ℝ)
      simp [t,Store.put,Nat.cast_sub le]
    · simp only [check,Comparison.target,twice,count]
      simp [n];norm_cast;omega
    · rw [show t.reg 55=y by simp [t,v,u,Store.put]];exact zip
    · rw [show t.reg 56=tail by simp [t,v,u,Store.put]];exact rest

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
