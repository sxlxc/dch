module

public import DCH.Hull.ChartBucketCarryShelf
import Mathlib.Tactic

/-! Pop the next physical page and convert a returned pair into
splice arguments. The old descriptor is the left result of the
preceding split. Neither its address nor the arity is an input oracle. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open PageEditMachine (Ref Kept)
open NavigationBuildMachine (Bounds)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open NavigationRepairFocus (prior following)
open NavigationPublishSplit (available Published)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

open Merger.Physical.BridgeCode (Script Atom ops)
open Split.Log (Mem)

def adjust : Split.Log.Code := ops [
    .read 28 0 45,.read 28 1 40,.read 28 3 28,.assignment (.copy 1 0),
    .assignment (.constant 1 41),.assignment (.arithmetic .add 40 41 40),
    .assignment (.arithmetic .sub 40 26 48),.assignment (.arithmetic .add 26 26 41)]

structure Pointers (s : Split.Log.Mem) (g : ℕ) (w : Word) (d e : ℕ) : Prop where
  left : s.reg 1=.ptr d
  right : s.reg 2=.ptr e
  degree : s.reg 26=.scalar (g:ℝ)
  path : s.reg 28=w

structure Args (s : Split.Log.Mem) (g r n d e : ℕ) : Prop where
  page : s.reg 45=.ptr r
  cursor : s.reg 0=.ptr d
  left : s.reg 1=.ptr d
  right : s.reg 2=.ptr e
  degree : s.reg 26=.scalar (g:ℝ)
  arity : s.reg 40=.scalar ((n+1:ℕ):ℝ)
  count : 2*g≤n → s.reg 48=.scalar ((n+1-g:ℕ):ℝ)
  test : check.target s=some (decide (2*g≤n))

def Header (h : Rows 6) (w : Word) (r n : ℕ) (tail : Word) :=
  ∃i row,w=.ptr i ∧ h.lookup i=some row ∧ row 0=.ptr r ∧ row 1=.scalar (n:ℝ) ∧ row 3=tail

theorem Header.mono {h k r n w tail} (old : Header h w r n tail) (keep : Preserves h k) :
    Header k w r n tail := by
  obtain ⟨i,row,eq,hit,rest⟩ := old
  exact ⟨i,row,eq,keep _ _ hit,rest⟩

theorem Header.project {h k r n w tail} (old : Header h w r n tail)
    (keep : Kept (Arena.project h) (Arena.project k)) : Header k w r n tail := by
  obtain ⟨i,row,eq,hit,x,y,z⟩ := old
  obtain ⟨v,rd,fields⟩ := LeafPage.Numeric.physical (keep _ _ (LeafPage.data hit))
  have same (j : Fin 4) : v (Fin.castAdd 2 j)=row (Fin.castAdd 2 j) := congrFun fields j
  exact ⟨i,v,eq,rd,(same 0).trans x,(same 1).trans y,(same 3).trans z⟩

theorem of_stack {h : Rows 6} {addr w f fs} (s : HierarchySeekMachine.Stack addr (Arena.project h) w (f::fs)) :
    ∃tail,Header h w (addr (f.height+1) f.tree) f.tree.2.arity tail ∧
      HierarchySeekMachine.Stack addr (Arena.project h) tail fs := by
  cases s with
  | cons rd _ next =>
    obtain ⟨row,hit,eq⟩ := LeafPage.Numeric.physical rd
    exact ⟨_,⟨_,row,rfl,hit,congrFun eq 0,congrFun eq 1,congrFun eq 3⟩,next⟩

variable {w tail : Word} {r n g d e : ℕ}
theorem adjust_runs (s : Split.Log.Mem) (ptr : Pointers s g w d e) (head : Header s.heap w r n tail) :
    ∃t,(adjust.code 62).Runs s t 16 s.size ∧ Args t g r n d e ∧
      t.heap=s.heap ∧ t.reg 28=tail ∧ t.reg 57=s.reg 57 := by
  obtain ⟨i,row,rfl,hit,page,arity,next⟩ := head
  let u := (((s.put 45 (.ptr r)).put 40 (.scalar (n:ℝ))).put 28 tail).put 0 (.ptr d)
  let v := (u.put 41 (.scalar 1)).put 40 (.scalar ((n:ℝ)+1))
  let t := (v.put 48 (.scalar ((n:ℝ)+1-g))).put 41 (.scalar ((g:ℝ)+g))
  have exec : adjust.exec s=some t := by
    simp [adjust,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,
      ptr.path,hit,page,arity,next,ptr.degree,ptr.left,t,v,u]
  have count : t.reg 40=.scalar ((n+1:ℕ):ℝ) := by simp [t,v,Store.put]
  have twice : t.reg 41=.scalar ((2*g:ℕ):ℝ) := by simp [t,Store.put,two_mul]
  refine ⟨t,(adjust.sound 62 exec).1.mono (by decide) le_rfl,
    ⟨?_,?_,?_,?_,?_,count,?_,?_⟩,rfl,?_,?_⟩
  · simp [t,v,u,Store.put]
  · simp [t,v,u,Store.put]
  · simpa [t,v,u,Store.put] using ptr.left
  · simpa [t,v,u,Store.put] using ptr.right
  · simpa [t,v,u,Store.put] using ptr.degree
  · intro ge
    have le : g≤n+1 := by omega
    simp [t,Store.put,Nat.cast_sub le]
  · simp only [check,Comparison.target,twice,count]
    simp;norm_cast;omega
  · simp [t,v,u,Store.put]
  · simp [t,v,u,Store.put]

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
