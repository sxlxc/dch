module

public import DCH.Hull.ChartBucketRiseTreeCall
import Mathlib.Tactic

/-! The actual first pop returns the pointer to the remaining owned path.
Every older header and inner path can now be kept in the external frame
during the bottom replacement. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open HierarchySeekMachine (Handles Stored descent)
open BucketMemory.Native.Historical (Preserves SideAt)
open Registry.Native (fresh)
open scoped Classical
open PairPage (identical)
open HierarchySeekMachine.Headers (Managed)
open HierarchySeekMachine (frameRow)
open Merger.Physical.BridgeCode (Script Atom ops)
open PairPage (mask mask_project mask_lookup)
open scoped Classical

variable {b u : Split.Log.Mem} {h : Rows 4} {current arity a g : ℕ} {y tail : Word}

private theorem read_pop (s : Split.Log.Mem)
    (pass : PageEditMachine.Kept h (Arena.project s.heap)) (hptr : s.reg 28=.ptr a)
    (rd : h.lookup a=some (frameRow current arity y tail)) (degree : s.reg 26=.scalar (g:ℝ)) :
    ∃t,(pop.code 62).Runs s t pop.cost s.size ∧ t.reg 55=y ∧ t.reg 56=tail := by
  obtain ⟨row,hit,eq⟩ := LeafPage.Numeric.physical (pass _ _ rd)
  let r := current
  let n := arity
  have page : row 0=.ptr r := congrFun eq 0
  have arity : row 1=.scalar (n:ℝ) := congrFun eq 1
  have path : row 2=y := congrFun eq 2
  have next : row 3=tail := congrFun eq 3
  let u := (((s.put 45 (.ptr r)).put 40 (.scalar (n:ℝ))).put 55 y).put 56 tail
  let v := (u.put 41 (.scalar 1)).put 40 (.scalar ((n:ℝ)+1))
  let t := (v.put 48 (.scalar ((n:ℝ)+1-g))).put 41 (.scalar ((g:ℝ)+g))
  have exec : pop.exec s=some t := by
    simp [pop,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,
      hptr,hit,page,arity,path,next,degree,t,v,u]
  exact ⟨t,(pop.sound 62 exec).1,by simp [t,v,u,Store.put],by simp [t,v,u,Store.put]⟩

variable {c : Config} {x : Leaf} {k : ℕ} {t : Sentinels.Symbolic.Tree (k+1)}
    {before mid afterW : Full} {extra : Fin 16→Word} {own : Rows 6}
    {f : Record} {fs : List Record}

theorem SearchStack.pending (st : SearchStack c x k t before mid afterW extra u)
    (own_ : own.keys ⊆ before.heap.keys)
    (keep : Preserves (mask mid.heap own.keys) afterW.heap)
    (degree_ : afterW.reg (NavigationRoute.port 26)=.scalar (g:ℝ))
    (path : frames c x (k+1) t=f::fs) :
    Managed (Locate.addr c) (Arena.project (mask mid.heap own.keys))
      (Insert.insert (fresh before.heap) before.heap.keys) (u.reg 56) fs := by
  let old := Insert.insert (fresh before.heap) before.heap.keys
  have moved : Managed (Locate.addr c) (Arena.project (mask mid.heap own.keys)) old
      (mid.reg (NavigationRoute.port 28)) (f::fs) := by
    rw [←path,mask_project]
    apply st.raw.shift (fun _ _ hi => hi)
    intro j _ off
    have notOwn : j∉own.keys := fun hj => off (Finset.mem_insert_of_mem (own_ hj))
    simp [mask_lookup,notOwn]
  let a := take afterW extra
  let z := onEntry a
  have init : prepare.exec a=some z := by
    simp [prepare,ops,Script.exec,Atom.exec,Assignment.eval,z,onEntry,Store.put]
  have at_ : z.reg 28=mid.reg (NavigationRoute.port 28) := by
    rw [←st.saved,←take_reg afterW extra 28]
    rfl
  have d : z.reg 26=.scalar (g:ℝ) := by
    rw [←degree_,←take_reg afterW extra 26]
    rfl
  rw [←at_] at moved
  generalize head : z.reg 28=w at moved
  cases moved with
  | cons free rd _ _ rest =>
    obtain ⟨v,run,_,end_⟩ := read_pop z (NavigationSpliceRepack.projected keep) head rd d
    rw [identical st.call (Routine.seq_runs 62 (prepare.sound 62 init).1 run),end_]
    exact rest.shift (fun _ _ hit => Finset.mem_insert_of_mem (Finset.mem_union_right _ hit)) (fun _ _ _ => rfl)

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
