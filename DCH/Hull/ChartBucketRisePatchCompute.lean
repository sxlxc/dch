module

public import DCH.Hull.ChartBucketRiseTreeCall
import all DCH.Parametric.PageEditMachine
import Mathlib.Tactic

/-! Reuse the separator arithmetic of PageEditMachine, stopping before the
two allocating instructions. The numeric fork and its private descriptor
can be rewritten at their old addresses. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys (Page Item Key)
open Sentinels.Symbolic.RecordKeys
open BTree.Addressed.DirectoryMachine (row)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open PageEditMachine (Kept Ref keyRow descRow)
open QueryPageMachine (separator endpoint midpoint)
open PageKeyMachine (KeyAt CutAt)
open scoped Classical

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {l r : Page α} {h k : Rows 4} {i j d n hd left right a b x y z u v w : ℕ}


open PageEditMachine (compute)

theorem compute_exec (s : PageEditMachine.Mem) (lo hi lv rv inner other : ℕ) (A B : BTree.Addressed.DirectoryMachine.Ratio)
    (lp : s.reg 0=.ptr a) (rp : s.reg 1=.ptr b)
    (lhead : s.heap.lookup a=some (descRow lo inner lv))
    (rhead : s.heap.lookup b=some (descRow other hi rv))
    (lhi : s.heap.lookup inner=some (keyRow A))
    (rlo : s.heap.lookup other=some (keyRow B)) :
    ∃t,compute.exec s=some t ∧ t.heap=s.heap ∧ t.reg 2=.ptr lo ∧ t.reg 3=.ptr hi ∧
      t.reg 4=.ptr lv ∧ t.reg 5=.ptr rv ∧
      t.reg 8=.scalar (QueryPageMachine.decodedRatio (midpoint A B)).num ∧
      t.reg 9=.scalar (QueryPageMachine.decodedRatio (midpoint A B)).den := by
  let m := ((((((((((s.put 2 (.ptr lo)).put 3 (.ptr hi)).put 4 (.ptr lv)).put 5 (.ptr rv)).put
    6 (.ptr inner)).put 7 (.ptr other)).put 8 (.scalar A.num)).put 9 (.scalar A.den)).put
    10 (.scalar B.num)).put 11 (.scalar B.den)).put 15 .nil
  have pre : PageEditMachine.prepare.exec s=some m := by
    simp [PageEditMachine.prepare,ops,Script.exec,Atom.exec,Assignment.eval,m,Store.put,Function.update,lp,rp,lhead,rhead,
      lhi,rlo,descRow,keyRow,BTree.Addressed.DirectoryMachine.row]
  obtain ⟨p,mid,ph,num,den,zero,pass⟩ := PageEditMachine.midpoint_exec m A B rfl rfl rfl rfl
  obtain ⟨q,dec,qh,n,d,parts⟩ := PageEditMachine.decode_exec p (midpoint A B) num den zero
  have run : compute.exec s=some q := by simp [compute,Script.exec,pre,mid,dec]
  have kept (j : Fin 16) (hj : j.val<8) : q.reg j=m.reg j := by
    rw [parts j (by omega) (by omega) (by omega),pass j (Or.inl hj)]
  exact ⟨q,run,qh.trans ph,kept 2 (by decide),kept 3 (by decide),kept 4 (by decide),kept 5 (by decide),n,d⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
