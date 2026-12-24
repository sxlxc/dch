module

public import DCH.Hull.ChartGroupWriterKey
import Mathlib.Tactic

/-! Store the key tag and its two point pointers. Constant keys use the common fallback point. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
open PointerMachine HeapFrame Parametric Kinetic IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Slot.Primary (Reg Work Program)
open BucketMemory.Native.Historical (Preserves SideAt)
open Sentinels.Symbolic.RecordKeys (Row Key)
open Buckets (Config PairAt)
open scoped Classical

open Buckets.PairPage (mask mask_keep)
variable {A : Finset ℕ}
variable {m k frame z : Rows 6} {s t u : Work} {d : JoinDelete.Physical.Directory}
  {H : Rows 9} {mate : ℕ → ℕ} {i j a b : ℕ} {v : Fin 6 → Word} {c : Config} {fb : Row}
  {p r : Point} {ps xs ys : List Point} {w w' : Word} {ids : List ℕ} {xs' : List ℕ}

open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic.RecordKeys.Physical (ends)
open PageKeyMachine (PointAt KeyAt CutAt)
open BTree.Addressed.DirectoryMachine (row)
variable {x y : Key} {leaf : Sentinels.Symbolic.Leaf} {f : Fin 6 → Word}



def arguments (n : ℕ) : Slot.Primary.Text := ops [
    .assignment (.constant n 0),.assignment (.copy 8 1),.assignment (.copy 9 2),
    .assignment (.clear 3)]

def wrapper : Slot.Primary.Text := ops [
    .assignment (.constant 0 0),.assignment (.copy 7 1),.assignment (.copy 7 2)]

def keyRow (n : ℕ) : Program := .seq 0 ((arguments n).code 0) push
def wrap : Program := .seq 0 (wrapper.code 0) push
def makeKey (n : ℕ) : Program := .seq 0 (keyRow n) wrap

theorem keyRow_runs (s : Work) (room : Buffer A s m frame) (x : Key)
    (lhs : s.reg 8=.ptr a) (rhs : s.reg 9=.ptr b)
    (left : PointAt (Arena.project (mask m A)) a (ends fb x).1)
    (right : PointAt (Arena.project (mask m A)) b (ends fb x).2) :
    ∃t k i,(keyRow (Sentinels.Symbolic.RecordKeys.Physical.Entry.tag x).val).Runs s t 26 (s.size+1) ∧
      Buffer A t k frame ∧ Preserves m k ∧ t.reg 7=.ptr i ∧
      KeyAt (Arena.project (mask k A)) fb i x ∧ Held s t ∧ t.reg 11=s.reg 11 := by
  let n := (Sentinels.Symbolic.RecordKeys.Physical.Entry.tag x).val
  let u := (((s.put 0 (.scalar n)).put 1 (s.reg 8)).put 2 (s.reg 9)).put 3 .nil
  have ev : (arguments n).exec s=some u := by
    simp [arguments,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,u]
  obtain ⟨t,k,i,run,ok,ext,ptr,rd,same⟩ := push_four u ⟨room.heap,room.apart,room.release,room.live⟩
  have keep : Held s u := by
    intro j lo _ _
    have diff (r : Reg) (h : r.val < 8) : j≠r := fun eq => Nat.not_lt_of_ge lo (eq.symm ▸ h)
    simp [u,Store.put,Function.update_of_ne (diff 0 (by decide)),Function.update_of_ne (diff 1 (by decide)),
      Function.update_of_ne (diff 2 (by decide)),Function.update_of_ne (diff 3 (by decide))]
  refine ⟨t,k,i,(Routine.seq_runs 0 ((arguments n).sound 0 ev).1 run).mono le_rfl
    (max_le (Nat.le_add_right ..) le_rfl),ok,ext,ptr,⟨a,b,?_,point_more left (restrict A ext),point_more right (restrict A ext)⟩,
    keep.trans (Held.push same),same 11 (by decide) (by decide)⟩
  rw [←lhs,←rhs];exact rd

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
