module

public import DCH.Hull.ChartGroupWriterLeaf
import Mathlib.Tactic

/-! Publish a comparison cutoff for an arc. The two allocations remain readable after later emissions. -/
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

theorem wrap_runs (s : Work) (room : Buffer A s m frame)
    (ptr : s.reg 7=.ptr i) (info : KeyAt (Arena.project (mask m A)) fb i x) :
    ∃t k a,wrap.Runs s t 24 (s.size+1) ∧ Buffer A t k frame ∧ Preserves m k ∧
      t.reg 7=.ptr a ∧ CutAt (Arena.project (mask k A)) fb a (.key x) ∧ Held s t ∧ t.reg 11=s.reg 11 := by
  let u := ((s.put 0 (.scalar 0)).put 1 (s.reg 7)).put 2 (s.reg 7)
  have ev : wrapper.exec s=some u := by
    simp [wrapper,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,u]
  obtain ⟨t,k,a,run,ok,ext,here,rd,same⟩ := push_four u ⟨room.heap,room.apart,room.release,room.live⟩
  have keep : Held s u := by
    intro j lo _ _
    have diff (r : Reg) (h : r.val < 8) : j≠r := fun eq => Nat.not_lt_of_ge lo (eq.symm ▸ h)
    simp [u,Store.put,Function.update_of_ne (diff 0 (by decide)),Function.update_of_ne (diff 1 (by decide)),
      Function.update_of_ne (diff 2 (by decide))]
  refine ⟨t,k,a,(Routine.seq_runs 0 (wrapper.sound 0 ev).1 run).mono le_rfl
    (max_le (Nat.le_add_right ..) le_rfl),ok,ext,here,⟨i,i,s.reg 3,?_,key_more info (restrict A ext),key_more info (restrict A ext)⟩,
    keep.trans (Held.push same),same 11 (by decide) (by decide)⟩
  rw [←ptr]
  change (Arena.project (mask k A)).lookup a=some (row (.scalar ((0:ℕ):ℝ)) (s.reg 7) (s.reg 7) (s.reg 3))
  rw [Nat.cast_zero];exact rd

def codeOf (c : Config) (leaf : Sentinels.Symbolic.Leaf) :=
  (Sentinels.Symbolic.RecordKeys.Physical.Entry.tag (Key.named c.tag leaf)).val

theorem makeKey_runs (s : Work) (room : Buffer A s m frame) (leaf : Sentinels.Symbolic.Leaf)
    (lhs : s.reg 8=.ptr a) (rhs : s.reg 9=.ptr b)
    (left : PointAt (Arena.project (mask m A)) a (ends fb (Key.named c.tag leaf)).1)
    (right : PointAt (Arena.project (mask m A)) b (ends fb (Key.named c.tag leaf)).2) :
    ∃t k,(makeKey (codeOf c leaf)).Runs s t 51 (s.size+2) ∧
      Buffer A t k frame ∧ Preserves m k ∧ Boundary c (mask k A) fb (t.reg 7) leaf ∧
      Held s t ∧ t.reg 11=s.reg 11 := by
  obtain ⟨u,y,i,first,mid,ext,ptr,info,held,keep⟩ :=
    keyRow_runs s room (Key.named c.tag leaf) lhs rhs left right
  obtain ⟨t,k,a,last,done_,more,here,cut,saved,back⟩ := wrap_runs u mid ptr info
  have := first.output_size
  exact ⟨_,_,(Routine.seq_runs 0 first last).mono le_rfl (by omega),done_,preserve ext more,
    ⟨a,here,cut,Key.named_valid c.tag leaf⟩,held.trans saved,back.trans keep⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
