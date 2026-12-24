module

public import DCH.Hull.ChartSlotGroveInvoke
public import DCH.Hull.ChartSlotGroveBalanceQueue
import Mathlib.Tactic

/-! Preserve all physically joined pairs through every iteration of the balanced FIFO. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


variable {x y z : Group.Cell} {xs ys zs : List Group.Cell} {a b n : ℕ} {s t : Group.Native.Work}

open Merger.Physical.BridgeCode (Script Atom ops assign)

variable {dest : Group.Cell}

theorem loop_runs (hs : Merger.Spec op rep φ C) (s : Group.Native.Work) {n : ℕ}
    (order : Evaluate (BlockState.primary hs) xs bs zs dest out n)
    (aligned : Lift.Balance.Aligned bs)
    (ready : Group.Native.Ready d s.heap xs bs zs b)
    (queue : Queue hs ranks pool d s.heap xs bs)
    (reserved : ∀x∈zs,x.addr∈pool)
    (ports : Ports s zs b) :
    ∃t,Group.Native.run.Runs s t (134*n) (s.size+3*n) ∧ Saved s t ∧ Changes s.heap t.heap zs ∧
      Current hs ranks pool d t.heap dest out ∧ Value d t.heap dest out := by
  induction order generalizing s with
  | done x v =>
    have done_ : Group.Native.run.Runs s s 1 s.size := Routine.while_done ports.done
    refine ⟨s,done_.mono (by decide) (Nat.le_add_right ..),⟨rfl,rfl⟩,
      ⟨fun _ _ _ => rfl,fun _ row rd => ⟨row,rd,rfl,rfl⟩⟩,?_⟩
    constructor
    · cases queue with | cons hd _ => exact hd
    cases ready.stock with | cons hd _ => exact hd

  | @step x y xs a l r as more dest out cost dis _ ih =>
    obtain ⟨same,rest⟩ := Lift.Balance.advance hs aligned
    have active := ports.active ready.unused.1
    obtain ⟨u,call,next,cur,held,work,old,links⟩ := take_runs hs s ready ports queue
      (reserved _ List.mem_cons_self) dis same
    obtain ⟨t,loop,back,changes,result⟩ := ih u rest next work (fun _ h => reserved _ (.tail _ h)) cur
    have update : Changes s.heap u.heap [fork a x y] :=
      ⟨fun i hi miss => old i hi (fun eq => miss (List.mem_singleton.mpr eq)),links⟩
    have full := Routine.while_step (reg:=11) active call loop
    refine ⟨t,full.mono (by omega) ?_,held.trans back,update.cons changes,result⟩
    have := call.output_size;omega


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
