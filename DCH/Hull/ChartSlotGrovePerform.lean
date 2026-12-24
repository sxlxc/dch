module

public import DCH.Hull.ChartSlotGroveReserve
import Mathlib.Tactic

/-! Return a represented, recursively reusable root from the complete queue program. -/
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

theorem perform_runs (hs : Merger.Spec op rep φ C) (s : Group.Native.Work) {n : ℕ}
    (order : Evaluate (BlockState.primary hs) xs bs zs dest out n)
    (aligned : Lift.Balance.Aligned bs)
    (ready : Group.Native.Ready d s.heap xs bs zs b)
    (queue : Queue hs ranks pool d s.heap xs bs)
    (res : ∀x∈zs,x.addr∈pool)
    (root_ : s.reg 0=.ptr dest.addr) (next : s.reg 10=atHead zs b)
    (last : ∃v,s.heap.lookup dest.addr=some v ∧ v 0=.ptr b) :
    ∃t,Group.Native.perform.Runs s t (134*n+16) (s.size+3*n) ∧ t.reg 19=s.reg 8 ∧
      Changes s.heap t.heap zs ∧ Present out ∧ ∃i A,t.reg 13=.ptr i ∧ Family hs ranks pool d t.heap out i A := by
  obtain ⟨u,start,eq,ports,ptr,head⟩ := loadPorts_runs s root_ next last
  have ok : Group.Native.Ready d u.heap xs bs zs b := by rw [eq];exact ready
  rw [←eq] at queue
  obtain ⟨v,loop,saved,changes,⟨row,i,A,hit,ptr_,tree⟩,live,_⟩ :=
    Grove.loop_runs hs u order aligned ok queue res ports
  have ev : output.exec v=some (v.put 13 (row 3)) := by
    simp [output,Script.exec,Atom.exec,saved.1,ptr,hit]
  have ret := Routine.seq_runs 11 start (Routine.seq_runs 11 loop (output.sound 11 ev).1)
  rw [eq] at changes
  refine ⟨v.put 13 (row 3),ret.mono ?_ ?_,saved.2.trans head,changes,live,i,A,ptr_,tree⟩
  · change 13+1+(134*n+1+1)≤_;omega
  · have := start.output_size;have := loop.output_size;omega


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
