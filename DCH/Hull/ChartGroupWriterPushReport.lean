module

public import DCH.Hull.ChartGroupWriterDraft
import Mathlib.Tactic

/-! Prepend four fields to the report list and retain the live chunk registers. The fifth data field is scratch. -/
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

open Sentinels.Symbolic (Leaf Arc Report edge upper lower)
open Buckets.Packet (ArcStack)
variable {prev : Option Point} {n : ℕ} {arcs : List Sentinels.Symbolic.Arc}


variable {h : ℕ} {cs : List (List Point)} {rs : List Sentinels.Symbolic.Report}


def prepend : Script20 := assign (.copy 7 16)
def putRow : Routine20 := .seq 0 (push.bank 4) (prepend.code 0)

structure Pushed (A : Finset ℕ) (s t : Machine) (k : Rows 6) : Prop where
  row : ∃i v,t.reg 16=.ptr i ∧ (mask k A).lookup i=some v ∧
    v 0=s.reg 0 ∧ v 1=s.reg 1 ∧ v 2=s.reg 2 ∧ v 3=s.reg 3
  cursor : t.reg 5=s.reg 5
  zero : t.reg 6=s.reg 6
  bottom : t.reg 10=s.reg 10
  side : t.reg 11=s.reg 11
  width : t.reg 17=s.reg 17
  left : t.reg 18=s.reg 18
  source : t.reg 19=s.reg 19

theorem putRow_runs (s : Machine) (room : Buffer A s.base m frame) :
    ∃t k,putRow.Runs s t 19 (s.size+1) ∧ Buffer A t.base k frame ∧ Preserves m k ∧
      Pushed A s t k := by
  obtain ⟨u,k,i,v,run,out,ext,ptr,rd,parts,keep⟩ := protected_push s.base room
  have bank := push.bank_runs s.extra run
  rw [Store.extend_base] at bank
  let t := (u.extend s.extra).put 16 (u.reg 7)
  have ev : prepend.exec (u.extend s.extra)=some t := rfl
  have full := Routine.seq_runs 0 bank (prepend.sound 0 ev).1
  have size : (u.extend s.extra).size≤s.size+1 := bank.output_size
  refine ⟨t,k,full.mono le_rfl (max_le le_rfl size),⟨out.heap,out.apart,out.release,out.live⟩,ext,
    ⟨i,v,ptr,rd,parts 0,parts 1,parts 2,parts 3⟩,?_,?_,?_,?_,rfl,rfl,rfl⟩
  · exact keep 5 (by decide) (by decide)
  · exact keep 6 (by decide) (by decide)
  · exact keep 10 (by decide) (by decide)
  · exact keep 11 (by decide) (by decide)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
