module

public import DCH.Hull.ChartGroupWriterBatch
import Mathlib.Tactic

/-! The inner loop emits the arcs of the selected chunk and returns the exact cursor and both exterior cutoffs. -/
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


def draft : Routine20 := .seq 0 (setup.code 0) (emitArcs.bank 4)

theorem draft_runs (s : Machine) (room : Buffer A s.base m frame)
    (entry : Listing A c m fb prev ((p::xs)++ys) rs h s)
    (len : width h ((p::xs)++ys).length=(p::xs).length)
    (lt : Increasing ((p::xs)++ys)) :
    let n := (p::xs).length
    ∃t k,draft.Runs s t (108*n+13) (s.size+3*n) ∧ Buffer A t.base k frame ∧
      Preserves m k ∧ Draft A c k fb prev p xs ys rs h t := by
  let u := prepare s h (p::xs) ys
  have run := setup_ok s entry.unit entry.count len
  have ready := entry.ready len
  have mid : Buffer A u.base m frame := ⟨room.heap,room.apart,room.release,room.live⟩
  obtain ⟨t,k,loop,ok,ext,out⟩ := emitArcs_runs (p::xs) ys u.base mid lt ready
  rw [List.append_nil] at out
  have bank := emitArcs.bank_runs u.extra loop
  rw [Store.extend_base] at bank
  have full := Routine.seq_runs 0 run bank
  have ceil : Boundary c (mask k A) fb (s.reg 11) (Sentinels.Symbolic.upper p prev) := by
    rw [←divider_right];exact entry.side.kept ext
  refine ⟨t.extend u.extra,k,full.mono (by omega)
    (max_le (Nat.le_add_right ..) le_rfl),?_,ext,?_,?_,?_,?_,?_⟩
  · rw [Store.base_extend];exact ok
  · rw [Store.base_extend];exact out
  · exact input_more entry.data ext
  · exact entry.unit
  · rfl
  · exact ceil

def reportArgs : Script20 := ops [.assignment (.copy 16 0),.assignment (.copy 12 1),
  .assignment (.copy 11 2),.assignment (.copy 19 3)]

def staged (s : Machine) :=
  (((s.put 0 (s.reg 16)).put 1 (s.reg 12)).put 2 (s.reg 11)).put 3 (s.reg 19)

theorem reportArgs_runs (s : Machine) :
    (reportArgs.code 0).Runs s (staged s) 8 s.size := by
  have ev : reportArgs.exec s=some (staged s) := by
    simp [reportArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,staged]
  exact (reportArgs.sound 0 ev).1

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
