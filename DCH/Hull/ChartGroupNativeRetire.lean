module

public import DCH.Hull.ChartGroupNativeInputs
import Mathlib.Tactic

/-! Restore the retirement list to catalog order. Both passes and both sets of allocated shells are charged. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

variable {m k : Rows 6} {e : RecordFields.Extra 3}
  {s : Group.Mem} {p : Slot.Payload}

open Kinetic.Tournament
variable {h j : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}

open Arena (front)
variable {js : List ℕ} {events : List (Outer.Birth rep)} {stop_ history : Word}

open Merger.Physical (Cell Chain head)
open Outer
variable {ps qs acc : List Point} {pt : Point} {s t u : Registers} {w' : Word}

def rewind : Fragment := .seq (ops [.assignment (.copy 2 12),.assignment (.clear 2)]) checkRank
def restore : Controller := .seq 11 (rewind.code 11) copyLoop

theorem restore_runs (s : Registers) (limit : s.reg 20=.nil)
    (src : Stream d s.heap (s.reg 2) ps.reverse) :
    ∃t,restore.Runs s t (19*ps.length+11) (s.size+ps.length) ∧ Extends s.heap t.heap ∧
      Kept s t ∧ Stream d t.heap (t.reg 2) ps := by
  let u := marked ((s.put 12 (s.reg 2)).put 2 .nil)
  have ev : rewind.exec s=some u := by
    simp [rewind,ops,Script.exec,Atom.exec,Assignment.eval,mark_ok,u]
  have keep : Kept s u := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,loop,ext,held,output⟩ := copyLoop_runs (acc:=[]) u ⟨limit,rfl,rfl⟩ src rfl
  rw [List.length_reverse] at loop
  rw [List.reverse_reverse,List.append_nil] at output
  have full := Routine.seq_runs 11 (rewind.sound 11 ev).1 loop
  exact ⟨t,full.mono (by rw [show rewind.cost=9 from rfl];omega)
    (max_le (Nat.le_add_right ..) le_rfl),ext,keep.trans held,output⟩

def retire : Controller := .seq 11 inputs restore

theorem retire_runs (s : Registers) (limit : s.reg 20=.nil)
    (src : PointsTo d s.heap (s.reg 8) seed)
    (tail : Rank d s.heap (s.reg 3) bs) (nil : s.reg 2=.nil) :
    let ps := vertices (seed::bs)
    ∃t,retire.Runs s t (38*ps.length+23*bs.length+30) (s.size+2*ps.length) ∧
      Extends s.heap t.heap ∧ Held s t ∧ Stream d t.heap (t.reg 2) ps := by
  obtain ⟨u,run,ext,kept,data⟩ := inputs_runs s limit src tail nil
  obtain ⟨t,loop,growth,held,output⟩ := restore_runs u (kept.limit.trans limit) data
  have full := Routine.seq_runs 11 run loop
  have := run.output_size
  exact ⟨t,full.mono (by omega) (by omega),ext.trans growth,kept.trans held.held,output⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
