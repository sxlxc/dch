module

public import DCH.Hull.ChartSlotErase
import Mathlib.Tactic

/-! Read and write the three roots in a slot. Registers 3, 4 and 6
contain the block, chunk and owner roots. Register 5 is the physical
slot pointer. Neither operation touches the pool or release registers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
open PointerMachine HeapFrame Kinetic Tournament
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

structure Payload where
  block : Word
  chunks : Word
  owners : Word

namespace Payload

def atRow (v : Row) : Payload := ⟨v 2,v 3,v 4⟩

def entry (s : Mem) : Payload := ⟨s.reg 3,s.reg 4,s.reg 6⟩

def write (p : Payload) (v : Row) : Row := ![v 0,v 1,p.block,p.chunks,p.owners,v 5]

def present (p : Payload) (m : Rows 6) (i : ℕ) : Prop :=
  ∃row,m.lookup i=some row ∧ atRow row=p

def readRoots : Text := ops [.read 5 2 3,.read 5 3 4,.read 5 4 6]
def setRoots : Text := ops [.write 5 2 3,.write 5 3 4,.write 5 4 6]

def loaded (s : Mem) (p : Payload) : Mem := ((s.put 3 p.block).put 4 p.chunks).put 6 p.owners

variable {m k frame : Rows 6} {i : ℕ} {row : Row} {p : Payload}
  {h : ℕ} {d : Table h} {ids : List ℕ} {r : Route h}

theorem read_runs (s : Mem) (eq : s.heap=m ∪ frame) (ptr : s.reg 5=.ptr i)
    (here : p.present m i) :
    (readRoots.code 7).Runs s (loaded s p) 6 s.size ∧ entry (loaded s p)=p := by
  obtain ⟨v,rd,rfl⟩ := here
  have hit : s.heap.lookup i=some v := by
    rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  have ev : readRoots.exec s=some (loaded s (atRow v)) := by
    simp [readRoots,ops,Script.exec,Atom.exec,Store.put,ptr,hit,loaded,atRow]
  exact ⟨(readRoots.sound 7 ev).1,rfl⟩

theorem set_runs (s : Mem) (eq : s.heap=m ∪ frame) (ptr : s.reg 5=.ptr i)
    (read_ : m.lookup i=some row) :
    let k := m.insert i ((entry s).write row)
    (setRoots.code 7).Runs s ⟨s.reg,k ∪ frame⟩ 6 s.size ∧
      Blocks.Rewrite m k [i] ∧ (entry s).present k i := by
  have hit : s.heap.lookup i=some row := by
    rw [eq,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some read_),read_]
  have stamp : Function.update (Function.update (Function.update row 2 (s.reg 3)) 3
      (s.reg 4)) 4 (s.reg 6)=(entry s).write row := by
    funext f;fin_cases f <;> rfl
  have ev : setRoots.exec s=some ⟨s.reg,m.insert i ((entry s).write row) ∪ frame⟩ := by
    simp [setRoots,ops,Script.exec,Atom.exec,ptr,hit,stamp,←Finmap.insert_union,←eq]
  exact ⟨(setRoots.sound 7 ev).1,Blocks.Rewrite.patch read_ rfl,_,Finmap.lookup_insert _,rfl⟩

theorem stable (valid : d.Valid m) (sep : Separated d ids) (known : d.Known r)
    (read_ : m.lookup (d.addr r)=some row) (p : Payload) :
    Stable d ids m (m.insert (d.addr r) (p.write row)) := by
  refine ⟨fun i hi => Finmap.lookup_insert_of_ne _ (sep i hi r known),?_⟩
  intro z used v rd
  by_cases same : z=r
  · subst z
    cases Option.some.inj (rd.symm.trans read_)
    exact ⟨_,Finmap.lookup_insert _,rfl,rfl⟩
  · have ne : d.addr z≠d.addr r := fun eq => same (valid.inj used known eq)
    exact ⟨v,(Finmap.lookup_insert_of_ne _ ne).trans rd,rfl,rfl⟩

end Payload
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
