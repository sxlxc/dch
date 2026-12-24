module

public import DCH.Hull.ChartRankConnect
import Mathlib.Tactic

/-! The head slot and the rank size change on every insertion. Only
an empty rank also needs its last-slot field initialized. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

open Arena (front back)
open Kinetic.Tournament
variable {h g : ℕ} {addr : Route h → ℕ}
  {ids : List ℕ} {s t : Mem} {bs : Buckets (Route h)} {m k frame : Rows 6}

variable {a : ℕ} {b : List (Route h)} {r : Route h}

def raised (s : Mem) (n : ℕ) (m : Rows 6) : Mem :=
  ⟨(s.put 2 (.scalar (n+1 : ℕ))).reg,m⟩

theorem record_runs (s : Mem) (heap : s.heap=m ∪ frame)
    (ptr : s.reg 7=.ptr a) (src : s.reg 5=.ptr (addr r))
    (hd : HeaderAt addr m a b (front ids .nil)) (old : s.reg 1=Slot.first addr b)
    (blank : s.reg 9=.nil) (one : s.reg 3=.scalar 1) :
    ∃ k,(setHead.code 9).Runs s (raised s b.length (k ∪ frame)) 11 s.size ∧
      Rewrite m k [a] ∧ HeaderAt addr k a (r::b) (front ids .nil) := by
  obtain ⟨row,rd,_,tail,size,next⟩ := hd
  let k := m.insert a (recorded addr r b row)
  have read : s.heap.lookup a=some row := by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  have ev : setHead.exec s=some (raised s b.length (k ∪ frame)) := by
    have update : s.heap.insert a (recorded addr r b row)=k ∪ frame := by
      rw [heap,Finmap.insert_union]
    rw [←update]
    cases b with
    | nil =>
      have row_ : recorded addr r [] row=Function.update (Function.update
          (Function.update row 0 (.ptr (addr r))) 1 (.ptr (addr r))) 2 (.scalar 1) := by
        funext i;fin_cases i <;> simp [recorded,Slot.last,Slot.first]
      simp [setHead,ops,Script.exec,Atom.exec,Assignment.eval,Comparison.target,Arithmetic.eval,
        ptr,src,read,size,old,Slot.first,blank,one,Store.put,raised,row_]
    | cons x xs =>
      have same : Slot.last addr (r::x::xs)=row 1 :=
        (Slot.last_append (show x::xs≠[] by simp) [r]).trans tail.symm
      have row_ : recorded addr r (x::xs) row=Function.update
          (Function.update row 0 (.ptr (addr r))) 2 (.scalar ((x::xs).length+1 : ℕ)) := by
        funext i;fin_cases i <;> simp [recorded,same]
      simp [setHead,ops,Script.exec,Atom.exec,Assignment.eval,Comparison.target,Arithmetic.eval,
        ptr,src,read,size,old,Slot.first,blank,one,Store.put,raised,row_]
  exact ⟨k,(setHead.sound 9 ev).1,Rewrite.patch rd rfl,
    _,Finmap.lookup_insert _,rfl,rfl,rfl,next⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
