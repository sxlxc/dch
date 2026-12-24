module

public import DCH.Hull.ChartRankEnsure
import Mathlib.Tactic

/-! Link the selected slot to the surviving list. Its old free-list
successor is discarded. The route number and payload fields stay intact. -/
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

def connect : Text := ops [.read 7 0 1,.write 5 0 1]

theorem connect_runs (s : Mem) (heap : s.heap=m ∪ frame)
    (ptr : s.reg 7=.ptr a) (src : s.reg 5=.ptr (addr r))
    (hd : HeaderAt addr m a b (front ids .nil))
    (live : addr r∈m) (other : addr r∉b.map addr)
    (chain : Slot.Chain addr m b) :
    ∃ k,(connect.code 9).Runs s ⟨(s.put 1 (Slot.first addr b)).reg,k ∪ frame⟩ 4 s.size ∧
      Slot.Patch m k (.ptr (addr r)) ∧ Slot.Chain addr k (r::b) := by
  obtain ⟨row,rd,word,_⟩ := hd
  obtain ⟨v,lookup⟩ := Finmap.mem_iff.mp live
  let k := Slot.link m (addr r) v (Slot.first addr b)
  let t : Mem := ⟨(s.put 1 (Slot.first addr b)).reg,k ∪ frame⟩
  have read : s.heap.lookup a=some row := by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  have old : s.heap.lookup (addr r)=some v := by rw [heap,Finmap.lookup_union_left live,lookup]
  have ev : connect.exec s=some t := by
    simp [connect,ops,Script.exec,Atom.exec,Store.put,ptr,src,read,word,old,t]
    rw [heap,Finmap.insert_union];rfl
  refine ⟨k,(connect.sound 9 ev).1,Slot.patch_link lookup _,⟨_,Finmap.lookup_insert _,rfl⟩,
    chain.mono ?_⟩
  intro i hit
  exact Finmap.lookup_insert_of_ne _ (fun eq => other (eq ▸ hit))

def setHead : Text := .seq (.atom (.write 7 0 5))
  (.seq (.branch (.equal 1 9) (.atom (.write 7 1 5)) .skip)
    (ops [.read 7 2 2,.assignment (.arithmetic .add 2 3 2),.write 7 2 2]))

def recorded (addr : Route h → ℕ) (r : Route h) (b : List (Route h)) (row : Slot.Row) : Slot.Row :=
  ![.ptr (addr r),Slot.last addr (r::b),.scalar (b.length+1 : ℕ),row 3,row 4,row 5]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
