module

public import DCH.Hull.ChartRankRecord
import Mathlib.Tactic

/-! Prepend the newly selected block at the surviving first rank.
The slot and the header are distinct records on the same heap. -/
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

variable {a : ℕ} {b : List (Route h)} {r : Route h} {ys : List ℕ}

def push : Code := .seq 9 (connect.code 9) (setHead.code 9)

theorem push_runs (s : Mem) (heap : s.heap=m ∪ frame)
    (reg : Registers s ys (.ptr (addr r))) (ptr : s.reg 7=.ptr a)
    (hd : HeaderAt addr m a b (front ids .nil)) (live : addr r∈m)
    (avoid : a≠addr r) (other : addr r∉b.map addr) (chain : Slot.Chain addr m b) :
    ∃ t k z,push.Runs s t 16 s.size ∧ t.heap=z ∪ frame ∧
      Slot.Patch m k (.ptr (addr r)) ∧ Slot.Chain addr k (r::b) ∧
      Rewrite k z [a] ∧ HeaderAt addr z a (r::b) (front ids .nil) ∧
      Registers t ys (.ptr (addr r)) ∧ t.reg 7=.ptr a ∧ t.reg 6=s.reg 6 ∧ t.reg 11=s.reg 11 := by
  obtain ⟨k,go_,patch,linked⟩ := connect_runs s heap ptr reg.slot hd live other chain
  let q : Mem := ⟨(s.put 1 (Slot.first addr b)).reg,k ∪ frame⟩
  have top : HeaderAt addr k a b (front ids .nil) := by
    unfold HeaderAt
    rw [patch.outside a (by simp [Ne.symm avoid])]
    exact hd
  obtain ⟨z,put,change,after⟩ := record_runs q (frame:=frame) rfl ptr reg.slot top rfl reg.blank reg.one
  have go := Routine.seq_runs 9 go_ put
  exact ⟨_,k,z,go.mono le_rfl (max_le le_rfl go_.output_size),rfl,patch,linked,change,after,
    ⟨reg.flag,reg.one,reg.zero,reg.slot,reg.blank,reg.end_⟩,ptr,rfl,rfl⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
