module

public import DCH.Hull.ChartSlotCompanionSweep
import Mathlib.Tactic

/-! Reserve the private tag address and clear the working list. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

variable {s u : Machine R} {reg : Fin R → Word} {p d : Fin R} {f : Fin 11}

open RecordFields
open Reserve (Sealed)
def source (s : Machine R) : Source R :=
  ⟨fun i => s.reg (port i),heap (K:=2) (fun _ _ => .nil) s.heap⟩

theorem fresh_read {s : Machine R} (hit : (source s).heap.lookup i=some v) :
    ∃r,s.heap.lookup i=some r ∧ v=RecordFields.extend r (fun _ : Fin 2 => .nil) := by
  simp only [source,lookup,Option.map_eq_some_iff] at hit
  obtain ⟨r,h,hv⟩ := hit
  exact ⟨r,h,hv.symm⟩

theorem sealed (ok : Opened s.heap s.reg) : Sealed ∅ (source s) := by
  constructor
  · simp
  · intro i j e
    simpa [source,Finmap.mem_keys] using ok.2 (port i) j e
  intro i v _ hit f j e
  obtain ⟨r,rd,rfl⟩ := fresh_read hit
  refine Fin.addCases (motive:=fun f => RecordFields.extend r (fun _ : Fin 2 => .nil) f=.ptr j →
    j∈(source s).heap.keys \ ∅) ?_ ?_ f e
  · intro k p
    rw [RecordFields.first] at p
    simpa [source,Finmap.mem_keys] using ok.1 _ _ rd k _ p
  · intro k p
    rw [RecordFields.last] at p
    contradiction

def reset (R : ℕ) : Ops R :=
  ops [.assignment (.clear (head R)),.assignment (.clear (null R))]
def setup (R : ℕ) : Call R := .seq (head R) (allocate (tag R)) ((reset R).code (head R))

def begin_ (s : Machine R) :=
  ((allocated s (tag R)).put (head R) .nil).put (null R) .nil

theorem setup_runs (ok : Opened s.heap s.reg) :
    (setup R).Runs s (begin_ s) 6 (s.size+1) ∧
      View (source s).heap (source s).reg (begin_ s) (Reserve.high s.heap) [] := by
  let z := Reserve.high s.heap
  have fresh : z∉s.heap := Reserve.missing le_rfl
  have allocate_ := alloc_runs s (tag R)
  have clear : ((reset R).code (head R)).Runs (allocated s (tag R)) (begin_ s)
      4 (allocated s (tag R)).size :=
    ((reset R).sound (head R) (by simp [reset,ops,Script.exec,Atom.exec,Assignment.eval,begin_])).1
  have sz := allocate_.output_size
  have eq : (begin_ s).heap=s.heap.insert z (fun _ => .nil) := rfl
  refine ⟨(Routine.seq_runs _ allocate_ clear).mono le_rfl (by omega),⟨⟨?_,?_,?_⟩,?_⟩⟩
  · have hd : (begin_ s).reg (head R)=.nil := by
      simp [begin_,Store.put,show head R≠null R from apartRegs (by decide)]
    rw [eq,hd]
    refine ⟨by simp [z],by rw [←Finmap.mem_keys]; simpa [source,Finmap.mem_keys] using fresh,.nil,by simp,by simp,?_⟩
    intro i v hit
    obtain ⟨r,rd,rfl⟩ := fresh_read hit
    have ne : i≠z := fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some rd)
    refine .plain ?_ ?_ (by constructor <;> rfl) (by simp)
    · rw [Finmap.lookup_insert_of_ne _ ne,rd]
      exact congrArg some (by funext j;exact (RecordFields.first r (fun _ : Fin 2 => .nil) j).symm)
    · intro eq
      exact fresh (ok.1 _ _ rd 7 z eq)
  · simp [begin_,Store.put,allocated,show tag R≠null R from apartRegs (by decide),
      show tag R≠head R from apartRegs (by decide)]
  · simp [begin_,Store.put]
  · intro i;simp [begin_,allocated,Store.put,head,tag,null,source]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
