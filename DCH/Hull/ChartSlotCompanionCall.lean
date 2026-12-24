module

public import DCH.Hull.ChartSlotCompanionExecute
public import DCH.Hull.ChartSlotReserveRuns
import Mathlib.Tactic

/-! A growing simulator for arbitrary releasing programs on nine-field heaps. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

abbrev Wide (R : ℕ) := Machine (R+4)
def pin (i : Fin R) : Fin (R+10) := port (Arena.port i)

def withMarker (h : Rows 9) := h.insert (Reserve.high h) (fun _ => .nil)

def input (s : Wide R) : Raw R :=
  ⟨fun i => s.reg (pin i),withMarker s.heap⟩

theorem source_eq (s : Wide R) : Reserve9.entryState (source s)=input s := by
  simp [source,Reserve9.entryState,input,withMarker,Reserve.high,pin]

def call (P : Code R) : Code (R+10) := execute (Reserve9.call P)

theorem growing_call (P : Code R) : RecordFields.Growing (call P) := growing _

theorem call_runs (P : Code R) {s : Wide R} {t : Raw R} {time peak}
    (ok : Opened s.heap s.reg) (go : P.Runs (input s) t time peak) :
    ∃u g,(call P).Runs s u (1892*time+402) (s.size+44*time+10) ∧
      (∀i∈s.heap.keys,g i=i) ∧ (∀i,u.reg (pin i)=HeapFrame.word g (t.reg i)) ∧
      ∀i v,t.heap.lookup i=some v → u.heap.lookup (g i)=some (HeapFrame.row g v) := by
  rw [←source_eq] at go
  obtain ⟨v,b,run,view⟩ := Reserve9.call_runs P (Reserve9.entry_guard (sealed ok))
    (Finset.mem_insert_self ..) go
  obtain ⟨u,g,sim,held,ports,rows⟩ := execute_runs (Reserve9.growing_call P) ok run
  refine ⟨u,g,sim.mono (by omega) (by omega),held,?_,?_⟩
  · intro i
    rw [pin,ports,view.ports]
  intro i v hit
  obtain ⟨r,rd,eq⟩ := view.shape.data _ _ hit
  rw [←eq]
  exact rows i r rd

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
