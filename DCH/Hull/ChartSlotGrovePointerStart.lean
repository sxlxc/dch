module

public import DCH.Hull.ChartSlotGrovePointerHeader
public import DCH.Merger.Machine.BridgeInitialize
import Mathlib.Tactic

/-! Stable handle links are initialized without changing any public occurrence. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
open PointerMachine Merger Merger.Physical Merger.Physical.BridgeCode FingerTree.Code
open Merger.Physical.SourceSplice
open scoped Classical

variable {h k : Storage} {w : Word} {ids xs : List ℕ}

variable {s : Mem} {I : Inputs} {loc : Point → ℕ}

theorem Pointers.retain (src : Pointers h w ids xs) (same : ∀i∈ids,∀f : Fin 9,
    FingerTree.Code.read k i f=FingerTree.Code.read h i f) :
    Pointers k w ids xs := by
  induction src with
  | nil => exact .nil
  | cons at_ next _ ih =>
    exact .cons ((same _ List.mem_cons_self _).trans at_) ((same _ List.mem_cons_self _).trans next)
      (ih (fun i hi => same _ (.tail _ hi)))

def threadStart : Routine R F := .seq 5 (clearGuards.code 5) threadHandles

theorem thread_first (s : Mem) (ns : Pointers s.heap (s.reg 2) ids xs)
    (live : ∀a∈xs,a∈s.heap.keys) (apart : ids.Disjoint xs) :
    ∃t,threadStart.Runs s t (clearGuards.cost+1+sewCost xs.length) s.size ∧
      t.heap=applyEdits s.heap (stitch none none xs) ∧ Pointers t.heap (t.reg 2) ids xs := by
  let a := (((s.put 1 .nil).put 3 .nil).put 5 .nil).put 19 (.scalar 0)
  have prep : clearGuards.exec s=some a := by simp [clearGuards,a,ops,Script.exec,Atom.exec,Assignment.eval]
  have ⟨startup,sz⟩ := clearGuards.sound 5 prep
  obtain ⟨t,loop,heap,kept⟩ := threadHandles_runs (s:=a) ns live apart rfl rfl rfl rfl
  refine ⟨t,by simpa [threadStart,sz] using Routine.seq_runs 5 startup loop,heap,?_⟩
  rw [kept]
  apply ns.retain
  intro i hi f
  have off := apart hi
  rw [heap]
  exact stitch_frame _ _ _ _ _ _ (fun _ => by simpa using off) (fun _ => off) (fun _ => off)


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
