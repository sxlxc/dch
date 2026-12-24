module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Last
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open TieBookWrapper (Mem)
open ArchivePath (Walk)
open BackPrep (Source)
namespace Ends

def scan : Routine 16 10 := .seq 8 (seek 1 2 5) (.seq 8 (seek 1 3 6) (seek 8 4 7))

def blank (f : Fin 3 → Word) : Fin 16 → Word :=
  ![.nil,.nil,f 0,f 1,f 2,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil]

def last (xs : List ℕ) := optPtr xs.getLast?

def markers (g : Fin 3 → List ℕ) : Fin 16 → Word :=
  ![.nil,last (g 2),front (g 0),front (g 1),front (g 2),last (g 0),last (g 1),last (g 2),
    .nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil]

def steps (g : Fin 3 → List ℕ) :=
  5*((g 0).length + (g 1).length + (g 2).length) + 23

theorem scan_runs (g : Fin 3 → List ℕ) (h : Heap) (paths : ∀ i, Walk h (feedField i) (g i)) :
    scan.Runs ⟨blank (front ∘ g),h⟩ ⟨markers g,h⟩ (steps g) h.keys.card := by
  let a : Mem := ⟨blank (front ∘ g),h⟩
  let b := arrive a (g 0) 5
  let c := arrive b (g 1) 6
  have x := seek_runs (s:=a) (i:=2) (paths 0) rfl rfl 5
  have y := seek_runs (s:=b) (i:=3) (paths 1) rfl rfl 6
  have z := seek_runs (s:=c) (i:=4) (paths 2) rfl rfl 7
  have e : arrive c (g 2) 7 = ⟨markers g,h⟩ := by
    apply (Store.mk.injEq ..).mpr
    refine ⟨?_,rfl⟩
    funext i;fin_cases i <;> rfl
  rw [e] at z
  exact (Routine.seq_runs 8 x (Routine.seq_runs 8 y z)).mono
    (by unfold steps;omega) (by simp [a,b,c,arrive,Store.put,Store.size])

open DisjointCoreTwoPhase (R_tp)
open TwoPhaseEngine.Refine (Scratch)

def start : Fin 16 → Source (R_win+R_tp) :=
  ![.nil,.nil,.copy 0,.copy 1,.ifNil 2 (.copy 0) (.copy 1),.nil,.nil,.nil,
    .nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil]

theorem start_eq (v : Scratch) : (fun i => (start i).value v) = blank (heads v) := by
  funext i;fin_cases i <;> rfl

end Ends

end DCH.Unified.Merger.PhysMergerFinal.Finish
