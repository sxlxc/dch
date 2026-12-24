module

public import DCH.Hull.ChartRankReuse
import Mathlib.Tactic

/-! Allocate a rank header only if every old rank was consumed. The
header is on the release list before publication. -/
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

/-- New ranks have no blocks. Their release link points at the old chain. -/
def blank (w : Word) : Slot.Row := ![.nil,.nil,.scalar 0,.nil,.nil,w]

def fill : Text := ops [.write 7 2 4,.write 7 5 6,.assignment (.copy 7 6)]
def newHeader : Code := .seq 9 (Arena.blankPtr (R:=8) (F:=4) 7) (fill.code 9)

def ensure : Code := .branch (.equal 10 9) newHeader ((assign (.copy 10 7)).code 9)

def address (s : Mem) := s.heap.keys.sup Nat.succ

def grown (s : Mem) : Mem :=
  let a := address s
  ⟨((s.put 7 (.ptr a)).put 6 (.ptr a)).reg,s.heap.insert a (blank (s.reg 6))⟩

theorem new_runs (s : Mem) (zero : s.reg 4=.scalar 0) :
    newHeader.Runs s (grown s) 8 (s.size+1) ∧ address s∉s.heap := by
  let a := address s
  let t : Mem := ⟨(s.put 7 (.ptr a)).reg,s.heap.insert a (fun _ => .nil)⟩
  have run : (Arena.blankPtr (R:=8) (F:=4) 7).Runs s t 1 (s.size+1) :=
    Arena.blankPtr_runs s 7
  have entry : Function.update (Function.update (fun _ : Fin 6 => Word.nil) 2 (.scalar 0))
      5 (s.reg 6)=blank (s.reg 6) := by
    funext i;fin_cases i <;> rfl
  have ev : fill.exec t=some (grown s) := by
    simp [fill,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,t,zero,grown,a,entry]
  exact ⟨(Routine.seq_runs 9 run (fill.sound 9 ev).1).mono le_rfl
    (max_le le_rfl run.output_size),fun h => Nat.not_succ_le_self _
      (Finset.le_sup (f:=Nat.succ) h)⟩

theorem prepend {w} (release : Slot.Release m w) (free : a∉m) :
    Slot.Release (m.insert a (blank w)) (.ptr a) := by
  have sp := release.prepend (n:=0) free
  have old : (m.insert a (Slot.blank 0 w)).lookup a=some (Slot.blank 0 w) := Finmap.lookup_insert _
  have change : Rewrite (m.insert a (Slot.blank 0 w))
      ((m.insert a (Slot.blank 0 w)).insert a (blank w)) [a] := Rewrite.patch old rfl
  simpa using change.keep sp

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
