module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutCommit
public import DCH.Unified.Merger.DisjointCoreWindow.ScrubRow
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
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace CutUndo
open FingerTree24Mut (Step)

abbrev Scratch := Store 80 10
abbrev Reg := Fin 80
abbrev Regs := Reg → Word

def slot (j : Fin 24) (k : Fin 3) : Reg := ⟨8 + j.val * 3 + k.val,by omega⟩

def visits (j : Fin 24) (high : Bool) := slot j (if high then 2 else 1)

def clearAt (key site : Reg) (j : Fin 10) : Step 80 10 :=
  .seq (.read key j 3) (.ifEq 3 site (.write key j 0) .skip)

def clearAll (key site : Reg) : List (Fin 10) → Step 80 10
  | [] => .skip
  | j::js => .seq (clearAt key site j) (clearAll key site js)


abbrev Act := Fin 24 × Bool

def dest (act : Act) := visits act.1 act.2
def sender (act : Act) := slot act.1 0

def write (act : Act) : Step 80 10 :=
  let a := dest act
  .ifEq a 0 .skip (.ifEq a 7 .skip (.ifEq a 1 .skip (.ifEq a 2 .skip
    (clearAll a (sender act) (siteFields true)))))


def applyAll : List Act → Routine 80 10
  | [] => .skip _ _
  | a::ops => .seq 0 ((write a).toRoutine 0) (applyAll ops)


def commands : List Act := (List.finRange 24).flatMap fun j => [(j,false),(j,true)]
def scrub := applyAll commands
def scrubCost := 1537
def suppress (r : Regs) (west east : Word) : Regs := Function.update (Function.update r 1 west) 2 east

theorem idle (g : Heap) :
    scrub.Runs ⟨fun _ => .nil,g⟩ ⟨fun _ => .nil,g⟩ scrubCost g.keys.card := by
  let s : Scratch := ⟨fun _ => .nil,g⟩
  suffices ∀ ops, (applyAll ops).Runs s s (32 * ops.length + 1) s.size from this commands
  intro ops
  induction ops with
  | nil => exact (Routine.skip_runs s).mono (by decide) le_rfl
  | cons a ops ih =>
    have ev : (write a).exec s = some s := by simp [write,Step.exec,s]
    have tm : (write a).cost ≤ 31 := by simp [write,Step.cost,siteFields,clearAll,clearAt]
    have none : (write a).allocs = 0 := rfl
    have run := (Step.sound _ 0 ev).1
    rw [none,Nat.add_zero] at run
    exact (Routine.seq_runs 0 run ih).mono (by simp only [List.length_cons];omega)
      (max_le le_rfl le_rfl)

end CutUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
