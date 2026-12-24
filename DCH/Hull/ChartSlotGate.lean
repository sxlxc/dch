module

public import DCH.Hull.ChartSlotPreserve
public import DCH.Hull.ChartRankEnsure
public import DCH.Machine.RegisterMap
import Mathlib.Tactic

/-! The rank probe and installation use registers zero through
eleven. Two additional registers hold the free stack and the next
serial, and the fifteenth saves the release list across the probe.
The allocator returns its chosen slot in the installation register. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Gate
open PointerMachine HeapFrame Kinetic Tournament Parametric Outer.Catalog
open Arena (front)
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

abbrev Wide := PointerMachine.Store (12+3) 6
abbrev Program := Routine (12+3) 6

def route : Fin 9 ↪ Fin (12+3) where
  toFun := ![12,13,6,1,2,5,7,8,14]
  inj' := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

abbrev view (s : Wide) : Slot.Mem := RegisterMap.gather route s

def wire : Script (12+3) 6 := ops [
  .assignment (.copy 14 6),.assignment (.copy 11 5),.assignment (.copy 10 7),
  .assignment (.clear 0),.assignment (.constant 0 4)]

def placed (s : Wide) : Wide :=
  ((((s.put 6 (s.reg 14)).put 5 (s.reg 11)).put 7 (s.reg 10)).put 0 .nil).put 4 (.scalar 0)

def runSlots : Program := .seq 0 (wire.code 0) (RegisterMap.program Slot.carry route)
def program : Program := .seq 0 (Blocks.locate.bank 3) runSlots

theorem wire_runs (s : Wide) : (wire.code 0).Runs s (placed s) 10 s.size := by
  have ev : wire.exec s=some (placed s) := by
    simp [wire,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,placed]
  exact (wire.sound 0 ev).1

variable {j n : ℕ} {ids : List ℕ} {s : Wide} {u : Slot.Mem}

theorem route_runs (s : Wide) (cut : Blocks.Cut s.base ids n j)
    (time : ℕ) (run : Slot.carry.Runs (view (placed s)) u time (s.size+1)) :
    ∃t : Wide,runSlots.Runs s t (11+time) (s.size+1) ∧
      t.heap=u.heap ∧ view t=u ∧
      Blocks.Registers t.base (ids.drop n) (u.reg 5) ∧ t.base.reg 11=front ids .nil := by
  let q := placed s
  let t := RegisterMap.store route q.reg u
  have call := RegisterMap.runs Slot.carry route (placed s).reg run
  unfold view at call
  rw [RegisterMap.store_gather] at call
  have held (i : Fin (12+3)) (out : ∀a,route a≠i) : t.reg i=q.reg i :=
    RegisterMap.outside route q.reg u.reg out
  have reg0 : t.reg 0=q.reg 0 := held _ (by decide)
  have reg3 : t.reg 3=q.reg 3 := held _ (by decide)
  have reg4 : t.reg 4=q.reg 4 := held _ (by decide)
  have reg5 : t.reg 5=u.reg 5 := RegisterMap.inside route q.reg u.reg 5
  have reg9 : t.reg 9=q.reg 9 := held _ (by decide)
  have reg10 : t.reg 10=q.reg 10 := held _ (by decide)
  have reg11 : t.reg 11=q.reg 11 := held _ (by decide)
  exact ⟨t,(Routine.seq_runs 0 (wire_runs s) call).mono le_rfl
    (max_le (Nat.le_succ _) le_rfl),rfl,RegisterMap.gather_store ..,
    ⟨reg0,reg3.trans cut.one,reg4,reg5,reg9.trans cut.blank,reg10.trans cut.current⟩,
    reg11.trans cut.original⟩

theorem preserve (P : Blocks.Code) {after : Blocks.Mem} {cost space : ℕ}
    (go : P.Runs s.base after cost space) :
    (P.bank 3).Runs s (after.extend s.extra) cost space ∧
    (after.extend s.extra).reg 12=s.reg 12 ∧ (after.extend s.extra).reg 13=s.reg 13 := by
  have run := P.bank_runs s.extra go
  rw [Store.extend_base] at run
  refine ⟨run,?_,?_⟩
  · change (after.extend s.extra).reg (Fin.natAdd 12 (0:Fin 3))=s.extra 0
    simp only [Store.extend,Fin.addCases_right]
  · change (after.extend s.extra).reg (Fin.natAdd 12 (1:Fin 3))=s.extra 1
    simp only [Store.extend,Fin.addCases_right]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Gate
