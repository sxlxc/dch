module

public import DCH.Hull.ChartSlotGroveBorrowed
public import DCH.Machine.RegisterBank
import Mathlib.Tactic

/-! Save the published occurrence and the child packet across both linking passes and restore them in the dispatch registers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
open PointerMachine Merger Merger.Physical Merger.Physical.BridgeCode FingerTree.Code
open Merger.Physical.SourceSplice
open scoped Classical

variable {h k : Storage} {w : Word} {ids xs : List ℕ}

open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete.Physical.ExtractorMove (Local)
open Merger.Physical.SharedHandle.Alignment (locate Item)
open Merger.Physical.SharedHandle.Creation (Ready)
open JoinDelete.Physical.ForkPath (Packet)
open JoinDelete.Physical.ForkPath.Borrowed.Compact
variable {D : JoinDelete.Physical.Directory} {s t : Store 16 9}
    {m : Memory} {dir l r i : ℕ} {A B : List Cell} {es : List Item}
    {I : Inputs} {p : Point} {d : Bool} {L : List Point} {loc : Point → ℕ}


abbrev sector (s : Store 16 9) : Local := Store.base (K:=6) s
abbrev hold (s : Store 16 9) : Fin 6 → Word := Store.extra (R:=10) s

def Saved (s t : Store 16 9) :=
  t.reg 12=s.reg 12 ∧ t.reg 13=s.reg 13 ∧ t.reg 14=s.reg 14 ∧ t.reg 15=s.reg 15

theorem Saved.trans {u : Store 16 9} (a : Saved s t) (b : Saved t u) : Saved s u :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,b.2.2.1.trans a.2.2.1,b.2.2.2.trans a.2.2.2⟩

def park : Script 16 9 :=
  ops [.assignment (.copy 0 10),.assignment (.copy 1 11)]

def resume : Script 16 9 :=
  ops [.assignment (.copy 10 0),.assignment (.copy 11 1)]

def wake : Routine 16 9 :=
  .seq 0 (park.code 0) (.seq 0 (setLinks.bank 6) (resume.code 0))

theorem wake_runs (s : Store 16 9) (source : Ready m I dir l r A B es) (same : m.heap=s.heap)
    (old : Clean m.heap I (locate es)) (bases : BasesFrom D A B)
    (ns : Pointers s.heap (s.reg 2) ids (I.visible.map (locate es)))
    (apart : ids.Disjoint (I.visible.map (locate es))) :
    ∃t,wake.Runs s t (36*I.visible.length+55) s.size ∧
      t.heap=publicFields m.heap I (locate es) ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧ Saved s t ∧
      Ready ⟨m.regs,t.heap⟩ I dir l r A B es ∧
      Stored D dir l r A B I (locate es) t.heap := by
  let a := (s.put 10 (s.reg 0)).put 11 (s.reg 1)
  have ev : park.exec s=some a := by simp [park,ops,Script.exec,Atom.exec,Assignment.eval,a,Store.put]
  obtain ⟨u,step,heap,revised,good⟩ := activate (sector a) source same old bases ns apart
  have bank := setLinks.bank_runs (hold a) step
  unfold sector hold at bank
  rw [Store.extend_base] at bank
  let b := u.extend (hold a)
  let t := (b.put 0 (b.reg 10)).put 1 (b.reg 11)
  have last : resume.exec b=some t := by simp [resume,ops,Script.exec,Atom.exec,Assignment.eval,t,Store.put]
  have run := Routine.seq_runs 0 (park.sound 0 ev).1
    (Routine.seq_runs 0 bank (resume.sound 0 last).1)
  refine ⟨t,run.mono ?_ ?_,heap,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,revised,good⟩
  · rw [show park.cost=4 by decide, show resume.cost=4 by decide]
    omega
  · exact max_le le_rfl (max_le le_rfl step.output_size)


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
