module
public import DCH.Unified.Merger.SpineCore.PinMaskedTick
import DCH.Machine.Untouched
import Mathlib.Tactic

@[expose] public section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine SpineCore.Init.Pin

private def Keeps (p : Program) (r : Fin 35) := ∀ pc, (p.code pc).destination ≠ some r

private theorem seqKeeps {p q : Program} {r} (a : Keeps p r) (b : Keeps q r) :
    Keeps (.seq 20 p q) r := by
  intro pc
  refine Fin.addCases (fun i => ?_) (fun i => ?_) pc
  · specialize a i
    cases e : p.code i <;> simp_all [Routine.seq, Instruction.destination, FingerTree.Code.Link.rename]
  specialize b i
  cases e : q.code i <;> simp_all [Routine.seq, Instruction.destination, FingerTree.Code.Link.rename]

private theorem branchKeeps {p q : Program} {r i j} (a : Keeps p r) (b : Keeps q r) :
    Keeps (.branch (.equal i j) p q) r := by
  intro pc
  refine Fin.cases (by change none ≠ some r; simp) (fun pc => Fin.addCases (fun k => ?_) (fun k => ?_) pc) pc
  · specialize a k
    cases e : p.code k <;> simp_all [Routine.branch, Instruction.destination, FingerTree.Code.Link.rename]
  specialize b k
  cases e : q.code k <;> simp_all [Routine.branch, Instruction.destination, FingerTree.Code.Link.rename]

private theorem bankKeeps (p : Routine 16 10) {r : Fin 35} (outside : 16 ≤ r.val) :
    Keeps (p.bank 19) r := by
  have ne (i : Fin 16) : Fin.castAdd 19 i ≠ r := by
    intro e
    have h := congrArg Fin.val e
    change i.val = r.val at h
    omega
  intro pc
  cases e : p.code pc <;> simp [Routine.bank, e, Instruction.registers, Instruction.destination, ne]

private theorem testKeeps (high : Bool) {r : Fin 35} (h : r = 25 ∨ r = 27) : Keeps (test high) r := by
  apply seqKeeps _ (bankKeeps _ (by rcases h with rfl | rfl <;> decide))
  rcases h with rfl | rfl <;> cases high <;> unfold Keeps <;> decide +kernel

private theorem tickMaskedKeeps {r : Fin 35} (h : r = 25 ∨ r = 27) : Keeps tickMasked r := by
  apply branchKeeps _ (seqKeeps (testKeeps true h) (branchKeeps (seqKeeps (testKeeps false h) (seqKeeps _ _)) _))
  all_goals rcases h with rfl | rfl <;> unfold Keeps <;> decide +kernel

theorem tickMaskedSaved {s y : Machine} (go : tickMasked.Runs s y n p) : y.reg 25 = s.reg 25 ∧ y.reg 27 = s.reg 27 := by
  obtain ⟨_,_,run⟩ := go
  exact ⟨trace_reg 25 run (tickMaskedKeeps (.inl rfl)), trace_reg 27 run (tickMaskedKeeps (.inr rfl))⟩

end DCH.Unified.Merger.SpineBack
