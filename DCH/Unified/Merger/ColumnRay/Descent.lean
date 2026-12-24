module
public import DCH.Unified.Merger.ColumnRay.Focus
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical

def descend : Prog24 := .seq rGuard (searchEnterStep.toRoutine rGuard)
  (.seq rGuard searchPairLoop (.seq rGuard (searchPairFinishStep.toRoutine rGuard)
    (.seq rGuard searchSingleLoop (searchSingleFinishStep.toRoutine rGuard))))

/-- Finish the verified search from whichever endpoint first brackets the key. -/
theorem descend_runs {H hTop iTop : ℕ} {tree : NTree H} {owned frame : Rows} {x : ℝ}
    {reg2 : Fin R → Word} (ctx : SearchCtx tree owned x)
    (hbr : BracketInv tree x hTop iTop reg2) :
    ∃ fin, descend.Runs ⟨reg2,owned ∪ frame⟩ ⟨fin,owned ∪ frame⟩
      (C_search*(1+hTop)) (owned ∪ frame).keys.card ∧ fin rItem = predWord tree.inOrder x := by

  obtain ⟨reg3, hst2, hent⟩ := searchEnterStep_exec (frame := frame) ctx hbr
  have hrun2 := (searchEnterStep.sound rGuard hst2).1
  rw [searchEnterStep_allocs, Nat.add_zero] at hrun2

  have htail : ∃ (fin : Fin R → Word) (wTail : ℕ),
      (Routine.seq rGuard searchPairLoop
        (Routine.seq rGuard (searchPairFinishStep.toRoutine rGuard)
          (Routine.seq rGuard searchSingleLoop (searchSingleFinishStep.toRoutine rGuard)))).Runs
        ⟨reg3, owned ∪ frame⟩ ⟨fin, owned ∪ frame⟩ wTail (owned ∪ frame).keys.card ∧
      fin rItem = predWord tree.inOrder x ∧
      wTail ≤ hTop * (searchPairStep.cost + 3) + hTop * (searchSingleStep.cost + 3) +
        searchPairFinishStep.cost + searchSingleFinishStep.cost + 10 := by

    have hrun456 : ∀ (hS : ℕ) (rg4 : Fin R → Word),
        (DoneInv tree x rg4 ∨ (∃ j, PairInv tree x 0 j rg4) ∨ (∃ j, SingleInv tree x hS j rg4)) →
        ∃ (fin : Fin R → Word) (w456 : ℕ),
          (Routine.seq rGuard (searchPairFinishStep.toRoutine rGuard)
            (Routine.seq rGuard searchSingleLoop (searchSingleFinishStep.toRoutine rGuard))).Runs
            ⟨rg4, owned ∪ frame⟩ ⟨fin, owned ∪ frame⟩ w456 (owned ∪ frame).keys.card ∧
          fin rItem = predWord tree.inOrder x ∧
          w456 ≤ hS * (searchSingleStep.cost + 3) + searchPairFinishStep.cost + searchSingleFinishStep.cost + 6 := by
      intro hS rg4 hpre4
      obtain ⟨rg5, hst4, hpost4⟩ := searchPairFinishStep_exec (frame := frame) ctx hpre4
      have hrun4 := (searchPairFinishStep.sound rGuard hst4).1
      rw [searchPairFinishStep_allocs, Nat.add_zero] at hrun4
      rcases hpost4 with hdone5 | ⟨j, hs5, h4Z, h4Ne⟩
      · have hrun5 : searchSingleLoop.Runs ⟨rg5, owned ∪ frame⟩ ⟨rg5, owned ∪ frame⟩ 1 (owned ∪ frame).keys.card :=
          whileNeq_done (by change rg5 reg4 = rg5 rNull; rw [hdone5.hreg4, hdone5.hnull])
        obtain ⟨fin, hst6, hres6⟩ := searchSingleFinishStep_exec (frame := frame) ctx (.inl hdone5)
        have hrun6 := (searchSingleFinishStep.sound rGuard hst6).1
        rw [searchSingleFinishStep_allocs, Nat.add_zero] at hrun6
        have h56 := Routine.seq_runs rGuard hrun5 hrun6
        have h456 := Routine.seq_runs rGuard hrun4 h56
        exact ⟨fin, searchPairFinishStep.cost + 1 + (1 + 1 + searchSingleFinishStep.cost),
          h456.mono le_rfl (by simp only [Store.size, max_self]; exact le_rfl), hres6, by omega⟩
      · obtain ⟨j0, rg6, w5, hrun5, hs6, hw5⟩ := searchSingleLoop_runs (frame := frame) ctx hS j rg5 hs5 h4Z h4Ne
        obtain ⟨fin, hst6, hres6⟩ := searchSingleFinishStep_exec (frame := frame) ctx (.inr ⟨j0, hs6⟩)
        have hrun6 := (searchSingleFinishStep.sound rGuard hst6).1
        rw [searchSingleFinishStep_allocs, Nat.add_zero] at hrun6
        have h56 := Routine.seq_runs rGuard hrun5 hrun6
        have h456 := Routine.seq_runs rGuard hrun4 h56
        exact ⟨fin, searchPairFinishStep.cost + 1 + (w5 + 1 + searchSingleFinishStep.cost),
          h456.mono le_rfl (by simp only [Store.size, max_self]; exact le_rfl), hres6, by omega⟩
    rcases hent with hdone3 | ⟨jP, hp3⟩ | ⟨hs3, h43⟩
    · have hrun3 : searchPairLoop.Runs ⟨reg3, owned ∪ frame⟩ ⟨reg3, owned ∪ frame⟩ 1 (owned ∪ frame).keys.card :=
        whileNeq_done (by change reg3 reg4 = reg3 rNull; rw [hdone3.hreg4, hdone3.hnull])
      obtain ⟨fin, w456, hr456, hres, hw456⟩ := hrun456 0 reg3 (.inl hdone3)
      have hfull := Routine.seq_runs rGuard hrun3 hr456
      exact ⟨fin, 1 + 1 + w456, hfull.mono le_rfl (by simp only [max_self]; exact le_rfl), hres, by omega⟩
    · obtain ⟨rg4, w3, hrun3, hpost3⟩ := searchPairLoop_runs (frame := frame) ctx hTop jP reg3 hp3
      rcases hpost3 with ⟨hp4, hw3⟩ | ⟨hS, jS, hleS, hs4, _, hw3⟩
      · obtain ⟨fin, w456, hr456, hres, hw456⟩ := hrun456 0 rg4 (.inr (.inl hp4))
        have hfull := Routine.seq_runs rGuard hrun3 hr456
        exact ⟨fin, w3 + 1 + w456, hfull.mono le_rfl (by simp only [max_self]; exact le_rfl), hres, by omega⟩
      · obtain ⟨fin, w456, hr456, hres, hw456⟩ := hrun456 hS rg4 (.inr (.inr ⟨jS, hs4⟩))
        have hfull := Routine.seq_runs rGuard hrun3 hr456
        have hmul1 : (hTop - hS) * (searchPairStep.cost + 3) ≤ hTop * (searchPairStep.cost + 3) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        have hmul2 : hS * (searchSingleStep.cost + 3) ≤ hTop * (searchSingleStep.cost + 3) :=
          Nat.mul_le_mul_right _ hleS
        exact ⟨fin, w3 + 1 + w456, hfull.mono le_rfl (by simp only [max_self]; exact le_rfl), hres, by omega⟩
    · have hrun3 : searchPairLoop.Runs ⟨reg3, owned ∪ frame⟩ ⟨reg3, owned ∪ frame⟩ 1 (owned ∪ frame).keys.card :=
        whileNeq_done (by change reg3 reg4 = reg3 rNull; rw [h43, hs3.hnull])
      obtain ⟨fin, w456, hr456, hres, hw456⟩ := hrun456 hTop reg3 (.inr (.inr ⟨iTop, hs3⟩))
      have hfull := Routine.seq_runs rGuard hrun3 hr456
      exact ⟨fin, 1 + 1 + w456, hfull.mono le_rfl (by simp only [max_self]; exact le_rfl), hres, by omega⟩
  obtain ⟨fin, wTail, hrunTail, hresFin, hwTail⟩ := htail
  have h2T := Routine.seq_runs rGuard hrun2 hrunTail
  refine ⟨fin,h2T.mono ?_ (by simp [Store.size]),hresFin⟩
  unfold C_search
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_comm hTop] at *
  omega

end DCH.Unified.Merger.ColumnRay
