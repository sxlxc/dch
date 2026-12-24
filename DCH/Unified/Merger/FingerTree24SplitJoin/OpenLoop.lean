module

public import DCH.Unified.Merger.FingerTree24SplitJoin.OpenOverflow
public import DCH.Unified.Merger.FingerTree24SplitJoin.OpenLoad
public import DCH.Unified.Merger.FingerTree24SplitJoin.OpenAbsorb
public import DCH.Unified.Merger.FingerTree24SplitJoin.OpenRoot
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

local macro "eval_upd" : tactic =>
  `(tactic| repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (by decide)]))

variable {border : Border}

theorem openLoop_runs :
    ∀ {h H : ℕ} (ctx : NPath h H) (fL fR : NTree h) (mid : Item)
      (items : List Item) (owned frame : Rows) (s : Store24),
    OpenInv border ctx fL fR mid items owned s frame →
    ∃ t owned' root' phi' work,
      splitLoopRoutine.Runs s t work (t.size + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      t.reg rRoot = .ptr root' ∧ t.reg reg6 = .nil ∧ t.reg rNull = .nil ∧
      t.reg reg4 = s.reg reg4 ∧
      OpenTree border H root' items phi' owned' ∧
      work + K_split * phi' ≤ K_split * splitCredit ctx fL fR + (3 * K_split + 1) ∧
      owned'.keys.card ≤ owned.keys.card + (H - h + 1) ∧
      owned.keys.card ≤ owned'.keys.card ∧
      (∀ i, saves i splitStep = true → t.reg i = s.reg i) := by
  intro h H ctx
  induction ctx with
  | @top h =>
      intro fL fR mid items owned frame s inv
      have hparF : ∃ rowL, owned.lookup fL.rootAddr = some rowL ∧ rowL parentField = .ptr fL.rootAddr := by
        cases h with
        | zero => obtain ⟨⟨row, hl, hp, _⟩, _⟩ := inv.hfLNodes; exact ⟨row, hl, hp⟩
        | succ _ => obtain ⟨⟨row, hl, hp, _⟩, _, _⟩ := inv.hfLNodes; exact ⟨row, hl, hp⟩
      obtain ⟨rowL, hlL, hpL⟩ := hparF
      let reg1 := Function.update s.reg reg8 (.ptr fL.rootAddr)
      have hread : (Step.read reg5 parentField reg8).exec s = some ⟨reg1, owned ∪ frame⟩ := by
        have h := Step.exec_read reg5 parentField reg8 (s := s) inv.hregL (inv.hheap ▸ lookup_union_owned hlL)
        rw [Store.put, hpL, inv.hheap] at h; exact h
      have inv1 : OpenInv border NPath.top fL fR mid items owned ⟨reg1, owned ∪ frame⟩ frame :=
        { inv with
          hheap := rfl
          hregRoot := by dsimp only [reg1]; eval_upd; exact inv.hregRoot
          hregNull := by dsimp only [reg1]; eval_upd; exact inv.hregNull
          hregL := by dsimp only [reg1]; eval_upd; exact inv.hregL
          hregMid := by dsimp only [reg1]; eval_upd; exact inv.hregMid
          hregR := by dsimp only [reg1]; eval_upd; exact inv.hregR }
      obtain ⟨t, owned', root', hrootExec, hheap', hdisj', hrRoot', hr6', hrNull', hr4', hmod', hcard'⟩ :=
        openRoot_exec inv1
      have hstepExec : splitStep.exec s = some t :=
        Step.exec_seq hread (Step.exec_ifEq_true (by dsimp only [reg1]; eval_upd; exact inv.hregL.symm) hrootExec)
      have hstepRun := (splitStep.sound rGuard hstepExec).1
      have hallocs : splitStep.allocs = 1 := rfl
      rw [hallocs] at hstepRun
      have hdone : splitLoopRoutine.Runs t t 1 t.size := whileNeq_done (by rw [hr6', hrNull'])
      have hne : s.reg reg6 ≠ s.reg rNull := by rw [inv.hregMid, inv.hregNull]; simp
      have hloop := whileNeq_step hne hstepRun hdone
      have hsSz : s.size = owned.keys.card + frame.keys.card := by
        simp only [Store.size, inv.hheap, rows_union_card inv.hdisj]
      have htSz : t.size = owned'.keys.card + frame.keys.card := by
        simp only [Store.size, hheap', rows_union_card hdisj']
      refine ⟨t, owned', root', splitCredit NPath.top fL fR + 1, splitStep.cost + 2 + 1,
        hloop.mono le_rfl (by omega), hheap', hdisj', hrRoot', hr6', hrNull', ?_, hmod', ?_, by omega, by omega, fun _ ok => saves_reg ok hstepExec⟩
      · rw [hr4']; dsimp only [reg1]; eval_upd
      · rw [Nat.mul_add, Nat.mul_one]; change K_split + 1 + (K_split * _ + K_split) ≤ _; omega
  | @up h H parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer ih =>
      intro fL fR mid items owned frame s inv
      let ctx := NPath.up parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer
      have hparF : ∃ rowL, owned.lookup fL.rootAddr = some rowL ∧ rowL parentField = .ptr parAddr := by
        cases h with
        | zero => obtain ⟨⟨row, hl, hp, _⟩, _⟩ := inv.hfLNodes; exact ⟨row, hl, hp⟩
        | succ _ => obtain ⟨⟨row, hl, hp, _⟩, _, _⟩ := inv.hfLNodes; exact ⟨row, hl, hp⟩
      obtain ⟨rowL, hlL, hpL⟩ := hparF
      let reg1 := Function.update s.reg reg8 (.ptr parAddr)
      have hread : (Step.read reg5 parentField reg8).exec s = some ⟨reg1, owned ∪ frame⟩ := by
        have h := Step.exec_read reg5 parentField reg8 (s := s) inv.hregL (inv.hheap ▸ lookup_union_owned hlL)
        rw [Store.put, hpL, inv.hheap] at h; exact h
      have inv1 : OpenInv border ctx fL fR mid items owned ⟨reg1, owned ∪ frame⟩ frame :=
        { inv with
          hheap := rfl
          hregRoot := by dsimp only [reg1]; eval_upd; exact inv.hregRoot
          hregNull := by dsimp only [reg1]; eval_upd; exact inv.hregNull
          hregL := by dsimp only [reg1]; eval_upd; exact inv.hregL
          hregMid := by dsimp only [reg1]; eval_upd; exact inv.hregMid
          hregR := by dsimp only [reg1]; eval_upd; exact inv.hregR }
      have hparNeL : parAddr ≠ fL.rootAddr := by
        have hp1 := ctx.ctxAddrs_split_perm fL fR mid
        have hp2 := NPath.ctxAddrs_up_perm parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer
        have hnd := (hp1.trans (((hp2.append_right fL.allAddrs).append_right [mid.addr]).append_right fR.allAddrs)).nodup_iff.mp inv.hnodup
        have h1 := List.nodup_append.mp hnd
        have h2 := List.nodup_append.mp h1.1
        have h3 := List.nodup_append.mp h2.1
        exact h3.2.2 parAddr (by simp) fL.rootAddr
          (List.mem_append_right _ ((fL.mem_allNodeAddrs_iff fL.rootAddr).mpr ⟨h, le_rfl, by rw [fL.levelAt_self]; simp⟩))
      have hne85 : reg1 reg8 ≠ reg1 reg5 := by
        dsimp only [reg1]; eval_upd; rw [inv.hregL]; exact fun eq => hparNeL (Word.ptr.inj eq)
      obtain ⟨reg2, hloadExec, hr2Root, hr2_4, _, hr2_6, hr2_7, hr2_8, hr2Null,
        hr2_10, hr2_11, hr2_12, hr2_13, hr2_14, hr2_15, hr2_16, hr2_17, hr2_18⟩ :=
        openLoad_exec inv1 (by dsimp only [reg1]; eval_upd)
      have hr2Root' : reg2 rRoot = .ptr (outer.rootOf parAddr) := by
        rw [hr2Root]; dsimp only [reg1]; eval_upd; exact inv.hregRoot
      have hr2_6' : reg2 reg6 = .ptr mid.addr := by rw [hr2_6]; dsimp only [reg1]; eval_upd; exact inv.hregMid
      have hr2_7' : reg2 reg7 = .ptr fR.rootAddr := by rw [hr2_7]; dsimp only [reg1]; eval_upd; exact inv.hregR
      have hr2_8' : reg2 reg8 = .ptr parAddr := by rw [hr2_8]; dsimp only [reg1]; eval_upd
      have hr2_4' : reg2 reg4 = s.reg reg4 := by rw [hr2_4]; dsimp only [reg1]; eval_upd
      have hne6Null : s.reg reg6 ≠ s.reg rNull := by rw [inv.hregMid, inv.hregNull]; simp
      have hallocs : splitStep.allocs = 1 := rfl
      by_cases hlt3 : lIts.length + rIts.length < 3
      · obtain ⟨t, owned', phi', hcomExec, hheap', hdisj', hrRoot', hr6', hrNull', hr4', hmod', hcred', hcard'⟩ :=
          openAbsorb_exec inv1 hlt3 hr2Root' hr2Null hr2_6' hr2_7' hr2_8'
            hr2_10 hr2_11 hr2_12 hr2_13 hr2_15 hr2_16 hr2_17 hr2_18
        have hstepExec : splitStep.exec s = some t :=
          Step.exec_seq hread (Step.exec_ifEq_false hne85 (Step.exec_seq hloadExec hcomExec))
        have hstepRun := (splitStep.sound rGuard hstepExec).1
        rw [hallocs] at hstepRun
        have hdone : splitLoopRoutine.Runs t t 1 t.size := whileNeq_done (by rw [hr6', hrNull'])
        have hloop := whileNeq_step hne6Null hstepRun hdone
        have hsSz : s.size = owned.keys.card + frame.keys.card := by
          simp only [Store.size, inv.hheap, rows_union_card inv.hdisj]
        have htSz : t.size = owned'.keys.card + frame.keys.card := by
          simp only [Store.size, hheap', rows_union_card hdisj']
        refine ⟨t, owned', outer.rootOf parAddr, phi', splitStep.cost + 2 + 1,
          hloop.mono le_rfl (by omega), hheap', hdisj', hrRoot', hr6', hrNull',
          hr4'.trans hr2_4', hmod', ?_, by omega, by omega, fun _ ok => saves_reg ok hstepExec⟩
        have hmul : K_split * phi' ≤ K_split * splitCredit ctx fL fR + 2 * K_split := by
          have := Nat.mul_le_mul_left K_split hcred'
          rw [Nat.mul_add] at this
          dsimp only [ctx] at this ⊢; omega
        change K_split + 1 + K_split * phi' ≤ K_split * splitCredit ctx fL fR + (3 * K_split + 1)
        omega
      · have heq3 : lIts.length + rIts.length = 3 := by omega
        obtain ⟨u, owned1, pL, pR, i2, hcomExec, hu4, invU, hcredDrop, hcard1⟩ :=
          openOverflow_exec inv1 heq3 hr2Root' hr2Null hr2_6' hr2_7' hr2_8'
            hr2_10 hr2_11 hr2_12 hr2_13 hr2_14 hr2_15 hr2_16 hr2_17 hr2_18
        have hstepExec : splitStep.exec s = some u :=
          Step.exec_seq hread (Step.exec_ifEq_false hne85 (Step.exec_seq hloadExec hcomExec))
        have hstepRun := (splitStep.sound rGuard hstepExec).1
        rw [hallocs] at hstepRun
        obtain ⟨t, owned', root', phi', workRest, hrestRun, hheap', hdisj', hrRoot', hr6', hrNull', hr4',
          hmod', hworkRest, hcardLe', hcardGe', keep⟩ := ih pL pR i2 items owned1 frame u invU
        have hloop := whileNeq_step hne6Null hstepRun hrestRun
        have hsSz : s.size = owned.keys.card + frame.keys.card := by
          simp only [Store.size, inv.hheap, rows_union_card inv.hdisj]
        have huSz : u.size = owned1.keys.card + frame.keys.card := by
          simp only [Store.size, invU.hheap, rows_union_card invU.hdisj]
        have htSz : t.size = owned'.keys.card + frame.keys.card := by
          simp only [Store.size, hheap', rows_union_card hdisj']
        have hHge : h + 1 ≤ H := outer.height_le
        refine ⟨t, owned', root', phi', splitStep.cost + 2 + workRest,
          hloop.mono le_rfl (by omega), hheap', hdisj', hrRoot', hr6', hrNull',
          hr4'.trans (hu4.trans hr2_4'), hmod', ?_, by omega, by omega,
          fun i ok => (keep i ok).trans (saves_reg ok hstepExec)⟩
        have hmul : K_split * splitCredit outer pL pR + K_split = K_split * splitCredit ctx fL fR := by
          dsimp only [ctx]; rw [← hcredDrop, Nat.mul_add, Nat.mul_one]
        change K_split + workRest + K_split * phi' ≤ K_split * splitCredit ctx fL fR + (3 * K_split + 1)
        omega
