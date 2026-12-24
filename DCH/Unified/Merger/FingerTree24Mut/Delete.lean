module

public import DCH.Unified.Merger.FingerTree24Mut.DeleteLeft
import Mathlib.Tactic

/-! Upward underflow repair loop (`repairLoopRoutine`), bottom/internal item deletion (`deletePreStep`), and main amortized `O(1)` deletion theorem (`deleteItemRoutine_runs`). -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24Mut

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open DCH.Unified.Merger.FingerTree24
open scoped Classical

local macro "eval_upd" : tactic =>
  `(tactic| repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (by decide)]))

/-- One upward repair iteration: handles root collapse, right-sibling borrow/fuse, and
left-sibling borrow/fuse with zero allocations and real hardware `.release`. -/
def repairStep : Step R 10 :=
  Step.seqList [
    .read reg4 parentField reg5,
    .ifEq reg5 reg4
      rootCollapseStep
      (Step.seqList [
        .read reg5 child0Field reg10,
        .read reg5 child1Field reg11,
        .read reg5 child2Field reg12,
        .read reg5 child3Field reg13,
        .read reg5 item0Field reg15,
        .read reg5 item1Field reg16,
        .read reg5 item2Field reg17,
        .ifEq reg4 reg10
          (Step.seqList [
            .read reg11 item0Field reg18,
            .read reg11 item1Field reg19,
            .ifEq reg19 rNull fuseRightStep borrowRightStep
          ])
          (Step.seqList [
            .ifEq reg4 reg11
              (Step.seqList [.copy reg10 reg6, .copy reg15 reg7])
              (.ifEq reg4 reg12
                (Step.seqList [.copy reg11 reg6, .copy reg16 reg7])
                (Step.seqList [.copy reg12 reg6, .copy reg17 reg7])),
            .read reg6 item1Field reg19,
            .ifEq reg19 rNull fuseLeftStep borrowLeftStep
          ])
      ])
  ]

def repairLoopRoutine : Routine R 10 :=
  repeatWhileNeq reg4 rNull rGuard (repairStep.toRoutine rGuard)

def K_del : ℕ := repairStep.cost + 3

theorem repairStep_allocs : repairStep.allocs = 0 := rfl

/-- Helper reading all 7 structural fields of `par` (`reg5`) into `reg10..reg13` and `reg15..reg17`. -/
theorem readPar7_exec {reg : Fin R → Word} {owned frame : Rows} {parAddr : ℕ} {rPar : Record}
    (hp : reg reg5 = .ptr parAddr) (hl : owned.lookup parAddr = some rPar) :
    (Step.seqList [
      .read reg5 child0Field reg10, .read reg5 child1Field reg11,
      .read reg5 child2Field reg12, .read reg5 child3Field reg13,
      .read reg5 item0Field reg15, .read reg5 item1Field reg16,
      .read reg5 item2Field reg17]).exec ⟨reg, owned ∪ frame⟩ =
    some ⟨Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update reg reg10 (rPar child0Field)) reg11 (rPar child1Field))
      reg12 (rPar child2Field)) reg13 (rPar child3Field)) reg15 (rPar item0Field))
      reg16 (rPar item1Field)) reg17 (rPar item2Field), owned ∪ frame⟩ := by
  let r1 := Function.update reg reg10 (rPar child0Field)
  let r2 := Function.update r1 reg11 (rPar child1Field)
  let r3 := Function.update r2 reg12 (rPar child2Field)
  let r4 := Function.update r3 reg13 (rPar child3Field)
  let r5 := Function.update r4 reg15 (rPar item0Field)
  let r6 := Function.update r5 reg16 (rPar item1Field)
  have h1 : (Step.read reg5 child0Field reg10).exec ⟨reg, owned ∪ frame⟩ = some ⟨r1, owned ∪ frame⟩ :=
    Step.exec_read reg5 child0Field reg10 hp (lookup_union_owned hl)
  have h2 : (Step.read reg5 child1Field reg11).exec ⟨r1, owned ∪ frame⟩ = some ⟨r2, owned ∪ frame⟩ :=
    Step.exec_read reg5 child1Field reg11 (by dsimp only [r1]; eval_upd; exact hp) (lookup_union_owned hl)
  have h3 : (Step.read reg5 child2Field reg12).exec ⟨r2, owned ∪ frame⟩ = some ⟨r3, owned ∪ frame⟩ :=
    Step.exec_read reg5 child2Field reg12 (by dsimp only [r2, r1]; eval_upd; exact hp) (lookup_union_owned hl)
  have h4 : (Step.read reg5 child3Field reg13).exec ⟨r3, owned ∪ frame⟩ = some ⟨r4, owned ∪ frame⟩ :=
    Step.exec_read reg5 child3Field reg13 (by dsimp only [r3, r2, r1]; eval_upd; exact hp) (lookup_union_owned hl)
  have h5 : (Step.read reg5 item0Field reg15).exec ⟨r4, owned ∪ frame⟩ = some ⟨r5, owned ∪ frame⟩ :=
    Step.exec_read reg5 item0Field reg15 (by dsimp only [r4, r3, r2, r1]; eval_upd; exact hp) (lookup_union_owned hl)
  have h6 : (Step.read reg5 item1Field reg16).exec ⟨r5, owned ∪ frame⟩ = some ⟨r6, owned ∪ frame⟩ :=
    Step.exec_read reg5 item1Field reg16 (by dsimp only [r5, r4, r3, r2, r1]; eval_upd; exact hp) (lookup_union_owned hl)
  have h7 := Step.exec_read reg5 item2Field reg17 (s := ⟨r6, owned ∪ frame⟩)
    (by dsimp only [r6, r5, r4, r3, r2, r1]; eval_upd; exact hp) (lookup_union_owned hl)
  exact Step.exec_seq h1 (Step.exec_seq h2 (Step.exec_seq h3 (Step.exec_seq h4 (Step.exec_seq h5 (Step.exec_seq h6 h7)))))

theorem repairStep_exec {h H : ℕ} {ctx : NPath h H} {uAddr : ℕ} {u : UnderFocus h}
    {items : List Item} {owned frame : Rows} {s : Store24}
    (hinv : UnderInv ctx uAddr u items owned s frame) :
    ∃ t, repairStep.exec s = some t ∧ RepairStepPost H items (underCredit ctx u) t frame := by
  cases s with | mk reg hp =>
  have hh := hinv.hheap; dsimp only at hh; subst hp
  cases ctx with
  | top =>
      have hlU : ∃ rU, owned.lookup uAddr = some rU ∧ rU parentField = .ptr uAddr := by
        cases h with
        | zero => cases u; obtain ⟨rU, hlU, hpU, _⟩ := hinv.huNodes; exact ⟨rU, hlU, hpU⟩
        | succ _ => obtain ⟨⟨rU, hlU, hpU, _⟩, _⟩ := hinv.huNodes; exact ⟨rU, hlU, hpU⟩
      obtain ⟨rU, hlU, hpU⟩ := hlU
      let reg1 := Function.update reg reg5 (.ptr uAddr)
      have hst1 : (Step.read reg4 parentField reg5).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
        have h := Step.exec_read reg4 parentField reg5 (s := ⟨reg, owned ∪ frame⟩) hinv.hregUnder (lookup_union_owned hlU)
        rw [Store.put, hpU] at h; exact h
      have hinv1 : UnderInv (.top : NPath h h) uAddr u items owned ⟨reg1, owned ∪ frame⟩ frame :=
        { hinv with
          hregRoot := by dsimp only [reg1]; eval_upd; exact hinv.hregRoot
          hregNull := by dsimp only [reg1]; eval_upd; exact hinv.hregNull
          hregUnder := by dsimp only [reg1]; eval_upd; exact hinv.hregUnder }
      obtain ⟨t, hrc, hpost⟩ := rootCollapseStep_exec hinv1
      refine ⟨t, Step.exec_seq hst1 (Step.exec_ifEq_true ?_ hrc), hpost⟩
      change reg1 reg5 = reg1 reg4
      dsimp only [reg1]; eval_upd; exact hinv.hregUnder.symm
  | up parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer =>
      have hparNeU : parAddr ≠ uAddr := by
        have hperm : ((NPath.up parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer).underAllAddrs uAddr u).Perm
            (outer.ctxAddrs ++ [parAddr] ++ lIts.map Item.addr ++ rIts.map Item.addr ++
              lCs.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++ u.allAddrs uAddr) :=
          ((NPath.up parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer).ctxAddrs_under_perm uAddr u).trans
            ((NPath.ctxAddrs_up_perm parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer).append_right _)
        have hnd := (hperm.nodup_iff).mp hinv.hnodup
        have huMem : uAddr ∈ u.allAddrs uAddr := by
          cases h with | zero => cases u; simp [UnderFocus.allAddrs] | succ _ => simp [UnderFocus.allAddrs]
        exact nodup_ne_of_mem_lr hnd (by simp) huMem
      have hlU : ∃ rU, owned.lookup uAddr = some rU ∧ rU parentField = .ptr parAddr := by
        cases h with
        | zero => cases u; obtain ⟨rU, hlU, hpU, _⟩ := hinv.huNodes; exact ⟨rU, hlU, hpU⟩
        | succ _ => obtain ⟨⟨rU, hlU, hpU, _⟩, _⟩ := hinv.huNodes; exact ⟨rU, hlU, hpU⟩
      obtain ⟨rU, hlU, hpU⟩ := hlU
      obtain ⟨⟨rPar, hlPar, _, hc0Par, hc1Par, hc2Par, hc3Par, hi0Par, hi1Par, hi2Par⟩, _, hlchPar, hrchPar, _⟩ := hinv.hctxNodes
      let reg1 := Function.update reg reg5 (.ptr parAddr)
      have hst1 : (Step.read reg4 parentField reg5).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
        have h := Step.exec_read reg4 parentField reg5 (s := ⟨reg, owned ∪ frame⟩) hinv.hregUnder (lookup_union_owned hlU)
        rw [Store.put, hpU] at h; exact h
      have hr4U : reg reg4 = .ptr uAddr := hinv.hregUnder
      have hneParU : reg1 reg5 ≠ reg1 reg4 := by
        dsimp only [reg1]; eval_upd; rw [hr4U]; exact fun e => hparNeU (Word.ptr.inj e)
      have hst7 := readPar7_exec (reg := reg1) (frame := frame) (by dsimp only [reg1]; eval_upd) hlPar
      let regP := Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update reg1 reg10 (rPar child0Field)) reg11 (rPar child1Field))
        reg12 (rPar child2Field)) reg13 (rPar child3Field)) reg15 (rPar item0Field))
        reg16 (rPar item1Field)) reg17 (rPar item2Field)
      have hwrap : ∀ (t : Store24),
          (Step.ifEq reg4 reg10
            (Step.seqList [.read reg11 item0Field reg18, .read reg11 item1Field reg19, .ifEq reg19 rNull fuseRightStep borrowRightStep])
            (Step.seqList [
              .ifEq reg4 reg11 (Step.seqList [.copy reg10 reg6, .copy reg15 reg7])
                (.ifEq reg4 reg12 (Step.seqList [.copy reg11 reg6, .copy reg16 reg7])
                  (Step.seqList [.copy reg12 reg6, .copy reg17 reg7])),
              .read reg6 item1Field reg19,
              .ifEq reg19 rNull fuseLeftStep borrowLeftStep])).exec ⟨regP, owned ∪ frame⟩ = some t →
          repairStep.exec ⟨reg, owned ∪ frame⟩ = some t := fun t ht => by
        refine Step.exec_seq hst1 (Step.exec_ifEq_false hneParU ?_)
        have h7 := hst7
        simp only [Step.seqList, Step.exec, Option.bind_eq_some_iff] at h7 ⊢
        rcases h7 with ⟨a1, ha1, a2, ha2, a3, ha3, a4, ha4, a5, ha5, a6, ha6, ha7⟩
        exact ⟨a1, ha1, a2, ha2, a3, ha3, a4, ha4, a5, ha5, a6, ha6, ⟨regP, owned ∪ frame⟩, ha7, ht⟩
      have hrPRoot : regP rRoot = .ptr (outer.rootOf parAddr) := by dsimp only [regP, reg1]; eval_upd; exact hinv.hregRoot
      have hrPNull : regP rNull = .nil := by dsimp only [regP, reg1]; eval_upd; exact hinv.hregNull
      have hrP4 : regP reg4 = .ptr uAddr := by dsimp only [regP, reg1]; eval_upd; exact hinv.hregUnder
      have hrP5 : regP reg5 = .ptr parAddr := by dsimp only [regP, reg1]; eval_upd
      have hrP10 : regP reg10 = rPar child0Field := by dsimp only [regP]; eval_upd
      have hrP11 : regP reg11 = rPar child1Field := by dsimp only [regP]; eval_upd
      have hrP12 : regP reg12 = rPar child2Field := by dsimp only [regP]; eval_upd
      have hrP13 : regP reg13 = rPar child3Field := by dsimp only [regP]; eval_upd
      have hrP15 : regP reg15 = rPar item0Field := by dsimp only [regP]; eval_upd
      have hrP16 : regP reg16 = rPar item1Field := by dsimp only [regP]; eval_upd
      have hrP17 : regP reg17 = rPar item2Field := by dsimp only [regP]; eval_upd
      -- Split on `lCs` (`[]`, `[sib]`, `[lc0, sib]`, `[lc0, lc1, sib]`)!
      match lCs, lIts, hlenL with
      | [], [], _ =>
          match rCs, rIts, hlenR, hlo with
          | [], [], _, hlo => simp at hlo
          | sib :: rCs', sep :: rIts', hlenR, hlo =>
              have hEq10 : regP reg4 = regP reg10 := by rw [hrP4, hrP10, hc0Par]; simp [optPtr]
              have hsibSt : sib.NodesStored owned parAddr := hrchPar sib (by simp)
              cases h with
              | zero =>
                  cases u
                  obtain ⟨⟨rSib, hlSib, _, _, _, _, _, hi0Sib, hi1Sib, _⟩, _⟩ := hsibSt
                  cases hsibI : sib.items with
                  | nil => have := sib.hlo; rw [hsibI] at this; simp at this
                  | cons s0 sTail =>
                      let regR1 := Function.update regP reg18 (.ptr s0.addr)
                      let regR2 := Function.update regR1 reg19 (optPtr (sTail[0]?.map Item.addr))
                      have hstR1 : (Step.read reg11 item0Field reg18).exec ⟨regP, owned ∪ frame⟩ = some ⟨regR1, owned ∪ frame⟩ := by
                        have h := Step.exec_read reg11 item0Field reg18 (s := ⟨regP, owned ∪ frame⟩)
                          (by change regP reg11 = _; rw [hrP11, hc1Par]; simp [optPtr, NTree.rootAddr]) (lookup_union_owned hlSib)
                        rw [Store.put, hi0Sib, hsibI] at h; simpa [regR1, optPtr] using h
                      have hstR2 : (Step.read reg11 item1Field reg19).exec ⟨regR1, owned ∪ frame⟩ = some ⟨regR2, owned ∪ frame⟩ := by
                        have h := Step.exec_read reg11 item1Field reg19 (s := ⟨regR1, owned ∪ frame⟩)
                          (by change regR1 reg11 = _; dsimp only [regR1]; eval_upd; rw [hrP11, hc1Par]; simp [optPtr, NTree.rootAddr]) (lookup_union_owned hlSib)
                        rw [Store.put, hi1Sib, hsibI] at h; simpa [regR2] using h
                      cases sTail with
                      | nil =>
                          obtain ⟨t, hft, hpost⟩ := fuseRightStep_exec_zero (reg := regR2) hinv hsibI
                            (by dsimp only [regR2, regR1]; eval_upd; exact hrPRoot)
                            (by dsimp only [regR2, regR1]; eval_upd; exact hrPNull)
                            (by dsimp only [regR2, regR1]; eval_upd; exact hrP4)
                            (by dsimp only [regR2, regR1]; eval_upd; exact hrP5)
                            (by dsimp only [regR2, regR1]; eval_upd; rw [hrP10, hc0Par]; simp [optPtr])
                            (by dsimp only [regR2, regR1]; eval_upd; rw [hrP11, hc1Par]; simp [optPtr, NTree.rootAddr])
                            (by dsimp only [regR2, regR1]; eval_upd; rw [hrP12, hc2Par]; simp [List.getElem?_map])
                            (by dsimp only [regR2, regR1]; eval_upd; rw [hrP13, hc3Par]; simp [List.getElem?_map])
                            (by dsimp only [regR2, regR1]; eval_upd; rw [hrP15, hi0Par]; simp [optPtr])
                            (by dsimp only [regR2, regR1]; eval_upd; rw [hrP16, hi1Par]; simp)
                            (by dsimp only [regR2, regR1]; eval_upd; rw [hrP17, hi2Par]; simp)
                            (by dsimp only [regR2, regR1]; eval_upd)
                          exact ⟨t, hwrap t (Step.exec_ifEq_true hEq10 (Step.exec_seq hstR1 (Step.exec_seq hstR2
                            (Step.exec_ifEq_true (by dsimp only [regR2, regR1]; eval_upd; exact hrPNull.symm) hft)))), hpost⟩
                      | cons s1 sRest =>
                          obtain ⟨t, hbt, hpost⟩ := borrowRightStep_exec_zero (reg := regR2) hinv hsibI
                            (by dsimp only [regR2, regR1]; eval_upd; exact hrPRoot)
                            (by dsimp only [regR2, regR1]; eval_upd; exact hrPNull)
                            (by dsimp only [regR2, regR1]; eval_upd; exact hrP4)
                            (by dsimp only [regR2, regR1]; eval_upd; exact hrP5)
                            (by dsimp only [regR2, regR1]; eval_upd; rw [hrP11, hc1Par]; simp [optPtr, NTree.rootAddr])
                            (by dsimp only [regR2, regR1]; eval_upd; rw [hrP15, hi0Par]; simp [optPtr])
                            (by dsimp only [regR2, regR1]; eval_upd)
                            (by dsimp only [regR2]; eval_upd; rfl)
                          exact ⟨t, hwrap t (Step.exec_ifEq_true hEq10 (Step.exec_seq hstR1 (Step.exec_seq hstR2
                            (Step.exec_ifEq_false (by
                              change regR2 reg19 ≠ regR2 rNull
                              have h19 : regR2 reg19 = .ptr s1.addr := by dsimp only [regR2]; eval_upd; rfl
                              have hN : regR2 rNull = .nil := by dsimp only [regR2, regR1]; eval_upd; exact hrPNull
                              rw [h19, hN]; simp) hbt)))), hpost⟩
              | succ k =>
                  obtain ⟨⟨rSib, hlSib, _, _, _, _, _, hi0Sib, hi1Sib, _⟩, _, _⟩ := hsibSt
                  cases hsibI : sib.items with
                  | nil => have := sib.hlo; rw [hsibI] at this; simp at this
                  | cons s0 sTail =>
                      let regR1 := Function.update regP reg18 (.ptr s0.addr)
                      let regR2 := Function.update regR1 reg19 (optPtr (sTail[0]?.map Item.addr))
                      have hstR1 : (Step.read reg11 item0Field reg18).exec ⟨regP, owned ∪ frame⟩ = some ⟨regR1, owned ∪ frame⟩ := by
                        have h := Step.exec_read reg11 item0Field reg18 (s := ⟨regP, owned ∪ frame⟩)
                          (by change regP reg11 = _; rw [hrP11, hc1Par]; simp [optPtr, NTree.rootAddr]) (lookup_union_owned hlSib)
                        rw [Store.put, hi0Sib, hsibI] at h; simpa [regR1, optPtr] using h
                      have hstR2 : (Step.read reg11 item1Field reg19).exec ⟨regR1, owned ∪ frame⟩ = some ⟨regR2, owned ∪ frame⟩ := by
                        have h := Step.exec_read reg11 item1Field reg19 (s := ⟨regR1, owned ∪ frame⟩)
                          (by change regR1 reg11 = _; dsimp only [regR1]; eval_upd; rw [hrP11, hc1Par]; simp [optPtr, NTree.rootAddr]) (lookup_union_owned hlSib)
                        rw [Store.put, hi1Sib, hsibI] at h; simpa [regR2] using h
                      cases sTail with
                      | nil =>
                          obtain ⟨t, hft, hpost⟩ := fuseRightStep_exec_succ (c := u) (reg := regR2) hinv hsibI
                            (by dsimp only [regR2, regR1]; eval_upd; exact hrPRoot)
                            (by dsimp only [regR2, regR1]; eval_upd; exact hrPNull)
                            (by dsimp only [regR2, regR1]; eval_upd; exact hrP4)
                            (by dsimp only [regR2, regR1]; eval_upd; exact hrP5)
                            (by dsimp only [regR2, regR1]; eval_upd; rw [hrP10, hc0Par]; simp [optPtr])
                            (by dsimp only [regR2, regR1]; eval_upd; rw [hrP11, hc1Par]; simp [optPtr, NTree.rootAddr])
                            (by dsimp only [regR2, regR1]; eval_upd; rw [hrP12, hc2Par]; simp [List.getElem?_map])
                            (by dsimp only [regR2, regR1]; eval_upd; rw [hrP13, hc3Par]; simp [List.getElem?_map])
                            (by dsimp only [regR2, regR1]; eval_upd; rw [hrP15, hi0Par]; simp [optPtr])
                            (by dsimp only [regR2, regR1]; eval_upd; rw [hrP16, hi1Par]; simp)
                            (by dsimp only [regR2, regR1]; eval_upd; rw [hrP17, hi2Par]; simp)
                            (by dsimp only [regR2, regR1]; eval_upd)
                          exact ⟨t, hwrap t (Step.exec_ifEq_true hEq10 (Step.exec_seq hstR1 (Step.exec_seq hstR2
                            (Step.exec_ifEq_true (by dsimp only [regR2, regR1]; eval_upd; exact hrPNull.symm) hft)))), hpost⟩
                      | cons s1 sRest =>
                          obtain ⟨t, hbt, hpost⟩ := borrowRightStep_exec_succ (c := u) (reg := regR2) hinv hsibI
                            (by dsimp only [regR2, regR1]; eval_upd; exact hrPRoot)
                            (by dsimp only [regR2, regR1]; eval_upd; exact hrPNull)
                            (by dsimp only [regR2, regR1]; eval_upd; exact hrP4)
                            (by dsimp only [regR2, regR1]; eval_upd; exact hrP5)
                            (by dsimp only [regR2, regR1]; eval_upd; rw [hrP11, hc1Par]; simp [optPtr, NTree.rootAddr])
                            (by dsimp only [regR2, regR1]; eval_upd; rw [hrP15, hi0Par]; simp [optPtr])
                            (by dsimp only [regR2, regR1]; eval_upd)
                            (by dsimp only [regR2]; eval_upd; rfl)
                          exact ⟨t, hwrap t (Step.exec_ifEq_true hEq10 (Step.exec_seq hstR1 (Step.exec_seq hstR2
                            (Step.exec_ifEq_false (by
                              change regR2 reg19 ≠ regR2 rNull
                              have h19 : regR2 reg19 = .ptr s1.addr := by dsimp only [regR2]; eval_upd; rfl
                              have hN : regR2 rNull = .nil := by dsimp only [regR2, regR1]; eval_upd; exact hrPNull
                              rw [h19, hN]; simp) hbt)))), hpost⟩
      | lc0 :: lCsRest, li0 :: lItsRest, hlenL =>
          -- Unified left-sibling dispatcher after loading `reg6 = sib`, `reg7 = sep`!
          have hdispatchLeft : ∀ (lCs' : List (NTree h)) (sib : NTree h) (lIts' : List Item) (sep : Item)
              (hlenL' : (lCs' ++ [sib]).length = (lIts' ++ [sep]).length)
              (hlo' : 1 ≤ (lIts' ++ [sep]).length + rIts.length)
              (hhi' : (lIts' ++ [sep]).length + rIts.length ≤ 3),
              UnderInv (.up parAddr (lIts' ++ [sep]) rIts (lCs' ++ [sib]) rCs hlenL' hlenR hlo' hhi' outer)
                uAddr u items owned ⟨reg, owned ∪ frame⟩ frame →
              rPar child0Field = optPtr (lCs'.map NTree.rootAddr ++ [sib.rootAddr, uAddr] ++ rCs.map NTree.rootAddr)[0]? →
              rPar child1Field = optPtr (lCs'.map NTree.rootAddr ++ [sib.rootAddr, uAddr] ++ rCs.map NTree.rootAddr)[1]? →
              rPar child2Field = optPtr (lCs'.map NTree.rootAddr ++ [sib.rootAddr, uAddr] ++ rCs.map NTree.rootAddr)[2]? →
              rPar child3Field = optPtr (lCs'.map NTree.rootAddr ++ [sib.rootAddr, uAddr] ++ rCs.map NTree.rootAddr)[3]? →
              rPar item0Field = optPtr ((lIts' ++ [sep] ++ rIts)[0]?.map Item.addr) →
              rPar item1Field = optPtr ((lIts' ++ [sep] ++ rIts)[1]?.map Item.addr) →
              rPar item2Field = optPtr ((lIts' ++ [sep] ++ rIts)[2]?.map Item.addr) →
              sib.NodesStored owned parAddr →
              regP reg4 ≠ regP reg10 →
              (Step.ifEq reg4 reg11 (Step.seqList [.copy reg10 reg6, .copy reg15 reg7])
                (.ifEq reg4 reg12 (Step.seqList [.copy reg11 reg6, .copy reg16 reg7])
                  (Step.seqList [.copy reg12 reg6, .copy reg17 reg7]))).exec ⟨regP, owned ∪ frame⟩ =
                some ⟨Function.update (Function.update regP reg6 (.ptr sib.rootAddr)) reg7 (.ptr sep.addr), owned ∪ frame⟩ →
              ∃ t, repairStep.exec ⟨reg, owned ∪ frame⟩ = some t ∧
                RepairStepPost H items
                  (underCredit (.up parAddr (lIts' ++ [sep]) rIts (lCs' ++ [sib]) rCs hlenL' hlenR hlo' hhi' outer) u)
                  t frame := by
            intro lCs' sib lIts' sep hlenL' hlo' hhi' hinv' hc0' hc1' hc2' hc3' hi0' hi1' hi2' hsibSt hne10 hstSel
            let regL1 := Function.update (Function.update regP reg6 (.ptr sib.rootAddr)) reg7 (.ptr sep.addr)
            have hrL10 : regL1 reg10 = optPtr (lCs'.map NTree.rootAddr ++ [sib.rootAddr, uAddr] ++ rCs.map NTree.rootAddr)[0]? := by
              dsimp only [regL1]; eval_upd; rw [hrP10, hc0']
            have hrL11 : regL1 reg11 = optPtr (lCs'.map NTree.rootAddr ++ [sib.rootAddr, uAddr] ++ rCs.map NTree.rootAddr)[1]? := by
              dsimp only [regL1]; eval_upd; rw [hrP11, hc1']
            have hrL12 : regL1 reg12 = optPtr (lCs'.map NTree.rootAddr ++ [sib.rootAddr, uAddr] ++ rCs.map NTree.rootAddr)[2]? := by
              dsimp only [regL1]; eval_upd; rw [hrP12, hc2']
            have hrL13 : regL1 reg13 = optPtr (lCs'.map NTree.rootAddr ++ [sib.rootAddr, uAddr] ++ rCs.map NTree.rootAddr)[3]? := by
              dsimp only [regL1]; eval_upd; rw [hrP13, hc3']
            cases h with
            | zero =>
                cases u
                obtain ⟨⟨rSib, hlSib, _, _, _, _, _, _, hi1Sib, _⟩, _⟩ := hsibSt
                have hsNe : sib.items ≠ [] := fun e => by have := sib.hlo; simp [e] at this
                let sFront := sib.items.dropLast
                let sLast := sib.items.getLast hsNe
                have hsEq : sib.items = sFront ++ [sLast] := (List.dropLast_append_getLast hsNe).symm
                let regL2 := Function.update regL1 reg19 (optPtr (sib.items[1]?.map Item.addr))
                have hstR19 : (Step.read reg6 item1Field reg19).exec ⟨regL1, owned ∪ frame⟩ = some ⟨regL2, owned ∪ frame⟩ := by
                  have h := Step.exec_read reg6 item1Field reg19 (s := ⟨regL1, owned ∪ frame⟩)
                    (by change regL1 reg6 = _; dsimp only [regL1]; eval_upd; rfl) (lookup_union_owned hlSib)
                  rw [Store.put, hi1Sib] at h; exact h
                by_cases hfNil : sFront = []
                · have hs1 : sib.items = [sLast] := by simpa [hfNil] using hsEq
                  obtain ⟨t, hft, hpost⟩ := fuseLeftStep_exec_zero (reg := regL2) hinv' hs1
                    (by dsimp only [regL2, regL1]; eval_upd; exact hrPRoot)
                    (by dsimp only [regL2, regL1]; eval_upd; exact hrPNull)
                    (by dsimp only [regL2, regL1]; eval_upd; exact hrP4)
                    (by dsimp only [regL2, regL1]; eval_upd; exact hrP5)
                    (by dsimp only [regL2, regL1]; eval_upd; rfl)
                    (by dsimp only [regL2, regL1]; eval_upd)
                    (by dsimp only [regL2]; eval_upd; exact hrL10)
                    (by dsimp only [regL2]; eval_upd; exact hrL11)
                    (by dsimp only [regL2]; eval_upd; exact hrL12)
                    (by dsimp only [regL2]; eval_upd; exact hrL13)
                    (by dsimp only [regL2, regL1]; eval_upd; rw [hrP15, hi0'])
                    (by dsimp only [regL2, regL1]; eval_upd; rw [hrP16, hi1'])
                    (by dsimp only [regL2, regL1]; eval_upd; rw [hrP17, hi2'])
                  exact ⟨t, hwrap t (Step.exec_ifEq_false hne10 (Step.exec_seq hstSel (Step.exec_seq hstR19
                    (Step.exec_ifEq_true (by dsimp only [regL2, regL1]; eval_upd; rw [hs1, hrPNull]; rfl) hft)))), hpost⟩
                · obtain ⟨t, hbt, hpost⟩ := borrowLeftStep_exec_zero (reg := regL2) hinv' hsEq hfNil
                    (by dsimp only [regL2, regL1]; eval_upd; exact hrPRoot)
                    (by dsimp only [regL2, regL1]; eval_upd; exact hrPNull)
                    (by dsimp only [regL2, regL1]; eval_upd; exact hrP4)
                    (by dsimp only [regL2, regL1]; eval_upd; exact hrP5)
                    (by dsimp only [regL2, regL1]; eval_upd; rfl)
                    (by dsimp only [regL2, regL1]; eval_upd)
                    (by dsimp only [regL2]; eval_upd; exact hrL11)
                    (by dsimp only [regL2]; eval_upd; exact hrL12)
                    (by dsimp only [regL2]; eval_upd)
                  have h19Ne : regL2 reg19 ≠ regL2 rNull := by
                    dsimp only [regL2, regL1]; eval_upd; rw [hrPNull]
                    obtain ⟨f0, fRest, hfe⟩ := List.exists_cons_of_ne_nil hfNil
                    rw [hsEq, hfe]; cases fRest <;> simp [optPtr]
                  exact ⟨t, hwrap t (Step.exec_ifEq_false hne10 (Step.exec_seq hstSel (Step.exec_seq hstR19
                    (Step.exec_ifEq_false h19Ne hbt)))), hpost⟩
            | succ k =>
                obtain ⟨⟨rSib, hlSib, _, _, _, _, _, _, hi1Sib, _⟩, _, _⟩ := hsibSt
                have hsNe : sib.items ≠ [] := fun e => by have := sib.hlo; simp [e] at this
                let sFront := sib.items.dropLast
                let sLast := sib.items.getLast hsNe
                have hsEq : sib.items = sFront ++ [sLast] := (List.dropLast_append_getLast hsNe).symm
                let regL2 := Function.update regL1 reg19 (optPtr (sib.items[1]?.map Item.addr))
                have hstR19 : (Step.read reg6 item1Field reg19).exec ⟨regL1, owned ∪ frame⟩ = some ⟨regL2, owned ∪ frame⟩ := by
                  have h := Step.exec_read reg6 item1Field reg19 (s := ⟨regL1, owned ∪ frame⟩)
                    (by change regL1 reg6 = _; dsimp only [regL1]; eval_upd; rfl) (lookup_union_owned hlSib)
                  rw [Store.put, hi1Sib] at h; exact h
                by_cases hfNil : sFront = []
                · have hs1 : sib.items = [sLast] := by simpa [hfNil] using hsEq
                  obtain ⟨t, hft, hpost⟩ := fuseLeftStep_exec_succ (c := u) (reg := regL2) hinv' hs1
                    (by dsimp only [regL2, regL1]; eval_upd; exact hrPRoot)
                    (by dsimp only [regL2, regL1]; eval_upd; exact hrPNull)
                    (by dsimp only [regL2, regL1]; eval_upd; exact hrP4)
                    (by dsimp only [regL2, regL1]; eval_upd; exact hrP5)
                    (by dsimp only [regL2, regL1]; eval_upd; rfl)
                    (by dsimp only [regL2, regL1]; eval_upd)
                    (by dsimp only [regL2]; eval_upd; exact hrL10)
                    (by dsimp only [regL2]; eval_upd; exact hrL11)
                    (by dsimp only [regL2]; eval_upd; exact hrL12)
                    (by dsimp only [regL2]; eval_upd; exact hrL13)
                    (by dsimp only [regL2, regL1]; eval_upd; rw [hrP15, hi0'])
                    (by dsimp only [regL2, regL1]; eval_upd; rw [hrP16, hi1'])
                    (by dsimp only [regL2, regL1]; eval_upd; rw [hrP17, hi2'])
                  exact ⟨t, hwrap t (Step.exec_ifEq_false hne10 (Step.exec_seq hstSel (Step.exec_seq hstR19
                    (Step.exec_ifEq_true (by dsimp only [regL2, regL1]; eval_upd; rw [hs1, hrPNull]; rfl) hft)))), hpost⟩
                · obtain ⟨t, hbt, hpost⟩ := borrowLeftStep_exec_succ (c := u) (reg := regL2) hinv' hsEq hfNil
                    (by dsimp only [regL2, regL1]; eval_upd; exact hrPRoot)
                    (by dsimp only [regL2, regL1]; eval_upd; exact hrPNull)
                    (by dsimp only [regL2, regL1]; eval_upd; exact hrP4)
                    (by dsimp only [regL2, regL1]; eval_upd; exact hrP5)
                    (by dsimp only [regL2, regL1]; eval_upd; rfl)
                    (by dsimp only [regL2, regL1]; eval_upd)
                    (by dsimp only [regL2]; eval_upd; exact hrL11)
                    (by dsimp only [regL2]; eval_upd; exact hrL12)
                    (by dsimp only [regL2]; eval_upd)
                  have h19Ne : regL2 reg19 ≠ regL2 rNull := by
                    dsimp only [regL2, regL1]; eval_upd; rw [hrPNull]
                    obtain ⟨f0, fRest, hfe⟩ := List.exists_cons_of_ne_nil hfNil
                    rw [hsEq, hfe]; cases fRest <;> simp [optPtr]
                  exact ⟨t, hwrap t (Step.exec_ifEq_false hne10 (Step.exec_seq hstSel (Step.exec_seq hstR19
                    (Step.exec_ifEq_false h19Ne hbt)))), hpost⟩
          -- Prove `Nodup` of `par`'s children `(lc0 :: lCsRest).map rootAddr ++ [uAddr] ++ rCs.map rootAddr`
          have hndCs : ((lc0 :: lCsRest).map NTree.rootAddr ++ [uAddr] ++ rCs.map NTree.rootAddr).Nodup := by
            have hHge : h + 1 ≤ H := outer.height_le
            have hlevH : ((NPath.up parAddr (li0 :: lItsRest) rIts (lc0 :: lCsRest) rCs hlenL hlenR hlo hhi outer).underLevel h uAddr u).Nodup := by
              have h1 := (List.nodup_append.mp hinv.hnodup).2.1
              exact (List.nodup_flatten.mp h1).1 _ (List.mem_map.mpr ⟨h, List.mem_range.mpr (by omega), rfl⟩)
            have hfm : ∀ cs : List (NTree h), cs.flatMap (NTree.levelAt h) = cs.map NTree.rootAddr := by
              intro cs; induction cs with | nil => rfl | cons a as ih => simp only [List.flatMap_cons, List.map_cons, NTree.levelAt_self, ih]; rfl
            have huLv : u.levelAt uAddr h = [uAddr] := by
              cases h with | zero => cases u; simp [UnderFocus.levelAt] | succ _ => simp [UnderFocus.levelAt]
            have hlvEq : (NPath.up parAddr (li0 :: lItsRest) rIts (lc0 :: lCsRest) rCs hlenL hlenR hlo hhi outer).underLevel h uAddr u =
                outer.leftLevel h ++ ((lc0 :: lCsRest).map NTree.rootAddr ++ [uAddr] ++ rCs.map NTree.rootAddr) ++ outer.rightLevel h := by
              simp [NPath.underLevel, NPath.leftLevel, NPath.rightLevel, hfm, huLv, List.append_assoc]
            rw [hlvEq] at hlevH
            exact (List.nodup_append.mp (List.nodup_append.mp hlevH).1).2.1
          have hne10 : regP reg4 ≠ regP reg10 := by
            rw [hrP4, hrP10, hc0Par]
            simp only [List.map_cons, List.cons_append, List.getElem?_cons_zero, optPtr]
            simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons] at hndCs
            exact fun e => hndCs.1 (.inl (.inr (.inl (Word.ptr.inj e).symm)))
          match lCsRest, lItsRest, hlenL with
          | [], [], hlenL1 =>
              refine hdispatchLeft [] lc0 [] li0 hlenL1 hlo hhi hinv
                hc0Par hc1Par hc2Par hc3Par hi0Par hi1Par hi2Par (hlchPar lc0 (by simp)) hne10
                (Step.exec_ifEq_true (by change regP reg4 = regP reg11; rw [hrP4, hrP11, hc1Par]; simp [optPtr]) ?_)
              have h10 : regP reg10 = .ptr lc0.rootAddr := by rw [hrP10, hc0Par]; simp [optPtr]
              have h15 : regP reg15 = .ptr li0.addr := by rw [hrP15, hi0Par]; simp [optPtr]
              simp [Step.seqList, Step.exec, Store.put, h10, h15, Function.update_of_ne (by decide : reg15 ≠ reg6)]
          | [lc1], [li1], hlenL1 =>
              have hne11 : regP reg4 ≠ regP reg11 := by
                rw [hrP4, hrP11, hc1Par]
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, optPtr]
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hndCs
                exact fun e => hndCs.2.1 (.inl (Word.ptr.inj e).symm)
              refine hdispatchLeft [lc0] lc1 [li0] li1 hlenL1 hlo hhi hinv
                (by simpa [List.append_assoc] using hc0Par) (by simpa [List.append_assoc] using hc1Par)
                (by simpa [List.append_assoc] using hc2Par) (by simpa [List.append_assoc] using hc3Par)
                (by simpa [List.append_assoc] using hi0Par) (by simpa [List.append_assoc] using hi1Par)
                (by simpa [List.append_assoc] using hi2Par) (hlchPar lc1 (by simp)) hne10
                (Step.exec_ifEq_false hne11 (Step.exec_ifEq_true
                  (by change regP reg4 = regP reg12; rw [hrP4, hrP12, hc2Par]; simp [optPtr]) ?_))
              have h11 : regP reg11 = .ptr lc1.rootAddr := by rw [hrP11, hc1Par]; simp [optPtr]
              have h16 : regP reg16 = .ptr li1.addr := by rw [hrP16, hi1Par]; simp [optPtr]
              simp [Step.seqList, Step.exec, Store.put, h11, h16, Function.update_of_ne (by decide : reg16 ≠ reg6)]
          | [lc1, lc2], [li1, li2], hlenL1 =>
              have hne11 : regP reg4 ≠ regP reg11 := by
                rw [hrP4, hrP11, hc1Par]
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, optPtr]
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hndCs
                exact fun e => hndCs.2.1 (.inr (.inl (Word.ptr.inj e).symm))
              have hne12 : regP reg4 ≠ regP reg12 := by
                rw [hrP4, hrP12, hc2Par]
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, optPtr]
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hndCs
                exact fun e => hndCs.2.2.1 (.inl (Word.ptr.inj e).symm)
              refine hdispatchLeft [lc0, lc1] lc2 [li0, li1] li2 hlenL1 hlo hhi hinv
                (by simpa [List.append_assoc] using hc0Par) (by simpa [List.append_assoc] using hc1Par)
                (by simpa [List.append_assoc] using hc2Par) (by simpa [List.append_assoc] using hc3Par)
                (by simpa [List.append_assoc] using hi0Par) (by simpa [List.append_assoc] using hi1Par)
                (by simpa [List.append_assoc] using hi2Par) (hlchPar lc2 (by simp)) hne10
                (Step.exec_ifEq_false hne11 (Step.exec_ifEq_false hne12 ?_))
              have h12 : regP reg12 = .ptr lc2.rootAddr := by rw [hrP12, hc2Par]; simp [optPtr]
              have h17 : regP reg17 = .ptr li2.addr := by rw [hrP17, hi2Par]; simp [optPtr]
              simp [Step.seqList, Step.exec, Store.put, h12, h17, Function.update_of_ne (by decide : reg17 ≠ reg6)]
          | _ :: _ :: _ :: _, _ :: _ :: _ :: _, _ => simp at hhi; omega

/-- Complete upward underflow-repair loop verification: ZERO allocations (`peak = s.size`),
real hardware `.release` of every fused/collapsed node, and TRUE `O(1)` amortized work
(`work + K_del * phi' ≤ K_del * underCredit ctx u + 3 * K_del`). -/
theorem repairLoopRoutine_runs {H : ℕ} {items : List Item} {frame : Rows} :
    ∀ (n : ℕ) {h : ℕ} {ctx : NPath h H} {uAddr : ℕ} {u : UnderFocus h} {owned : Rows} {s : Store24},
      underCredit ctx u = n →
      UnderInv ctx uAddr u items owned s frame →
      ∃ (t : Store24) (owned' : Rows) (root' phi' work : ℕ),
        repairLoopRoutine.Runs s t work s.size ∧
        t.size ≤ s.size ∧
        t.heap = owned' ∪ frame ∧
        owned'.Disjoint frame ∧
        t.reg rRoot = .ptr root' ∧
        t.reg rNull = .nil ∧
        Tree24Model root' items phi' owned' ∧
        work + K_del * phi' ≤ K_del * n + 3 * K_del := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro h ctx uAddr u owned s hn hinv
      have hne4 : s.reg reg4 ≠ s.reg rNull := by rw [hinv.hregUnder, hinv.hregNull]; simp
      obtain ⟨t, hstep, hpost⟩ := repairStep_exec hinv
      obtain ⟨hrunStep, hszStep⟩ := repairStep.sound rGuard hstep
      rw [repairStep_allocs, Nat.add_zero] at hrunStep hszStep
      rcases hpost with ⟨root', phi', owned', hh', hd', hrR', hrN', hr4', hmod', hcr'⟩ |
        ⟨h', ctx', uAddr', u', owned', hinv', hdrop⟩
      · have hdone := whileNeq_done (x := reg4) (y := rNull) (g := rGuard)
          (body := repairStep.toRoutine rGuard) (s := t) (hr4'.trans hrN'.symm)
        have hfull := whileNeq_step hne4 hrunStep hdone
        refine ⟨t, owned', root', phi', repairStep.cost + 2 + 1,
          hfull.mono le_rfl (by simp only [max_le_iff]; omega), hszStep, hh', hd', hrR', hrN', hmod', ?_⟩
        rw [hn] at hcr'
        have hK : K_del = repairStep.cost + 3 := rfl
        have h1 : K_del * phi' ≤ K_del * (n + 2) := Nat.mul_le_mul_left K_del hcr'
        have h2 : K_del * (n + 2) = K_del * n + 2 * K_del := by ring
        omega
      · have hlt : underCredit ctx' u' < n := by omega
        obtain ⟨fin, ownedF, rootF, phiF, workRest, hrunRest, hszRest, hhF, hdF, hrRF, hrNF, hmodF, hworkRest⟩ :=
          ih (underCredit ctx' u') hlt rfl hinv'
        have hfull := whileNeq_step hne4 hrunStep hrunRest
        refine ⟨fin, ownedF, rootF, phiF, repairStep.cost + 2 + workRest,
          hfull.mono le_rfl (by simp only [max_le_iff]; omega), hszRest.trans hszStep, hhF, hdF, hrRF, hrNF, hmodF, ?_⟩
        have hK : K_del = repairStep.cost + 3 := rfl
        have : K_del * n = K_del * underCredit ctx' u' + 2 * K_del := by rw [← hn, ← hdrop]; ring
        omega

/-! #### Section 4B: Bottom Leaf Deletion (`removeFromLeafStep`, `deletePreStep`) & `deleteItemRoutine` -/

/-- Removes `reg6` from bottom leaf `reg5`, either freeing the sole root leaf (empty tree),
triggering upward repair (`reg4 := reg5`), or finishing immediately (`reg4 := nil`). -/
def removeFromLeafStep : Step R 10 :=
  Step.seqList [
    .read reg5 item0Field reg15,
    .read reg5 item1Field reg16,
    .read reg5 item2Field reg17,
    .ifEq reg6 reg15
      (Step.seqList [.copy reg16 reg15, .copy reg17 reg16, .clear reg17])
      (.ifEq reg6 reg16
        (Step.seqList [.copy reg17 reg16, .clear reg17])
        (.clear reg17)),
    .write reg5 item0Field reg15,
    .write reg5 item1Field reg16,
    .write reg5 item2Field reg17,
    .ifEq reg15 rNull
      (Step.seqList [
        .read reg5 parentField reg19,
        .ifEq reg19 reg5
          (Step.seqList [.free reg5, .clear rRoot, .clear reg4])
          (.copy reg5 reg4)
      ])
      (.clear reg4)
  ]

/-- Pre-repair phase of `deleteItemRoutine`: unlinks & physically `.free`s `rItem`, swapping
with in-order predecessor `prv` when `rItem` is internal, then runs `removeFromLeafStep`. -/
def deletePreStep : Step R 10 :=
  Step.seqList [
    .clear rNull,
    .read rItem parentField reg5,
    .read reg5 child0Field reg19,
    .ifEq reg19 rNull
      (Step.seqList [
        dllUnlinkFreeStep rItem reg19 reg20,
        .copy rItem reg6
      ])
      (Step.seqList [
        .read rItem prevField reg6,
        .read reg6 parentField reg7,
        .read reg5 item0Field reg15,
        .read reg5 item1Field reg16,
        .ifEq rItem reg15
          (.write reg5 item0Field reg6)
          (.ifEq rItem reg16
            (.write reg5 item1Field reg6)
            (.write reg5 item2Field reg6)),
        .write reg6 parentField reg5,
        dllUnlinkFreeStep rItem reg19 reg20,
        .copy reg7 reg5
      ]),
    removeFromLeafStep
  ]

/-- Full mutable `(2,4)`-tree deletion routine: ZERO allocations (`peak = s.size`),
real hardware `.release` of the deleted item and every fused/collapsed node,
and TRUE `O(1)` amortized work! -/
def deleteItemRoutine : Routine R 10 :=
  Routine.seq rGuard (deletePreStep.toRoutine rGuard) repairLoopRoutine

def C_pot_del : ℕ := K_del
def C_del : ℕ := deletePreStep.cost + 4 * K_del + 3

theorem deletePreStep_allocs : deletePreStep.allocs = 0 := rfl

/-- Intermediate invariant right before `removeFromLeafStep`, unifying leaf-item and
internal-item deletion. -/
structure BottomDeleteReady {H : ℕ} (ctx : NPath 0 H) (leaf : NTree 0) (lIts rIts : List Item)
    (delAddr : ℕ) (items' : List Item) (owned : Rows) (s : Store24) (frame : Rows) : Prop where
  hheap : s.heap = owned ∪ frame
  hdisj : owned.Disjoint frame
  hregRoot : s.reg rRoot = .ptr (ctx.rootOf leaf.addr)
  hregNull : s.reg rNull = .nil
  hregLeaf : s.reg reg5 = .ptr leaf.addr
  hregDel : s.reg reg6 = .ptr delAddr
  hleafMap : leaf.items.map Item.addr = lIts.map Item.addr ++ [delAddr] ++ rIts.map Item.addr
  hndLeaf : (leaf.items.map Item.addr).Nodup
  hitems : ctx.leftInOrder ++ (lIts ++ rIts) ++ ctx.rightInOrder = items'
  hndAll : (ctx.ctxAddrs ++ [leaf.addr] ++ lIts.map Item.addr ++ rIts.map Item.addr).Nodup
  hsorted : List.Pairwise (· < ·) (items'.map Item.key)
  hkeys : owned.keys = (ctx.ctxAddrs ++ [leaf.addr] ++ lIts.map Item.addr ++ rIts.map Item.addr).toFinset
  hctxNodes : ctx.NodesStored owned leaf.addr
  hleafRow : ∃ rL, owned.lookup leaf.addr = some rL ∧
    rL parentField = .ptr (ctx.parentOf leaf.addr) ∧
    rL child0Field = .nil ∧ rL child1Field = .nil ∧ rL child2Field = .nil ∧ rL child3Field = .nil ∧
    rL item0Field = optPtr (leaf.items[0]?.map Item.addr) ∧
    rL item1Field = optPtr (leaf.items[1]?.map Item.addr) ∧
    rL item2Field = optPtr (leaf.items[2]?.map Item.addr)
  hremItems : ∀ it ∈ lIts ++ rIts, ItemStored owned leaf.addr it
  hdllI : DLLAt owned (items'.map Item.addr)
  hdllN : ∀ d ≤ H, DLLAt owned (if d = 0 then ctx.leftLevel 0 ++ [leaf.addr] ++ ctx.rightLevel 0 else ctx.upperLevel d)

/-- Three outcomes of `removeFromLeafStep`: empty tree (`items' = []`, heap = `frame`),
immediate valid `Tree24Model` (`reg4 = nil`), or `UnderInv` (`reg4 = leaf.addr`) ready for
`repairLoopRoutine`. -/
def BottomDeletePost {H : ℕ} (ctx : NPath 0 H) (leaf : NTree 0) (items' : List Item)
    (t : Store24) (frame : Rows) : Prop :=
  (items' = [] ∧ t.heap = frame ∧ t.reg rRoot = .nil ∧ t.reg rNull = .nil ∧ t.reg reg4 = .nil) ∨
  (∃ owned' root' phi',
    items' ≠ [] ∧ t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
    t.reg rRoot = .ptr root' ∧ t.reg rNull = .nil ∧ t.reg reg4 = .nil ∧
    Tree24Model root' items' phi' owned' ∧ phi' ≤ ctx.credit + leaf.credit + 1) ∨
  (∃ owned',
    UnderInv ctx leaf.addr () items' owned' t frame ∧
    underCredit ctx () ≤ ctx.credit + leaf.credit)

theorem rows_eq_empty_of_keys_empty {F : ℕ} {h : HeapFrame.Rows F} (hk : h.keys = ∅) : h = ∅ := by
  apply Finmap.ext_lookup; intro x
  have hnot : x ∉ h := by rw [← Finmap.mem_keys, hk]; simp
  simp [Finmap.lookup_eq_none.mpr hnot]

theorem removeFromLeafStep_exec {H : ℕ} {ctx : NPath 0 H} {leaf : NTree 0}
    {lIts rIts : List Item} {delAddr : ℕ} {items' : List Item}
    {owned frame : Rows} {s : Store24}
    (hdy : BottomDeleteReady ctx leaf lIts rIts delAddr items' owned s frame) :
    ∃ t, removeFromLeafStep.exec s = some t ∧ t.size ≤ s.size ∧ BottomDeletePost ctx leaf items' t frame := by
  cases s with | mk reg hp =>
  have hh := hdy.hheap; dsimp only at hh; subst hp
  obtain ⟨rL, hlL, hpL, hc0L, hc1L, hc2L, hc3L, hi0L, hi1L, hi2L⟩ := hdy.hleafRow
  have hread := readLeafItems_exec (reg := reg) (frame := frame) hdy.hregLeaf hlL hi0L hi1L hi2L
  let reg1 := Function.update (Function.update (Function.update reg reg15
    (optPtr (leaf.items[0]?.map Item.addr))) reg16 (optPtr (leaf.items[1]?.map Item.addr)))
    reg17 (optPtr (leaf.items[2]?.map Item.addr))
  have hr1Root : reg1 rRoot = .ptr (ctx.rootOf leaf.addr) := by dsimp only [reg1]; eval_upd; exact hdy.hregRoot
  have hr1Null : reg1 rNull = .nil := by dsimp only [reg1]; eval_upd; exact hdy.hregNull
  have hr15 : reg1 reg5 = .ptr leaf.addr := by dsimp only [reg1]; eval_upd; exact hdy.hregLeaf
  have hr16 : reg1 reg6 = .ptr delAddr := by dsimp only [reg1]; eval_upd; exact hdy.hregDel
  have hremLen : (lIts ++ rIts).length ≤ 2 := by
    have hhi := leaf.hhi; have hm := congrArg List.length hdy.hleafMap; simp at hm ⊢; omega
  -- Compact `reg15..reg17` by deleting `delAddr` at index `lIts.length ∈ {0, 1, 2}`!
  have hcompact : ∃ reg2 : Fin R → Word,
      (Step.ifEq reg6 reg15
        (Step.seqList [.copy reg16 reg15, .copy reg17 reg16, .clear reg17])
        (.ifEq reg6 reg16
          (Step.seqList [.copy reg17 reg16, .clear reg17])
          (.clear reg17))).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ ∧
      reg2 rRoot = .ptr (ctx.rootOf leaf.addr) ∧ reg2 rNull = .nil ∧ reg2 reg5 = .ptr leaf.addr ∧
      reg2 reg15 = optPtr ((lIts ++ rIts)[0]?.map Item.addr) ∧
      reg2 reg16 = optPtr ((lIts ++ rIts)[1]?.map Item.addr) ∧
      reg2 reg17 = optPtr ((lIts ++ rIts)[2]?.map Item.addr) := by
    have hgetM : ∀ j : ℕ, leaf.items[j]?.map Item.addr = (lIts.map Item.addr ++ [delAddr] ++ rIts.map Item.addr)[j]? := by
      intro j; rw [← List.getElem?_map, hdy.hleafMap]
    have h15Eq : reg1 reg15 = optPtr (lIts.map Item.addr ++ [delAddr] ++ rIts.map Item.addr)[0]? := by
      dsimp only [reg1]; eval_upd; rw [hgetM 0]
    have h16Eq : reg1 reg16 = optPtr (lIts.map Item.addr ++ [delAddr] ++ rIts.map Item.addr)[1]? := by
      dsimp only [reg1]; eval_upd; rw [hgetM 1]
    have h17Eq : reg1 reg17 = optPtr (lIts.map Item.addr ++ [delAddr] ++ rIts.map Item.addr)[2]? := by
      dsimp only [reg1]; eval_upd; rw [hgetM 2]
    have hndM : (lIts.map Item.addr ++ [delAddr] ++ rIts.map Item.addr).Nodup := hdy.hleafMap ▸ hdy.hndLeaf
    have hrem2 : (lIts ++ rIts)[2]? = none := List.getElem?_eq_none hremLen
    cases lIts with
    | nil =>
        have hEq0 : reg1 reg6 = reg1 reg15 := by rw [hr16, h15Eq]; simp [optPtr]
        let reg2 := Function.update (Function.update (Function.update reg1 reg15 (reg1 reg16)) reg16 (reg1 reg17)) reg17 .nil
        refine ⟨reg2, Step.exec_ifEq_true hEq0 (by
            simp [Step.seqList, Step.exec, Store.put, reg2, Function.update_of_ne (by decide : reg17 ≠ reg15)]),
          by dsimp only [reg2]; eval_upd; exact hr1Root,
          by dsimp only [reg2]; eval_upd; exact hr1Null,
          by dsimp only [reg2]; eval_upd; exact hr15,
          by dsimp only [reg2]; eval_upd; rw [h16Eq]; simp [List.getElem?_map],
          by dsimp only [reg2]; eval_upd; rw [h17Eq]; simp [List.getElem?_map],
          by dsimp only [reg2]; eval_upd; rw [hrem2]; rfl⟩
    | cons x0 l1 =>
        have hne0 : reg1 reg6 ≠ reg1 reg15 := by
          rw [hr16, h15Eq]; simp only [List.map_cons, List.cons_append, List.getElem?_cons_zero, optPtr]
          simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons] at hndM
          exact fun e => hndM.1 (.inl (.inr (.inl (Word.ptr.inj e).symm)))
        cases l1 with
        | nil =>
            have hEq1 : reg1 reg6 = reg1 reg16 := by rw [hr16, h16Eq]; simp [optPtr]
            let reg2 := Function.update (Function.update reg1 reg16 (reg1 reg17)) reg17 .nil
            refine ⟨reg2, Step.exec_ifEq_false hne0 (Step.exec_ifEq_true hEq1 (by simp [Step.seqList, Step.exec, Store.put, reg2])),
              by dsimp only [reg2]; eval_upd; exact hr1Root,
              by dsimp only [reg2]; eval_upd; exact hr1Null,
              by dsimp only [reg2]; eval_upd; exact hr15,
              by dsimp only [reg2]; eval_upd; rw [h15Eq]; simp [optPtr],
              by dsimp only [reg2]; eval_upd; rw [h17Eq]; simp [List.getElem?_map],
              by dsimp only [reg2]; eval_upd; rw [hrem2]; rfl⟩
        | cons x1 l2 =>
            cases l2 with
            | cons _ _ => simp at hremLen
            | nil =>
                have hrNil : rIts = [] := by simpa using hremLen
                have hne1 : reg1 reg6 ≠ reg1 reg16 := by
                  rw [hr16, h16Eq]; simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, optPtr]
                  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hndM
                  exact fun e => hndM.2.1 (.inl (Word.ptr.inj e).symm)
                let reg2 := Function.update reg1 reg17 .nil
                refine ⟨reg2, Step.exec_ifEq_false hne0 (Step.exec_ifEq_false hne1 (by simp [Step.exec, Store.put, reg2])),
                  by dsimp only [reg2]; eval_upd; exact hr1Root,
                  by dsimp only [reg2]; eval_upd; exact hr1Null,
                  by dsimp only [reg2]; eval_upd; exact hr15,
                  by dsimp only [reg2]; eval_upd; rw [h15Eq]; simp [optPtr],
                  by dsimp only [reg2]; eval_upd; rw [h16Eq]; simp [optPtr],
                  by dsimp only [reg2]; eval_upd; rw [hrNil]; rfl⟩
  obtain ⟨reg2, hstComp, hr2Root, hr2Null, hr25, hr215, hr216, hr217⟩ := hcompact
  -- Write `item0..item2` back to `leaf`!
  have hlNotF : leaf.addr ∉ frame := fun hf => hdy.hdisj leaf.addr (Finmap.mem_of_lookup_eq_some hlL) hf
  let rL1 := Function.update rL item0Field (optPtr ((lIts ++ rIts)[0]?.map Item.addr))
  let rL2 := Function.update rL1 item1Field (optPtr ((lIts ++ rIts)[1]?.map Item.addr))
  let rL3 := Function.update rL2 item2Field (optPtr ((lIts ++ rIts)[2]?.map Item.addr))
  let o1 := owned.insert leaf.addr rL3
  have hd1 : o1.Disjoint frame := rows_disjoint_insert_left hdy.hdisj hlNotF
  have hk1 : o1.keys = owned.keys := keys_insert_of_lookup hlL
  have hstWL : (Step.seqList [.write reg5 item0Field reg15, .write reg5 item1Field reg16, .write reg5 item2Field reg17]).exec
      ⟨reg2, owned ∪ frame⟩ = some ⟨reg2, o1 ∪ frame⟩ := by
    refine Step.exec_seq (u := ⟨reg2, owned.insert leaf.addr rL1 ∪ frame⟩) ?_
      (Step.exec_seq (u := ⟨reg2, owned.insert leaf.addr rL2 ∪ frame⟩) ?_ ?_)
    · have h := exec_write_owned (b := reg5) (f := item0Field) (v := reg15) hr25 hlL hdy.hdisj; rw [hr215] at h; exact h
    · have h := exec_write_owned (b := reg5) (f := item1Field) (v := reg16) (owned := owned.insert leaf.addr rL1) (row := rL1)
        hr25 (Finmap.lookup_insert _) (rows_disjoint_insert_left hdy.hdisj hlNotF)
      rw [hr216, rows_insert_same] at h; exact h
    · have h := exec_write_owned (b := reg5) (f := item2Field) (v := reg17) (owned := owned.insert leaf.addr rL2) (row := rL2)
        hr25 (Finmap.lookup_insert _) (rows_disjoint_insert_left hdy.hdisj hlNotF)
      rw [hr217, rows_insert_same] at h; exact h
  have hdll1 : ∀ L, DLLAt owned L → DLLAt o1 L := fun L hL => by
    have h1 := hL.congr_insert_struct hlL (f := item0Field) (w := optPtr ((lIts ++ rIts)[0]?.map Item.addr)) (by decide)
    have h2 := h1.congr_insert_struct (Finmap.lookup_insert _) (f := item1Field) (w := optPtr ((lIts ++ rIts)[1]?.map Item.addr)) (by decide)
    rw [rows_insert_same] at h2
    have h3 := h2.congr_insert_struct (Finmap.lookup_insert _) (f := item2Field) (w := optPtr ((lIts ++ rIts)[2]?.map Item.addr)) (by decide)
    rw [rows_insert_same] at h3; exact h3
  have hwrap : ∀ (t : Store24),
      (Step.ifEq reg15 rNull
        (Step.seqList [.read reg5 parentField reg19, .ifEq reg19 reg5 (Step.seqList [.free reg5, .clear rRoot, .clear reg4]) (.copy reg5 reg4)])
        (.clear reg4)).exec ⟨reg2, o1 ∪ frame⟩ = some t →
      removeFromLeafStep.exec ⟨reg, owned ∪ frame⟩ = some t := fun t ht => by
    have hr := hread; simp only [removeFromLeafStep, Step.seqList, Step.exec, Option.bind_eq_some_iff] at hr ⊢
    rcases hr with ⟨a1, ha1, a2, ha2, ha3⟩
    have hw := hstWL; simp only [Step.seqList, Step.exec, Option.bind_eq_some_iff] at hw
    rcases hw with ⟨w1, hw1, w2, hw2, hw3⟩
    exact ⟨a1, ha1, a2, ha2, ⟨reg1, owned ∪ frame⟩, ha3, ⟨reg2, owned ∪ frame⟩, hstComp, w1, hw1, w2, hw2, ⟨reg2, o1 ∪ frame⟩, hw3, ht⟩
  have hszO1 : (o1 ∪ frame).keys.card = (owned ∪ frame).keys.card := by
    rw [rows_union_card hd1, rows_union_card hdy.hdisj, hk1]
  have hndSplit : (ctx.ctxAddrs ++ (leaf.addr :: (lIts.map Item.addr ++ rIts.map Item.addr))).Nodup := by
    have hp : (ctx.ctxAddrs ++ [leaf.addr] ++ lIts.map Item.addr ++ rIts.map Item.addr).Perm
        (ctx.ctxAddrs ++ (leaf.addr :: (lIts.map Item.addr ++ rIts.map Item.addr))) := by
      rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
    exact (hp.nodup_iff).mp hdy.hndAll
  have hctx1 : ctx.NodesStored o1 leaf.addr := hdy.hctxNodes.congr_ctxAddrs (fun a ha =>
    agreeStruct_insert_ne (nodup_ne_of_mem_lr hndSplit ha (by simp)))
  -- Branch on whether `leaf` became empty (`lIts ++ rIts = []`)!
  by_cases hremNil : lIts ++ rIts = []
  · obtain ⟨hlNil, hrNil⟩ := List.append_eq_nil_iff.mp hremNil
    have h15Nil : reg2 reg15 = reg2 rNull := by rw [hr215, hr2Null, hremNil]; rfl
    let reg3 := Function.update reg2 reg19 (.ptr (ctx.parentOf leaf.addr))
    have hstRP : (Step.read reg5 parentField reg19).exec ⟨reg2, o1 ∪ frame⟩ = some ⟨reg3, o1 ∪ frame⟩ := by
      have h := Step.exec_read reg5 parentField reg19 (s := ⟨reg2, o1 ∪ frame⟩) hr25 (lookup_union_owned (Finmap.lookup_insert _))
      have hp' : rL3 parentField = .ptr (ctx.parentOf leaf.addr) := by dsimp only [rL3, rL2, rL1]; eval_upd; exact hpL
      rw [Store.put, hp'] at h; exact h
    cases ctx with
    | top =>
        -- Sole root leaf became empty: `.free leaf`, `rRoot := .nil`, `reg4 := .nil`, `t.heap = frame`!
        have hEqPar : reg3 reg19 = reg3 reg5 := by dsimp only [reg3]; eval_upd; rw [hr25]; rfl
        obtain ⟨hstFree, _⟩ := exec_free_owned (p := reg5) (reg := reg3) (a := leaf.addr)
          (by dsimp only [reg3]; eval_upd; exact hr25) (Finmap.mem_insert.mpr (.inl rfl)) hd1
        have htopAddrs : (NPath.top : NPath 0 0).ctxAddrs = [] := by
          simp [NPath.ctxAddrs, NPath.leftInOrder, NPath.rightInOrder, NPath.leftLevel, NPath.rightLevel, NPath.upperLevel]
        have hkErase : (o1.erase leaf.addr).keys = ∅ := by
          rw [Finmap.keys_erase, hk1, hdy.hkeys, htopAddrs, hlNil, hrNil]; simp
        have hoEmpty : o1.erase leaf.addr = ∅ := rows_eq_empty_of_keys_empty hkErase
        have hunion : o1.erase leaf.addr ∪ frame = frame := by rw [hoEmpty]; exact Finmap.empty_union
        let reg4' := Function.update reg3 rRoot .nil
        let regF := Function.update reg4' reg4 .nil
        have hitemsEmpty : items' = [] := by
          rw [← hdy.hitems, hremNil]; simp [NPath.leftInOrder, NPath.rightInOrder]
        refine ⟨⟨regF, frame⟩, hwrap _ (Step.exec_ifEq_true h15Nil (Step.exec_seq hstRP (Step.exec_ifEq_true hEqPar ?_))),
          by simp only [Store.size, rows_union_card hdy.hdisj]; omega,
          .inl ⟨hitemsEmpty, rfl, by dsimp only [regF, reg4']; eval_upd,
            by dsimp only [regF, reg4', reg3]; eval_upd; exact hr2Null, by dsimp only [regF]; eval_upd⟩⟩
        rw [hunion] at hstFree
        exact Step.exec_seq hstFree (Step.exec_seq (u := ⟨reg4', frame⟩)
          (by simp [Step.exec, Store.put, reg4']) (by simp [Step.seqList, Step.exec, Store.put, regF]))
    | up parAddr pLI pRI pLC pRC pHL pHR pHlo pHhi pOut =>
        -- Non-root leaf became empty: set `reg4 := leaf.addr` and enter `repairLoopRoutine`!
        let ctxUp : NPath 0 H := .up parAddr pLI pRI pLC pRC pHL pHR pHlo pHhi pOut
        have hparInCtx : parAddr ∈ ctxUp.ctxAddrs := by
          have hp := NPath.ctxAddrs_up_perm parAddr pLI pRI pLC pRC pHL pHR pHlo pHhi pOut
          exact hp.mem_iff.mpr (by simp)
        have hparNeL : parAddr ≠ leaf.addr := nodup_ne_of_mem_lr hndSplit hparInCtx (by simp)
        have hnePar : reg3 reg19 ≠ reg3 reg5 := by
          dsimp only [reg3]; eval_upd; rw [hr25]; exact fun e => hparNeL (Word.ptr.inj e)
        let regF := Function.update reg3 reg4 (.ptr leaf.addr)
        have hstCp : (Step.copy reg5 reg4).exec ⟨reg3, o1 ∪ frame⟩ = some ⟨regF, o1 ∪ frame⟩ := by
          have h5 : reg3 reg5 = .ptr leaf.addr := by dsimp only [reg3]; eval_upd; exact hr25
          simp [Step.exec, Store.put, h5, regF]
        have hnonempty : items' ≠ [] := by
          rw [← hdy.hitems]
          intro h
          have hL := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1
          have hR := (List.append_eq_nil_iff.mp h).2
          cases pLI with
          | cons x _ =>
              cases pLC with
              | nil => simp at pHL
              | cons _ _ => simp [NPath.leftInOrder, interleavePrefix] at hL
          | nil =>
              cases pRI with
              | nil => simp at pHlo
              | cons x _ =>
                  cases pRC with
                  | nil => simp at pHR
                  | cons _ _ => simp [NPath.rightInOrder, interleaveSuffix] at hR
        have hpermU : (ctxUp.underAllAddrs leaf.addr ()).Perm (ctxUp.ctxAddrs ++ [leaf.addr] ++ lIts.map Item.addr ++ rIts.map Item.addr) := by
          rw [hlNil, hrNil]; simpa [UnderFocus.allAddrs] using ctxUp.ctxAddrs_under_perm leaf.addr ()
        have hitemsU : ctxUp.underItems () = items' := by
          rw [← hdy.hitems, hremNil]; simp [NPath.underItems, UnderFocus.inOrder]; rfl
        have huSt : UnderFocus.NodesStored (h := 0) o1 leaf.addr (ctxUp.parentOf leaf.addr) () :=
          ⟨rL3, Finmap.lookup_insert _,
            by dsimp only [rL3, rL2, rL1]; eval_upd; exact hpL,
            by dsimp only [rL3, rL2, rL1]; eval_upd; exact hc0L,
            by dsimp only [rL3, rL2, rL1]; eval_upd; exact hc1L,
            by dsimp only [rL3, rL2, rL1]; eval_upd; exact hc2L,
            by dsimp only [rL3, rL2, rL1]; eval_upd; exact hc3L,
            by dsimp only [rL3, rL2, rL1]; eval_upd; rw [hremNil]; rfl,
            by dsimp only [rL3, rL2]; eval_upd; rw [hremNil]; rfl,
            by dsimp only [rL3]; eval_upd; rw [hremNil]; rfl⟩
        have hdllNU : ∀ d ≤ H, DLLAt o1 (ctxUp.underLevel d leaf.addr ()) := by
          intro d hd
          have h0 := hdll1 _ (hdy.hdllN d hd)
          have hEq : ctxUp.underLevel d leaf.addr () = if d = 0 then ctxUp.leftLevel 0 ++ [leaf.addr] ++ ctxUp.rightLevel 0 else ctxUp.upperLevel d := by
            by_cases hd0 : d = 0
            · subst hd0; simp [NPath.underLevel, UnderFocus.levelAt]
            · simp [NPath.underLevel, hd0]
          rw [hEq]; exact h0
        refine ⟨⟨regF, o1 ∪ frame⟩, hwrap _ (Step.exec_ifEq_true h15Nil (Step.exec_seq hstRP (Step.exec_ifEq_false hnePar hstCp))),
          by simp only [Store.size, hszO1]; exact le_rfl,
          .inr (.inr ⟨o1, ⟨rfl, hd1,
            by dsimp only [regF, reg3]; eval_upd; exact hr2Root,
            by dsimp only [regF, reg3]; eval_upd; exact hr2Null,
            by dsimp only [regF]; eval_upd,
            hnonempty, hitemsU, (hpermU.nodup_iff).mpr hdy.hndAll, hdy.hsorted,
            by rw [hk1, hdy.hkeys]; ext x; simp only [List.mem_toFinset]; exact hpermU.mem_iff.symm,
            hctx1, huSt, hdll1 _ hdy.hdllI, hdllNU⟩, by simp [underCredit, UnderFocus.credit]⟩)⟩
  · -- Leaf still has 1 or 2 items: valid `Tree24Model`, clear `reg4`!
    obtain ⟨x0, xRest, hxEq⟩ := List.exists_cons_of_ne_nil hremNil
    have h15Ne : reg2 reg15 ≠ reg2 rNull := by rw [hr215, hr2Null, hxEq]; simp [optPtr]
    let regF := Function.update reg2 reg4 .nil
    let leafNew : NTree 0 := ⟨leaf.addr, lIts ++ rIts, List.length_pos_of_ne_nil hremNil, by omega⟩
    let newTree : NTree H := ctx.plug leafNew
    have hinOrd : newTree.inOrder = items' := by
      rw [← hdy.hitems, ctx.plug_inOrder leafNew]; rfl
    have hpermNew : newTree.allAddrs.Perm (ctx.ctxAddrs ++ [leaf.addr] ++ lIts.map Item.addr ++ rIts.map Item.addr) := by
      refine (ctx.ctxAddrs_plug_perm leafNew).trans ?_
      have hlP := NTree.allAddrs_leaf_perm leafNew
      rw [List.perm_iff_count]; intro x
      have hlx := List.perm_iff_count.mp hlP x
      simp only [leafNew, List.map_append, List.count_append, List.count_cons, List.count_nil] at hlx ⊢; omega
    have hleafNewSt : leafNew.NodesStored o1 (ctx.parentOf leaf.addr) := by
      refine ⟨⟨rL3, Finmap.lookup_insert _,
        by dsimp only [rL3, rL2, rL1]; eval_upd; exact hpL,
        by dsimp only [rL3, rL2, rL1]; eval_upd; exact hc0L,
        by dsimp only [rL3, rL2, rL1]; eval_upd; exact hc1L,
        by dsimp only [rL3, rL2, rL1]; eval_upd; exact hc2L,
        by dsimp only [rL3, rL2, rL1]; eval_upd; exact hc3L,
        by dsimp only [rL3, rL2, rL1]; eval_upd,
        by dsimp only [rL3, rL2]; eval_upd,
        by dsimp only [rL3]; eval_upd⟩, ?_⟩
      intro it hit
      have hitMem : it.addr ∈ lIts.map Item.addr ++ rIts.map Item.addr := by
        rw [← List.map_append]; exact List.mem_map.mpr ⟨it, hit, rfl⟩
      have hne : it.addr ≠ leaf.addr := fun eq =>
        (List.nodup_cons.mp (List.nodup_append.mp hndSplit).2.1).1 (eq ▸ hitMem)
      exact (hdy.hremItems it hit).congr (agreeStruct_insert_ne hne)
    have hnodesNew : newTree.NodesStored o1 newTree.rootAddr := by
      rw [ctx.plug_rootAddr leafNew, NPath.NodesStored_plug]; exact ⟨hctx1, hleafNewSt⟩
    have hdllNew : ∀ d ≤ H, DLLAt o1 (newTree.levelAt d) := by
      intro d hd
      have h0 := hdll1 _ (hdy.hdllN d hd)
      by_cases hd0 : d = 0
      · subst hd0
        have hEq : newTree.levelAt 0 = ctx.leftLevel 0 ++ [leaf.addr] ++ ctx.rightLevel 0 := by
          rw [ctx.plug_levelAt_le leafNew le_rfl]; rfl
        rw [hEq]; simpa using h0
      · have hEq : newTree.levelAt d = ctx.upperLevel d := ctx.plug_levelAt_gt leafNew (by omega)
        rw [hEq]; simpa [hd0] using h0
    have hcreditLe : newTree.credit ≤ ctx.credit + leaf.credit + 1 := by
      rw [ctx.plug_credit leafNew]
      have hlnCr : leafNew.credit ≤ 1 := by
        change degreeCredit ((lIts ++ rIts).length + 1) ≤ 1
        have hpos : 1 ≤ (lIts ++ rIts).length := List.length_pos_of_ne_nil hremNil
        unfold degreeCredit; split_ifs <;> omega
      omega
    refine ⟨⟨regF, o1 ∪ frame⟩, hwrap _ (Step.exec_ifEq_false h15Ne (by simp [Step.exec, Store.put, regF])),
      by simp only [Store.size, hszO1]; exact le_rfl,
      .inr (.inl ⟨o1, newTree.rootAddr, newTree.credit, fun e => newTree.inOrder_nonempty (hinOrd.trans e),
        rfl, hd1,
        by dsimp only [regF]; eval_upd; rw [hr2Root, ctx.plug_rootAddr leafNew]; rfl,
        by dsimp only [regF]; eval_upd; exact hr2Null,
        by dsimp only [regF]; eval_upd,
        ⟨H, newTree, rfl, hinOrd, (hpermNew.nodup_iff).mpr hdy.hndAll, hdy.hsorted,
          by rw [hk1, hdy.hkeys]; ext x; simp only [List.mem_toFinset]; exact hpermNew.mem_iff.symm,
          hnodesNew, hinOrd ▸ hdll1 _ hdy.hdllI, hdllNew, rfl⟩, hcreditLe⟩)⟩

theorem pairwise_delete_mid {α : Type*} {r : α → α → Prop} {l1 l2 : List α} {x : α}
    (h : List.Pairwise r (l1 ++ [x] ++ l2)) : List.Pairwise r (l1 ++ l2) :=
  h.sublist (by rw [List.append_assoc]; exact (List.Sublist.refl l1).append (List.sublist_cons_self x l2))

theorem NPath.rootOf_comp : ∀ {a b c : ℕ} (p : NPath a b) (q : NPath b c) (x : ℕ),
    (p.comp q).rootOf x = q.rootOf (p.rootOf x)
  | _, _, _, .top, _, _ => rfl
  | _, _, _, .up addr _ _ _ _ _ _ _ _ out, q, _ => NPath.rootOf_comp out q addr

theorem NPath.parentOf_comp_swap {a b c : ℕ} (p : NPath a b) (q1 q2 : NPath b c)
    (hq : ∀ x, q1.parentOf x = q2.parentOf x) (x : ℕ) :
    (p.comp q1).parentOf x = (p.comp q2).parentOf x := by
  cases p with
  | top => exact hq x
  | up _ _ _ _ _ _ _ _ _ _ => rfl

theorem NPath.leftLevel_comp : ∀ {a b c : ℕ} (d : ℕ) (p : NPath a b) (q : NPath b c),
    (p.comp q).leftLevel d = q.leftLevel d ++ p.leftLevel d
  | _, _, _, _, .top, q => by simp [NPath.comp, NPath.leftLevel]
  | _, _, _, d, .up _ _ _ lCs _ _ _ _ _ out, q => by
      simp only [NPath.comp, NPath.leftLevel, NPath.leftLevel_comp d out q, List.append_assoc]

theorem NPath.rightLevel_comp : ∀ {a b c : ℕ} (d : ℕ) (p : NPath a b) (q : NPath b c),
    (p.comp q).rightLevel d = p.rightLevel d ++ q.rightLevel d
  | _, _, _, _, .top, q => by simp [NPath.comp, NPath.rightLevel]
  | _, _, _, d, .up _ _ _ _ rCs _ _ _ _ out, q => by
      simp only [NPath.comp, NPath.rightLevel, NPath.rightLevel_comp d out q, List.append_assoc]

theorem NPath.upperLevel_comp_swap : ∀ {a b c : ℕ} (d : ℕ) (p : NPath a b) (q1 q2 : NPath b c),
    q1.leftLevel d = q2.leftLevel d → q1.rightLevel d = q2.rightLevel d → q1.upperLevel d = q2.upperLevel d →
    (p.comp q1).upperLevel d = (p.comp q2).upperLevel d
  | _, _, _, _, .top, _, _, _, _, hu => hu
  | _, _, _, d, .up _ _ _ _ _ _ _ _ _ out, q1, q2, hl, hr, hu => by
      simp only [NPath.comp, NPath.upperLevel]
      split_ifs
      · rw [NPath.leftLevel_comp, NPath.leftLevel_comp, NPath.rightLevel_comp, NPath.rightLevel_comp, hl, hr]
      · exact NPath.upperLevel_comp_swap d out q1 q2 hl hr hu

/-- Leaf-item case of `deletePreStep`. -/
theorem deletePreStep_leaf_exec {H : ℕ} {tree : NTree H} {ctx : NPath 0 H} {leaf : NTree 0}
    {preI sufI lIts rIts : List Item} {tgt : Item} {owned frame : Rows} {s : Store24}
    (hplug : ctx.plug leaf = tree) (hleaf : leaf.items = lIts ++ [tgt] ++ rIts)
    (hinOrder : tree.inOrder = preI ++ [tgt] ++ sufI)
    (hndTree : tree.allAddrs.Nodup)
    (hsorted : List.Pairwise (· < ·) ((preI ++ [tgt] ++ sufI).map Item.key))
    (hkeys : owned.keys = tree.allAddrs.toFinset)
    (hnodes : tree.NodesStored owned tree.rootAddr)
    (hdllI : DLLAt owned ((preI ++ [tgt] ++ sufI).map Item.addr))
    (hdllN : ∀ d ≤ H, DLLAt owned (tree.levelAt d))
    (hheap : s.heap = owned ∪ frame) (hdisj : owned.Disjoint frame)
    (hregRoot : s.reg rRoot = .ptr tree.rootAddr) (hregItem : s.reg rItem = .ptr tgt.addr) :
    ∃ u, deletePreStep.exec s = some u ∧ u.size ≤ s.size ∧
      BottomDeletePost ctx leaf (preI ++ sufI) u frame := by
  cases s with | mk reg hp =>
  dsimp only at hheap hregRoot hregItem; subst hp
  have hnodesP : (ctx.plug leaf).NodesStored owned (ctx.rootOf leaf.rootAddr) := by
    have hr := ctx.plug_rootAddr leaf; rw [← hr, hplug]; exact hnodes
  obtain ⟨hctxSt, ⟨⟨rL, hlL, hpL, hc0L, hc1L, hc2L, hc3L, hi0L, hi1L, hi2L⟩, hleafIts⟩⟩ :=
    (NPath.NodesStored_plug owned ctx leaf).mp hnodesP
  obtain ⟨rT, hlT, hpT, _⟩ := hleafIts tgt (by rw [hleaf]; simp)
  have htreeIn : (ctx.leftInOrder ++ lIts) ++ [tgt] ++ (rIts ++ ctx.rightInOrder) = preI ++ [tgt] ++ sufI := by
    rw [← hinOrder, ← hplug, ctx.plug_inOrder leaf]; simp [NTree.inOrder, hleaf, List.append_assoc]
  have hndIn : ((ctx.leftInOrder ++ lIts) ++ [tgt] ++ (rIts ++ ctx.rightInOrder)).Nodup := by
    have h2 := List.Nodup.of_map Item.addr (List.nodup_append.mp hndTree).1
    rw [hinOrder, ← htreeIn] at h2; exact h2
  obtain ⟨hpreEq, hsufEq⟩ := nodup_append_mid_inj hndIn htreeIn
  have hitems' : ctx.leftInOrder ++ (lIts ++ rIts) ++ ctx.rightInOrder = preI ++ sufI := by
    rw [← hpreEq, ← hsufEq]; simp [List.append_assoc]
  have hsorted' : List.Pairwise (· < ·) ((preI ++ sufI).map Item.key) := by
    rw [List.map_append]; exact pairwise_delete_mid (by simpa [List.map_append] using hsorted)
  have hpermAll : tree.allAddrs.Perm ((ctx.ctxAddrs ++ [leaf.addr] ++ lIts.map Item.addr ++ rIts.map Item.addr) ++ [tgt.addr]) := by
    rw [← hplug]
    refine (ctx.ctxAddrs_plug_perm leaf).trans ?_
    have hlP := NTree.allAddrs_leaf_perm leaf
    rw [List.perm_iff_count]; intro x
    have hlx := List.perm_iff_count.mp hlP x
    rw [hleaf] at hlx
    simp only [List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil] at hlx ⊢; omega
  have hndSplit : ((ctx.ctxAddrs ++ [leaf.addr] ++ lIts.map Item.addr ++ rIts.map Item.addr) ++ [tgt.addr]).Nodup :=
    (hpermAll.nodup_iff).mp hndTree
  have hndRem : (ctx.ctxAddrs ++ [leaf.addr] ++ lIts.map Item.addr ++ rIts.map Item.addr).Nodup :=
    (List.nodup_append.mp hndSplit).1
  have htgtNotRem : tgt.addr ∉ (ctx.ctxAddrs ++ [leaf.addr] ++ lIts.map Item.addr ++ rIts.map Item.addr) :=
    fun hm => nodup_ne_of_mem_lr hndSplit hm (by simp) rfl
  let reg1 := Function.update reg rNull .nil
  let reg2 := Function.update reg1 reg5 (.ptr leaf.addr)
  let reg3 := Function.update reg2 reg19 .nil
  have hst1 : (Step.clear rNull).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
    simp [Step.exec, Store.put, reg1]
  have hst2 : (Step.read rItem parentField reg5).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
    have h := Step.exec_read rItem parentField reg5 (s := ⟨reg1, owned ∪ frame⟩)
      (by dsimp only [reg1]; eval_upd; exact hregItem) (lookup_union_owned hlT)
    rw [Store.put, hpT] at h; exact h
  have hst3 : (Step.read reg5 child0Field reg19).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ := by
    have h := Step.exec_read reg5 child0Field reg19 (s := ⟨reg2, owned ∪ frame⟩)
      (by dsimp only [reg2]; eval_upd) (lookup_union_owned hlL)
    rw [Store.put, hc0L] at h; exact h
  have h19Null : reg3 reg19 = reg3 rNull := by dsimp only [reg3, reg2, reg1]; eval_upd
  have hdllIMap : DLLAt owned (preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr) := by
    simpa [List.map_append] using hdllI
  have hndIMap : (preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr).Nodup := by
    have h1 : (tree.inOrder.map Item.addr).Nodup := (List.nodup_append.mp hndTree).1
    rw [hinOrder] at h1; simpa [List.map_append] using h1
  obtain ⟨oFree, hstUnlink, hdFree, hkFree, hdllIFree, hagFree, hlkFree⟩ :=
    dllUnlinkFreeStep_exec (rD := rItem) (rP := reg19) (rN := reg20)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨reg3, owned ∪ frame⟩ owned frame (preI.map Item.addr) (sufI.map Item.addr) tgt.addr
      rfl hdisj (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hregItem)
      (by dsimp only [reg3, reg2, reg1]; eval_upd) hdllIMap hndIMap
  let reg4' := Function.update (Function.update reg3 reg19
    (optPtr (if preI.map Item.addr = [] then some tgt.addr else (preI.map Item.addr).getLast?)))
    reg20 (optPtr (sufI.map Item.addr).head?)
  let reg5' := Function.update reg4' reg6 (.ptr tgt.addr)
  have hstCp : (Step.copy rItem reg6).exec ⟨reg4', oFree ∪ frame⟩ = some ⟨reg5', oFree ∪ frame⟩ := by
    have hI : reg4' rItem = .ptr tgt.addr := by dsimp only [reg4', reg3, reg2, reg1]; eval_upd; exact hregItem
    simp [Step.exec, Store.put, hI, reg5']
  have hkFreeEq : oFree.keys = (ctx.ctxAddrs ++ [leaf.addr] ++ lIts.map Item.addr ++ rIts.map Item.addr).toFinset := by
    rw [hkFree, hkeys]; ext x; simp only [Finset.mem_erase, List.mem_toFinset]
    rw [hpermAll.mem_iff, List.mem_append, List.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ => h.resolve_right hne, fun h => ⟨fun e => htgtNotRem (e ▸ h), .inl h⟩⟩
  have hleafRowFree : ∃ rL', oFree.lookup leaf.addr = some rL' ∧
      rL' parentField = .ptr (ctx.parentOf leaf.addr) ∧
      rL' child0Field = .nil ∧ rL' child1Field = .nil ∧ rL' child2Field = .nil ∧ rL' child3Field = .nil ∧
      rL' item0Field = optPtr (leaf.items[0]?.map Item.addr) ∧
      rL' item1Field = optPtr (leaf.items[1]?.map Item.addr) ∧
      rL' item2Field = optPtr (leaf.items[2]?.map Item.addr) := by
    have hne : leaf.addr ≠ tgt.addr := fun e => htgtNotRem (e ▸ by simp)
    obtain ⟨rL', hlL', hf⟩ := hagFree leaf.addr hne rL hlL
    exact ⟨rL', hlL', (hf parentField (by decide)).trans hpL, (hf child0Field (by decide)).trans hc0L,
      (hf child1Field (by decide)).trans hc1L, (hf child2Field (by decide)).trans hc2L, (hf child3Field (by decide)).trans hc3L,
      (hf item0Field (by decide)).trans hi0L, (hf item1Field (by decide)).trans hi1L, (hf item2Field (by decide)).trans hi2L⟩
  have hdllNFree : ∀ d ≤ H, DLLAt oFree (if d = 0 then ctx.leftLevel 0 ++ [leaf.addr] ++ ctx.rightLevel 0 else ctx.upperLevel d) := by
    intro d hd
    have hlevEq : tree.levelAt d = if d = 0 then ctx.leftLevel 0 ++ [leaf.addr] ++ ctx.rightLevel 0 else ctx.upperLevel d := by
      rw [← hplug]
      by_cases hd0 : d = 0
      · subst hd0; rw [ctx.plug_levelAt_le leaf le_rfl]; rfl
      · simp only [hd0, ↓reduceIte]; exact ctx.plug_levelAt_gt leaf (by omega)
    rw [← hlevEq]
    refine dllAt_of_lookup_eq_on (hdllN d hd) (fun a ha => ?_)
    have haNode : a ∈ tree.allNodeAddrs := (tree.mem_allNodeAddrs_iff a).mpr ⟨d, hd, ha⟩
    have haNotIt : a ∉ (preI ++ [tgt] ++ sufI).map Item.addr := fun hm =>
      nodup_ne_of_mem_lr hndTree (by change a ∈ tree.inOrder.map Item.addr; rw [hinOrder]; exact hm) haNode rfl
    exact hlkFree a (fun e => haNotIt (e ▸ by simp))
      (fun p ps hp e => haNotIt (by simp [List.map_append, hp, e]))
      (fun s0 ss hs e => haNotIt (by simp [List.map_append, hs, e]))
  have hdy : BottomDeleteReady ctx leaf lIts rIts tgt.addr (preI ++ sufI) oFree ⟨reg5', oFree ∪ frame⟩ frame :=
    ⟨rfl, hdFree,
      by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd; rw [hregRoot, ← hplug, ctx.plug_rootAddr leaf]; rfl,
      by dsimp only [reg5', reg4', reg3, reg2, reg1]; eval_upd,
      by dsimp only [reg5', reg4', reg3, reg2]; eval_upd,
      by dsimp only [reg5']; eval_upd,
      by rw [hleaf]; simp,
      by have h1 : (leaf.items.map Item.addr).Perm (lIts.map Item.addr ++ rIts.map Item.addr ++ [tgt.addr]) := by
           rw [hleaf]; rw [List.perm_iff_count]; intro x; simp only [List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil]; omega
         exact (h1.nodup_iff).mpr (by
           have hsub : (lIts.map Item.addr ++ rIts.map Item.addr ++ [tgt.addr]).Sublist
               ((ctx.ctxAddrs ++ [leaf.addr] ++ lIts.map Item.addr ++ rIts.map Item.addr) ++ [tgt.addr]) := by
             simp only [List.append_assoc]; exact List.Sublist.trans (by simp) (List.sublist_append_right _ _)
           exact hndSplit.sublist hsub),
      hitems', hndRem, hsorted', hkFreeEq,
      hctxSt.congr_ctxAddrs (fun a ha => hagFree a (fun e => htgtNotRem (e ▸ by simp [ha]))),
      hleafRowFree,
      by
        intro it hit
        rcases List.mem_append.mp hit with hL | hR
        · exact (hleafIts it (by rw [hleaf]; simp [hL])).congr
            (hagFree it.addr (fun e => htgtNotRem (e ▸ by simp [List.mem_map.mpr ⟨it, hL, rfl⟩])))
        · exact (hleafIts it (by rw [hleaf]; simp [hR])).congr
            (hagFree it.addr (fun e => htgtNotRem (e ▸ by simp [List.mem_map.mpr ⟨it, hR, rfl⟩]))),
      by simpa [List.map_append] using hdllIFree, hdllNFree⟩
  obtain ⟨u, huExec, huSz, huPost⟩ := removeFromLeafStep_exec hdy
  have hszPre : (⟨reg5', oFree ∪ frame⟩ : Store24).size ≤ (⟨reg, owned ∪ frame⟩ : Store24).size := by
    simp only [Store.size, rows_union_card hdFree, rows_union_card hdisj, hkFree]
    have := Finset.card_erase_le (s := owned.keys) (a := tgt.addr); omega
  refine ⟨u, ?_, huSz.trans hszPre, huPost⟩
  exact Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq hst3
    (Step.exec_seq (Step.exec_ifEq_true h19Null (Step.exec_seq hstUnlink hstCp)) huExec)))

/-- Replaces `tgt` by `prv` in an internal node `nd`'s item slots `item0..item2`. -/
private theorem replaceNdItemStep_exec {reg : Fin R → Word} {owned frame : Rows}
    {ndAddr : ℕ} {rowNd : Record} {ndItems lIts rIts : List Item} {tgt prv : Item}
    (hits : ndItems = lIts ++ [tgt] ++ rIts) (hhi : ndItems.length ≤ 3)
    (hndL : (lIts.map Item.addr ++ [tgt.addr] ++ rIts.map Item.addr).Nodup)
    (hlNd : owned.lookup ndAddr = some rowNd) (hdisj : owned.Disjoint frame)
    (hi0Nd : rowNd item0Field = optPtr (ndItems[0]?.map Item.addr))
    (hi1Nd : rowNd item1Field = optPtr (ndItems[1]?.map Item.addr))
    (hi2Nd : rowNd item2Field = optPtr (ndItems[2]?.map Item.addr))
    (hrI : reg rItem = .ptr tgt.addr) (hr5 : reg reg5 = .ptr ndAddr) (hr6 : reg reg6 = .ptr prv.addr)
    (hr15 : reg reg15 = optPtr (ndItems[0]?.map Item.addr))
    (hr16 : reg reg16 = optPtr (ndItems[1]?.map Item.addr)) :
    ∃ (rowNd' : Record),
      (Step.ifEq rItem reg15 (.write reg5 item0Field reg6)
        (.ifEq rItem reg16 (.write reg5 item1Field reg6) (.write reg5 item2Field reg6))).exec ⟨reg, owned ∪ frame⟩ =
        some ⟨reg, owned.insert ndAddr rowNd' ∪ frame⟩ ∧
      rowNd' prevField = rowNd prevField ∧ rowNd' nextField = rowNd nextField ∧
      rowNd' parentField = rowNd parentField ∧
      rowNd' child0Field = rowNd child0Field ∧ rowNd' child1Field = rowNd child1Field ∧
      rowNd' child2Field = rowNd child2Field ∧ rowNd' child3Field = rowNd child3Field ∧
      rowNd' item0Field = optPtr ((lIts ++ (prv :: rIts))[0]?.map Item.addr) ∧
      rowNd' item1Field = optPtr ((lIts ++ (prv :: rIts))[1]?.map Item.addr) ∧
      rowNd' item2Field = optPtr ((lIts ++ (prv :: rIts))[2]?.map Item.addr) := by
  cases lIts with
  | nil =>
      have hEq0 : reg rItem = reg reg15 := by rw [hrI, hr15, hits]; simp [optPtr]
      let r' := Function.update rowNd item0Field (.ptr prv.addr)
      refine ⟨r', Step.exec_ifEq_true hEq0 (by
        have h := exec_write_owned (b := reg5) (f := item0Field) (v := reg6) hr5 hlNd hdisj; rw [hr6] at h; exact h),
        by dsimp only [r']; eval_upd, by dsimp only [r']; eval_upd, by dsimp only [r']; eval_upd,
        by dsimp only [r']; eval_upd, by dsimp only [r']; eval_upd, by dsimp only [r']; eval_upd, by dsimp only [r']; eval_upd,
        by dsimp only [r']; eval_upd; simp [optPtr],
        by dsimp only [r']; eval_upd; rw [hi1Nd, hits]; rfl,
        by dsimp only [r']; eval_upd; rw [hi2Nd, hits]; rfl⟩
  | cons x0 l1 =>
      have hne0 : reg rItem ≠ reg reg15 := by
        rw [hrI, hr15, hits]; simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, optPtr]
        simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons] at hndL
        exact fun e => hndL.1 (.inl (.inr (.inl (Word.ptr.inj e).symm)))
      cases l1 with
      | nil =>
          have hEq1 : reg rItem = reg reg16 := by rw [hrI, hr16, hits]; simp [optPtr]
          let r' := Function.update rowNd item1Field (.ptr prv.addr)
          refine ⟨r', Step.exec_ifEq_false hne0 (Step.exec_ifEq_true hEq1 (by
            have h := exec_write_owned (b := reg5) (f := item1Field) (v := reg6) hr5 hlNd hdisj; rw [hr6] at h; exact h)),
            by dsimp only [r']; eval_upd, by dsimp only [r']; eval_upd, by dsimp only [r']; eval_upd,
            by dsimp only [r']; eval_upd, by dsimp only [r']; eval_upd, by dsimp only [r']; eval_upd, by dsimp only [r']; eval_upd,
            by dsimp only [r']; eval_upd; rw [hi0Nd, hits]; rfl,
            by dsimp only [r']; eval_upd; simp [optPtr],
            by dsimp only [r']; eval_upd; rw [hi2Nd, hits]; rfl⟩
      | cons x1 l2 =>
          cases l2 with
          | cons _ _ => rw [hits] at hhi; simp at hhi; omega
          | nil =>
              have hrNil : rIts = [] := List.eq_nil_of_length_eq_zero (by rw [hits] at hhi; simp at hhi; omega)
              have hne1 : reg rItem ≠ reg reg16 := by
                rw [hrI, hr16, hits]; simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, optPtr]
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hndL
                exact fun e => hndL.2.1 (.inl (Word.ptr.inj e).symm)
              let r' := Function.update rowNd item2Field (.ptr prv.addr)
              refine ⟨r', Step.exec_ifEq_false hne0 (Step.exec_ifEq_false hne1 (by
                have h := exec_write_owned (b := reg5) (f := item2Field) (v := reg6) hr5 hlNd hdisj; rw [hr6] at h; exact h)),
                by dsimp only [r']; eval_upd, by dsimp only [r']; eval_upd, by dsimp only [r']; eval_upd,
                by dsimp only [r']; eval_upd, by dsimp only [r']; eval_upd, by dsimp only [r']; eval_upd, by dsimp only [r']; eval_upd,
                by dsimp only [r']; eval_upd; rw [hi0Nd, hits]; rfl,
                by dsimp only [r']; eval_upd; rw [hi1Nd, hits]; rfl,
                by dsimp only [r']; eval_upd; rw [hrNil]; simp [optPtr]⟩

/-- Internal-item case of `deletePreStep`: swaps `tgt` with its in-order predecessor `prv`
(the last item of the rightmost bottom leaf of `cL`), unlinks & `.free`s `tgt`, and deletes
`prv` from that bottom leaf! -/
theorem deletePreStep_internal_exec {H d : ℕ} {tree : NTree H} {ctx : NPath (d + 1) H}
    {nd : NTree (d + 1)} {preI sufI lIts rIts : List Item} {tgt : Item}
    {lCs rCs : List (NTree d)} {cL cR : NTree d}
    {owned frame : Rows} {s : Store24}
    (hplug : ctx.plug nd = tree) (hits : nd.items = lIts ++ [tgt] ++ rIts)
    (hcs : nd.children = lCs ++ [cL, cR] ++ rCs)
    (hl : lCs.length = lIts.length) (hr : rCs.length = rIts.length)
    (hinOrder : tree.inOrder = preI ++ [tgt] ++ sufI)
    (hndTree : tree.allAddrs.Nodup)
    (hsorted : List.Pairwise (· < ·) ((preI ++ [tgt] ++ sufI).map Item.key))
    (hkeys : owned.keys = tree.allAddrs.toFinset)
    (hnodes : tree.NodesStored owned tree.rootAddr)
    (hdllI : DLLAt owned ((preI ++ [tgt] ++ sufI).map Item.addr))
    (hdllN : ∀ k ≤ H, DLLAt owned (tree.levelAt k))
    (hheap : s.heap = owned ∪ frame) (hdisj : owned.Disjoint frame)
    (hregRoot : s.reg rRoot = .ptr tree.rootAddr) (hregItem : s.reg rItem = .ptr tgt.addr) :
    ∃ (fullCtx : NPath 0 H) (leaf : NTree 0) (u : Store24),
      deletePreStep.exec s = some u ∧ u.size ≤ s.size ∧
      fullCtx.credit + leaf.credit = tree.credit ∧
      BottomDeletePost fullCtx leaf (preI ++ sufI) u frame := by
  cases s with | mk reg hp =>
  dsimp only at hheap hregRoot hregItem; subst hp
  -- Locate rightmost bottom leaf of `cL`, whose last item `prv` is the immediate predecessor of `tgt`!
  let rR := cL.locateRightmost
  let pR : NPath 0 d := rR.val.1
  let leaf : NTree 0 := rR.val.2
  have hpRPlug : pR.plug leaf = cL := rR.property.1
  have hpRRight : pR.rightInOrder = [] := rR.property.2.1
  have hleafNe : leaf.items ≠ [] := fun h => by have := leaf.hlo; simp [h] at this
  let prv : Item := leaf.items.getLast hleafNe
  let leafFront : List Item := leaf.items.dropLast
  have hleafSplit : leaf.items = leafFront ++ [prv] := (List.dropLast_append_getLast hleafNe).symm
  have hloNd : 1 ≤ lIts.length + (tgt :: rIts).length := by have := nd.hlo; rw [hits] at this; simp at this ⊢; omega
  have hhiNd : lIts.length + (tgt :: rIts).length ≤ 3 := by have := nd.hhi; rw [hits] at this; simp at this ⊢; omega
  let ndStepOld : NPath d (d + 1) :=
    .up nd.addr lIts (tgt :: rIts) lCs (cR :: rCs) hl (by simp [hr]) hloNd hhiNd .top
  let ndStepNew : NPath d (d + 1) :=
    .up nd.addr lIts (prv :: rIts) lCs (cR :: rCs) hl (by simp [hr]) hloNd hhiNd .top
  have hndPlug : ndStepOld.plug cL = nd := by
    have hI : lIts ++ (tgt :: rIts) = nd.items := by rw [hits]; simp [List.append_assoc]
    have hC : lCs ++ [cL] ++ (cR :: rCs) = nd.children := by rw [hcs]; simp [List.append_assoc]
    change (⟨nd.addr, lIts ++ (tgt :: rIts), lCs ++ [cL] ++ (cR :: rCs), _, _, _⟩ : BranchNode _) = nd
    cases nd; simp only [BranchNode.mk.injEq]; exact ⟨trivial, hI, hC⟩
  let fullCtxOld : NPath 0 H := pR.comp (ndStepOld.comp ctx)
  let fullCtxNew : NPath 0 H := pR.comp (ndStepNew.comp ctx)
  have hfullPlug : fullCtxOld.plug leaf = tree := by
    rw [NPath.comp_plug, NPath.comp_plug, hpRPlug, hndPlug, hplug]
  have hcreditEq : fullCtxNew.credit + leaf.credit = tree.credit := by
    rw [← hfullPlug, fullCtxOld.plug_credit leaf]
    simp only [fullCtxNew, fullCtxOld, NPath.credit_comp, ndStepNew, ndStepOld, NPath.credit]; rfl
  have hfullRightOld : fullCtxOld.rightInOrder =
      [tgt] ++ cR.inOrder ++ interleaveSuffix rIts (rCs.map NTree.inOrder) ++ ctx.rightInOrder := by
    simp only [fullCtxOld, NPath.comp_rightInOrder, hpRRight, List.nil_append, ndStepOld,
      NPath.rightInOrder, List.append_nil, List.map_cons, interleaveSuffix, List.append_assoc, List.cons_append]
  have hfullRightNew : fullCtxNew.rightInOrder =
      [prv] ++ cR.inOrder ++ interleaveSuffix rIts (rCs.map NTree.inOrder) ++ ctx.rightInOrder := by
    simp only [fullCtxNew, NPath.comp_rightInOrder, hpRRight, List.nil_append, ndStepNew,
      NPath.rightInOrder, List.append_nil, List.map_cons, interleaveSuffix, List.append_assoc, List.cons_append]
  have hfullLeftEq : fullCtxNew.leftInOrder = fullCtxOld.leftInOrder := by
    simp only [fullCtxNew, fullCtxOld, NPath.comp_leftInOrder, ndStepNew, ndStepOld, NPath.leftInOrder]
  have htreeIn : (fullCtxOld.leftInOrder ++ leaf.items) ++ [tgt] ++
      (cR.inOrder ++ interleaveSuffix rIts (rCs.map NTree.inOrder) ++ ctx.rightInOrder) = preI ++ [tgt] ++ sufI := by
    rw [← hinOrder, ← hfullPlug, fullCtxOld.plug_inOrder leaf, hfullRightOld]
    simp [NTree.inOrder, List.append_assoc]
  have hndIn : ((fullCtxOld.leftInOrder ++ leaf.items) ++ [tgt] ++
      (cR.inOrder ++ interleaveSuffix rIts (rCs.map NTree.inOrder) ++ ctx.rightInOrder)).Nodup := by
    have h2 := List.Nodup.of_map Item.addr (List.nodup_append.mp hndTree).1
    rw [hinOrder, ← htreeIn] at h2; exact h2
  obtain ⟨hpreEq, hsufEq⟩ := nodup_append_mid_inj hndIn htreeIn
  have hitems' : fullCtxNew.leftInOrder ++ (leafFront ++ []) ++ fullCtxNew.rightInOrder = preI ++ sufI := by
    rw [hfullLeftEq, hfullRightNew, List.append_nil, ← hpreEq, ← hsufEq, hleafSplit]
    simp [List.append_assoc]
  have hsorted' : List.Pairwise (· < ·) ((preI ++ sufI).map Item.key) := by
    rw [List.map_append]; exact pairwise_delete_mid (by simpa [List.map_append] using hsorted)
  -- Key `Perm` relating `tree.allAddrs` to `fullCtxNew`'s remaining addresses + `[tgt.addr]`!
  have hpermStep : ∀ (x : ℕ), (fullCtxNew.ctxAddrs ++ [leaf.addr] ++ leafFront.map Item.addr ++ [].map Item.addr ++ [tgt.addr]).count x =
      tree.allAddrs.count x := by
    intro x
    have h1 := List.perm_iff_count.mp (fullCtxOld.ctxAddrs_plug_perm leaf) x
    have h2 := List.perm_iff_count.mp (NTree.allAddrs_leaf_perm leaf) x
    have h3 := List.perm_iff_count.mp (NPath.ctxAddrs_comp_perm pR (ndStepOld.comp ctx)) x
    have h4 := List.perm_iff_count.mp (NPath.ctxAddrs_comp_perm pR (ndStepNew.comp ctx)) x
    have h5 := List.perm_iff_count.mp (NPath.ctxAddrs_up_perm nd.addr lIts (tgt :: rIts) lCs (cR :: rCs) hl (by simp [hr]) hloNd hhiNd ctx) x
    have h6 := List.perm_iff_count.mp (NPath.ctxAddrs_up_perm nd.addr lIts (prv :: rIts) lCs (cR :: rCs) hl (by simp [hr]) hloNd hhiNd ctx) x
    rw [hfullPlug] at h1
    rw [hleafSplit] at h2
    simp only [fullCtxOld, fullCtxNew, ndStepOld, ndStepNew, NPath.comp] at h1 h3 h4 ⊢
    simp only [List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil] at h1 h2 h3 h4 h5 h6 ⊢
    omega
  have hpermTree : tree.allAddrs.Perm ((fullCtxNew.ctxAddrs ++ [leaf.addr] ++ leafFront.map Item.addr ++ [].map Item.addr) ++ [tgt.addr]) :=
    List.perm_iff_count.mpr (fun x => (hpermStep x).symm)
  have hndSplit : ((fullCtxNew.ctxAddrs ++ [leaf.addr] ++ leafFront.map Item.addr ++ [].map Item.addr) ++ [tgt.addr]).Nodup :=
    (hpermTree.nodup_iff).mp hndTree
  have hndRem : (fullCtxNew.ctxAddrs ++ [leaf.addr] ++ leafFront.map Item.addr ++ [].map Item.addr).Nodup :=
    (List.nodup_append.mp hndSplit).1
  have htgtNotRem : tgt.addr ∉ (fullCtxNew.ctxAddrs ++ [leaf.addr] ++ leafFront.map Item.addr ++ [].map Item.addr) :=
    fun hm => nodup_ne_of_mem_lr hndSplit hm (by simp) rfl
  -- Also decompose `tree.allAddrs` around `nd`, `pR`, `leaf`, `prv`, `tgt` for pairwise disjointness!
  have hpermDecomp : tree.allAddrs.Perm
      ((pR.ctxAddrs ++ [leaf.addr] ++ leafFront.map Item.addr ++ ctx.ctxAddrs ++ lIts.map Item.addr ++ rIts.map Item.addr ++
        lCs.flatMap NTree.allAddrs ++ (cR :: rCs).flatMap NTree.allAddrs) ++ [nd.addr, prv.addr, tgt.addr]) := by
    rw [List.perm_iff_count]; intro x
    have h1 := List.perm_iff_count.mp (fullCtxOld.ctxAddrs_plug_perm leaf) x
    have h2 := List.perm_iff_count.mp (NTree.allAddrs_leaf_perm leaf) x
    have h3 := List.perm_iff_count.mp (NPath.ctxAddrs_comp_perm pR (ndStepOld.comp ctx)) x
    have h5 := List.perm_iff_count.mp (NPath.ctxAddrs_up_perm nd.addr lIts (tgt :: rIts) lCs (cR :: rCs) hl (by simp [hr]) hloNd hhiNd ctx) x
    rw [hfullPlug] at h1; rw [hleafSplit] at h2
    simp only [fullCtxOld, ndStepOld, NPath.comp] at h1 h3
    simp only [List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil] at h1 h2 h3 h5 ⊢
    omega
  have hndDec := (hpermDecomp.nodup_iff).mp hndTree
  have hneNdPrv : nd.addr ≠ prv.addr := by
    have h3 := (List.nodup_append.mp hndDec).2.1; simp only [List.nodup_cons, List.mem_cons] at h3
    exact fun e => h3.1 (.inl e)
  have hneNdTgt : nd.addr ≠ tgt.addr := by
    have h3 := (List.nodup_append.mp hndDec).2.1; simp only [List.nodup_cons, List.mem_cons] at h3
    exact fun e => h3.1 (.inr (.inl e))
  have hnePrvTgt : prv.addr ≠ tgt.addr := by
    have h3 := (List.nodup_append.mp hndDec).2.1; simp only [List.nodup_cons, List.mem_cons] at h3
    exact fun e => h3.2.1 (.inl e)
  -- Unpack `NodesStored` for `nd` and `leaf`!
  have hnodesNd : (ctx.plug nd).NodesStored owned (ctx.rootOf nd.rootAddr) := by
    have hr := ctx.plug_rootAddr nd; rw [← hr, hplug]; exact hnodes
  obtain ⟨hctxSt, ⟨⟨rowNd, hlNd, hpNd, hc0Nd, hc1Nd, hc2Nd, hc3Nd, hi0Nd, hi1Nd, hi2Nd⟩, hitsNd, hcsNd⟩⟩ :=
    (NPath.NodesStored_plug owned ctx nd).mp hnodesNd
  obtain ⟨rowT, hlT, hpT, _⟩ := hitsNd tgt (by rw [hits]; simp)
  have hc0NdNe : rowNd child0Field ≠ .nil := by
    have hneC : nd.children ≠ [] := by rw [hcs]; simp
    cases hch0 : nd.children with
    | nil => exact (hneC hch0).elim
    | cons ch0 _ => rw [hc0Nd, hch0]; simp [optPtr]
  have hnodesLeaf : (fullCtxOld.plug leaf).NodesStored owned (fullCtxOld.rootOf leaf.rootAddr) := by
    have hr := fullCtxOld.plug_rootAddr leaf; rw [← hr, hfullPlug]; exact hnodes
  obtain ⟨hfullCtxOldSt, ⟨⟨rL, hlL, hpL, hc0L, hc1L, hc2L, hc3L, hi0L, hi1L, hi2L⟩, hitsL⟩⟩ :=
    (NPath.NodesStored_plug owned fullCtxOld leaf).mp hnodesLeaf
  have hprvSt : ItemStored owned leaf.addr prv := hitsL prv (List.getLast_mem hleafNe)
  have ⟨rowPrv, hlPrv, hpPrv, _⟩ := hprvSt
  -- Extract `rowT prevField = .ptr prv.addr` from `hdllI`!
  have hdllIMap : DLLAt owned (preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr) := by
    simpa [List.map_append] using hdllI
  have hndIMap : (preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr).Nodup := by
    have h1 : (tree.inOrder.map Item.addr).Nodup := (List.nodup_append.mp hndTree).1
    rw [hinOrder] at h1; simpa [List.map_append] using h1
  have hpreMapEq : preI.map Item.addr = (fullCtxOld.leftInOrder ++ leafFront).map Item.addr ++ [prv.addr] := by
    rw [← hpreEq, hleafSplit]; simp [List.append_assoc]
  have hrowTPrev : rowT prevField = .ptr prv.addr := by
    have hidx : (preI.map Item.addr).length < (preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr).length := by simp
    obtain ⟨rx, hlx, hpx, _⟩ := hdllIMap (preI.map Item.addr).length hidx
    have hget : (preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr)[(preI.map Item.addr).length]'hidx = tgt.addr := by
      have h1 : (preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr)[(preI.map Item.addr).length]? = some tgt.addr := by
        rw [List.append_assoc, List.getElem?_append_right le_rfl]; simp
      exact Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans h1)
    rw [hget] at hlx
    have hreq : rx = rowT := Option.some.inj (hlx.symm.trans hlT)
    rw [← hreq, hpx]
    have hpred : (preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr)[(preI.map Item.addr).length - 1]? = some prv.addr := by
      rw [hpreMapEq]; simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_right le_rfl]; simp
    rw [hpred]; rfl
  -- Execute prefix: `clear rNull; read rItem parentField reg5; read reg5 child0Field reg19` → false branch!
  let reg1 := Function.update reg rNull .nil
  let reg2 := Function.update reg1 reg5 (.ptr nd.addr)
  let reg3 := Function.update reg2 reg19 (rowNd child0Field)
  have hst1 : (Step.clear rNull).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
    simp [Step.exec, Store.put, reg1]
  have hst2 : (Step.read rItem parentField reg5).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
    have h := Step.exec_read rItem parentField reg5 (s := ⟨reg1, owned ∪ frame⟩)
      (by dsimp only [reg1]; eval_upd; exact hregItem) (lookup_union_owned hlT)
    rw [Store.put, hpT] at h; exact h
  have hst3 : (Step.read reg5 child0Field reg19).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ := by
    have h := Step.exec_read reg5 child0Field reg19 (s := ⟨reg2, owned ∪ frame⟩)
      (by dsimp only [reg2]; eval_upd) (lookup_union_owned hlNd)
    rw [Store.put] at h; exact h
  have h19Ne : reg3 reg19 ≠ reg3 rNull := by
    dsimp only [reg3, reg2, reg1]; eval_upd; exact hc0NdNe
  -- False branch step 1..4: read `reg6 := prv`, `reg7 := leaf`, `reg15 := nd.item0`, `reg16 := nd.item1`!
  let reg4' := Function.update reg3 reg6 (.ptr prv.addr)
  let reg5' := Function.update reg4' reg7 (.ptr leaf.addr)
  let reg6' := Function.update reg5' reg15 (optPtr (nd.items[0]?.map Item.addr))
  let reg7' := Function.update reg6' reg16 (optPtr (nd.items[1]?.map Item.addr))
  have hstF1 : (Step.read rItem prevField reg6).exec ⟨reg3, owned ∪ frame⟩ = some ⟨reg4', owned ∪ frame⟩ := by
    have h := Step.exec_read rItem prevField reg6 (s := ⟨reg3, owned ∪ frame⟩)
      (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hregItem) (lookup_union_owned hlT)
    rw [Store.put, hrowTPrev] at h; exact h
  have hstF2 : (Step.read reg6 parentField reg7).exec ⟨reg4', owned ∪ frame⟩ = some ⟨reg5', owned ∪ frame⟩ := by
    have h := Step.exec_read reg6 parentField reg7 (s := ⟨reg4', owned ∪ frame⟩)
      (by dsimp only [reg4']; eval_upd) (lookup_union_owned hlPrv)
    rw [Store.put, hpPrv] at h; exact h
  have hstF3 : (Step.read reg5 item0Field reg15).exec ⟨reg5', owned ∪ frame⟩ = some ⟨reg6', owned ∪ frame⟩ := by
    have h := Step.exec_read reg5 item0Field reg15 (s := ⟨reg5', owned ∪ frame⟩)
      (by dsimp only [reg5', reg4', reg3, reg2]; eval_upd) (lookup_union_owned hlNd)
    rw [Store.put, hi0Nd] at h; exact h
  have hstF4 : (Step.read reg5 item1Field reg16).exec ⟨reg6', owned ∪ frame⟩ = some ⟨reg7', owned ∪ frame⟩ := by
    have h := Step.exec_read reg5 item1Field reg16 (s := ⟨reg6', owned ∪ frame⟩)
      (by dsimp only [reg6', reg5', reg4', reg3, reg2]; eval_upd) (lookup_union_owned hlNd)
    rw [Store.put, hi1Nd] at h; exact h
  -- False branch step 5: replace `tgt` by `prv` in `nd`'s item slots!
  let ndItemsNew : List Item := lIts ++ (prv :: rIts)
  have hndL : (lIts.map Item.addr ++ [tgt.addr] ++ rIts.map Item.addr).Nodup := by
    have hsub : (lIts.map Item.addr ++ [tgt.addr] ++ rIts.map Item.addr).Perm
        (lIts.map Item.addr ++ rIts.map Item.addr ++ [tgt.addr]) := by
      rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
    refine (hsub.nodup_iff).mpr (hndDec.sublist ?_)
    have h1 : (lIts.map Item.addr ++ rIts.map Item.addr).Sublist
        (pR.ctxAddrs ++ [leaf.addr] ++ leafFront.map Item.addr ++ ctx.ctxAddrs ++ lIts.map Item.addr ++ rIts.map Item.addr ++
          lCs.flatMap NTree.allAddrs ++ (cR :: rCs).flatMap NTree.allAddrs) := by
      rw [List.append_assoc (pR.ctxAddrs ++ [leaf.addr] ++ leafFront.map Item.addr ++ ctx.ctxAddrs) (lIts.map Item.addr)]
      exact List.Sublist.trans (List.sublist_append_right _ _)
        (List.Sublist.trans (List.sublist_append_left _ _) (List.sublist_append_left _ _))
    exact h1.append (by simp)
  obtain ⟨rowNd', hstRepl, hprevNd', hnextNd', hparNd', hc0Nd', hc1Nd', hc2Nd', hc3Nd', hi0Nd', hi1Nd', hi2Nd'⟩ :=
    replaceNdItemStep_exec (reg := reg7') hits nd.hhi hndL hlNd hdisj hi0Nd hi1Nd hi2Nd
      (by dsimp only [reg7', reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hregItem)
      (by dsimp only [reg7', reg6', reg5', reg4', reg3, reg2]; eval_upd)
      (by dsimp only [reg7', reg6', reg5', reg4']; eval_upd)
      (by dsimp only [reg7', reg6']; eval_upd)
      (by dsimp only [reg7']; eval_upd)
  let o1 := owned.insert nd.addr rowNd'
  have hndNotF : nd.addr ∉ frame := fun hf => hdisj nd.addr (Finmap.mem_of_lookup_eq_some hlNd) hf
  have hd1 : o1.Disjoint frame := rows_disjoint_insert_left hdisj hndNotF
  have hk1 : o1.keys = owned.keys := keys_insert_of_lookup hlNd
  have hdll1 : ∀ L, DLLAt owned L → DLLAt o1 L := fun L hL =>
    hL.congr (fun a _ r hr => by
      by_cases ha : a = nd.addr
      · subst ha; rw [Finmap.lookup_insert]
        have heq := Option.some.inj (hlNd.symm.trans hr)
        exact ⟨rowNd', rfl, hprevNd'.trans (by rw [heq]), hnextNd'.trans (by rw [heq])⟩
      · exact ⟨r, by rw [Finmap.lookup_insert_of_ne _ ha]; exact hr, rfl, rfl⟩)
  -- False branch step 6: write `prv.parent := nd.addr`!
  have hlPrv1 : o1.lookup prv.addr = some rowPrv := by
    rw [Finmap.lookup_insert_of_ne _ hneNdPrv.symm]; exact hlPrv
  have hprvNotF : prv.addr ∉ frame := fun hf => hdisj prv.addr (Finmap.mem_of_lookup_eq_some hlPrv) hf
  let rowPrv' := Function.update rowPrv parentField (.ptr nd.addr)
  let o2 := o1.insert prv.addr rowPrv'
  have hd2 : o2.Disjoint frame := rows_disjoint_insert_left hd1 hprvNotF
  have hk2 : o2.keys = owned.keys := (keys_insert_of_lookup hlPrv1).trans hk1
  have hstRep : (Step.write reg6 parentField reg5).exec ⟨reg7', o1 ∪ frame⟩ = some ⟨reg7', o2 ∪ frame⟩ := by
    have h := exec_write_owned (reg := reg7') (b := reg6) (f := parentField) (v := reg5)
      (by dsimp only [reg7', reg6', reg5', reg4']; eval_upd) hlPrv1 hd1
    have hr75 : reg7' reg5 = .ptr nd.addr := by dsimp only [reg7', reg6', reg5', reg4', reg3, reg2]; eval_upd
    rw [hr75] at h; exact h
  have hdll2 : ∀ L, DLLAt owned L → DLLAt o2 L := fun L hL =>
    (hdll1 L hL).congr_insert_struct hlPrv1 (f := parentField) (w := .ptr nd.addr) (by decide)
  have hprvSt2 : ItemStored o2 nd.addr prv :=
    (hprvSt.congr (agreeStruct_insert_ne hneNdPrv.symm)).reparent hlPrv1
  -- False branch step 7: `dllUnlinkFreeStep rItem reg19 reg20`!
  obtain ⟨o3, hstUnlink, hd3, hk3, hdllI3, hag3, hlk3⟩ :=
    dllUnlinkFreeStep_exec (rD := rItem) (rP := reg19) (rN := reg20)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨reg7', o2 ∪ frame⟩ o2 frame (preI.map Item.addr) (sufI.map Item.addr) tgt.addr
      rfl hd2 (by dsimp only [reg7', reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; exact hregItem)
      (by dsimp only [reg7', reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd)
      (hdll2 _ hdllIMap) hndIMap
  let reg8' := Function.update (Function.update reg7' reg19
    (optPtr (if preI.map Item.addr = [] then some tgt.addr else (preI.map Item.addr).getLast?)))
    reg20 (optPtr (sufI.map Item.addr).head?)
  let reg9' := Function.update reg8' reg5 (.ptr leaf.addr)
  have hstCp : (Step.copy reg7 reg5).exec ⟨reg8', o3 ∪ frame⟩ = some ⟨reg9', o3 ∪ frame⟩ := by
    have h7 : reg8' reg7 = .ptr leaf.addr := by dsimp only [reg8', reg7', reg6', reg5']; eval_upd
    simp [Step.exec, Store.put, h7, reg9']
  -- Helper: any `a` disjoint from `{nd.addr, prv.addr, tgt.addr}` has `AgreeStruct owned o3 a`!
  have hagAll : ∀ a, a ≠ nd.addr → a ≠ prv.addr → a ≠ tgt.addr → AgreeStruct owned o3 a :=
    fun a h1 h2 h3 r hr => by
      obtain ⟨r1, h1', hf1⟩ := agreeStruct_insert_ne h1 r hr
      obtain ⟨r2, h2', hf2⟩ := agreeStruct_insert_ne h2 r1 h1'
      obtain ⟨r3, h3', hf3⟩ := hag3 a h3 r2 h2'
      exact ⟨r3, h3', fun f hf => (hf3 f hf).trans ((hf2 f hf).trans (hf1 f hf))⟩
  have hmemNot3 : ∀ a ∈ pR.ctxAddrs ++ [leaf.addr] ++ leafFront.map Item.addr ++ ctx.ctxAddrs ++
      lIts.map Item.addr ++ rIts.map Item.addr ++ lCs.flatMap NTree.allAddrs ++ (cR :: rCs).flatMap NTree.allAddrs,
      a ≠ nd.addr ∧ a ≠ prv.addr ∧ a ≠ tgt.addr := fun a ha =>
    ⟨nodup_ne_of_mem_lr hndDec ha (by simp), nodup_ne_of_mem_lr hndDec ha (by simp), nodup_ne_of_mem_lr hndDec ha (by simp)⟩
  -- Prove `fullCtxNew.NodesStored o3 leaf.addr` using `NPath.NodesStored_comp_swap`!
  have hq2St : (ndStepNew.comp ctx).NodesStored o3 (pR.rootOf leaf.addr) := by
    have hndRow3 : ∃ r, o3.lookup nd.addr = some r ∧
        r parentField = .ptr (ctx.parentOf nd.addr) ∧
        r child0Field = optPtr ((lCs.map NTree.rootAddr ++ [pR.rootOf leaf.addr] ++ (cR :: rCs).map NTree.rootAddr)[0]?) ∧
        r child1Field = optPtr ((lCs.map NTree.rootAddr ++ [pR.rootOf leaf.addr] ++ (cR :: rCs).map NTree.rootAddr)[1]?) ∧
        r child2Field = optPtr ((lCs.map NTree.rootAddr ++ [pR.rootOf leaf.addr] ++ (cR :: rCs).map NTree.rootAddr)[2]?) ∧
        r child3Field = optPtr ((lCs.map NTree.rootAddr ++ [pR.rootOf leaf.addr] ++ (cR :: rCs).map NTree.rootAddr)[3]?) ∧
        r item0Field = optPtr (ndItemsNew[0]?.map Item.addr) ∧
        r item1Field = optPtr (ndItemsNew[1]?.map Item.addr) ∧
        r item2Field = optPtr (ndItemsNew[2]?.map Item.addr) := by
      have hagNd : AgreeStruct o1 o3 nd.addr := fun r hr => by
        obtain ⟨r1, h1', hf1⟩ := agreeStruct_insert_ne hneNdPrv r hr
        obtain ⟨r2, h2', hf2⟩ := hag3 nd.addr hneNdTgt r1 h1'
        exact ⟨r2, h2', fun f hf => (hf2 f hf).trans (hf1 f hf)⟩
      obtain ⟨r, hlr, hf⟩ := hagNd rowNd' (Finmap.lookup_insert _)
      have hcsEq : nd.children.map NTree.rootAddr =
          lCs.map NTree.rootAddr ++ [pR.rootOf leaf.addr] ++ (cR :: rCs).map NTree.rootAddr := by
        simp only [hcs, List.map_append, List.map_cons, List.map_nil, ← hpRPlug, pR.plug_rootAddr leaf, List.append_assoc]
        rfl
      refine ⟨r, hlr, (hf parentField (by decide)).trans (hparNd'.trans hpNd),
        (hf child0Field (by decide)).trans (hc0Nd'.trans (by rw [hc0Nd, ← List.getElem?_map, hcsEq])),
        (hf child1Field (by decide)).trans (hc1Nd'.trans (by rw [hc1Nd, ← List.getElem?_map, hcsEq])),
        (hf child2Field (by decide)).trans (hc2Nd'.trans (by rw [hc2Nd, ← List.getElem?_map, hcsEq])),
        (hf child3Field (by decide)).trans (hc3Nd'.trans (by rw [hc3Nd, ← List.getElem?_map, hcsEq])),
        (hf item0Field (by decide)).trans hi0Nd',
        (hf item1Field (by decide)).trans hi1Nd',
        (hf item2Field (by decide)).trans hi2Nd'⟩
    refine ⟨hndRow3, ?_, ?_, ?_, ?_⟩
    · intro it hit
      rcases List.mem_append.mp hit with hL | hR
      · obtain ⟨h1, h2, h3⟩ := hmemNot3 it.addr (by simp [List.mem_map.mpr ⟨it, hL, rfl⟩])
        exact (hitsNd it (by rw [hits]; simp [hL])).congr (hagAll it.addr h1 h2 h3)
      · rcases List.mem_cons.mp hR with rfl | hR'
        · exact hprvSt2.congr (hag3 prv.addr hnePrvTgt)
        · obtain ⟨h1, h2, h3⟩ := hmemNot3 it.addr (by simp [List.mem_map.mpr ⟨it, hR', rfl⟩])
          exact (hitsNd it (by rw [hits]; simp [hR'])).congr (hagAll it.addr h1 h2 h3)
    · intro ch hch
      refine (hcsNd ch (by rw [hcs]; simp [hch])).congr (fun a ha => ?_)
      obtain ⟨h1, h2, h3⟩ := hmemNot3 a (by simp only [List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨ch, hch, ha⟩))
      exact hagAll a h1 h2 h3
    · intro ch hch
      have hmemCh : ch ∈ nd.children := by
        rw [hcs]; rcases List.mem_cons.mp hch with rfl | hch'
        · simp
        · simp [hch']
      refine (hcsNd ch hmemCh).congr (fun a ha => ?_)
      obtain ⟨h1, h2, h3⟩ := hmemNot3 a (by simp only [List.mem_append, List.mem_flatMap]; exact .inr ⟨ch, hch, ha⟩)
      exact hagAll a h1 h2 h3
    · exact hctxSt.congr_ctxAddrs (fun a ha => by
        obtain ⟨h1, h2, h3⟩ := hmemNot3 a (by simp [ha])
        exact hagAll a h1 h2 h3)
  have hfullCtxNewSt : fullCtxNew.NodesStored o3 leaf.addr :=
    NPath.NodesStored_comp_swap pR (ndStepOld.comp ctx) (ndStepNew.comp ctx) leaf.addr hfullCtxOldSt
      (fun a ha => by obtain ⟨h1, h2, h3⟩ := hmemNot3 a (by simp [ha]); exact hagAll a h1 h2 h3)
      (fun _ => rfl) hq2St
  have hleafRow3 : ∃ rL', o3.lookup leaf.addr = some rL' ∧
      rL' parentField = .ptr (fullCtxNew.parentOf leaf.addr) ∧
      rL' child0Field = .nil ∧ rL' child1Field = .nil ∧ rL' child2Field = .nil ∧ rL' child3Field = .nil ∧
      rL' item0Field = optPtr (leaf.items[0]?.map Item.addr) ∧
      rL' item1Field = optPtr (leaf.items[1]?.map Item.addr) ∧
      rL' item2Field = optPtr (leaf.items[2]?.map Item.addr) := by
    obtain ⟨h1, h2, h3⟩ := hmemNot3 leaf.addr (by simp)
    obtain ⟨rL', hlL', hf⟩ := hagAll leaf.addr h1 h2 h3 rL hlL
    have hparEq : fullCtxNew.parentOf leaf.addr = fullCtxOld.parentOf leaf.addr :=
      NPath.parentOf_comp_swap pR (ndStepNew.comp ctx) (ndStepOld.comp ctx) (fun _ => rfl) leaf.addr
    exact ⟨rL', hlL', (hf parentField (by decide)).trans (hpL.trans (congrArg Word.ptr hparEq.symm)),
      (hf child0Field (by decide)).trans hc0L, (hf child1Field (by decide)).trans hc1L,
      (hf child2Field (by decide)).trans hc2L, (hf child3Field (by decide)).trans hc3L,
      (hf item0Field (by decide)).trans hi0L, (hf item1Field (by decide)).trans hi1L, (hf item2Field (by decide)).trans hi2L⟩
  have hk3Eq : o3.keys = (fullCtxNew.ctxAddrs ++ [leaf.addr] ++ leafFront.map Item.addr ++ [].map Item.addr).toFinset := by
    rw [hk3, hk2, hkeys]; ext x; simp only [Finset.mem_erase, List.mem_toFinset]
    rw [hpermTree.mem_iff, List.mem_append, List.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ => h.resolve_right hne, fun h => ⟨fun e => htgtNotRem (e ▸ h), .inl h⟩⟩
  have hdllN3 : ∀ k ≤ H, DLLAt o3 (if k = 0 then fullCtxNew.leftLevel 0 ++ [leaf.addr] ++ fullCtxNew.rightLevel 0 else fullCtxNew.upperLevel k) := by
    intro k hk
    have hL : fullCtxNew.leftLevel k = fullCtxOld.leftLevel k := by
      simp only [fullCtxNew, fullCtxOld, NPath.leftLevel_comp, ndStepNew, ndStepOld, NPath.comp, NPath.leftLevel]
    have hR : fullCtxNew.rightLevel k = fullCtxOld.rightLevel k := by
      simp only [fullCtxNew, fullCtxOld, NPath.rightLevel_comp, ndStepNew, ndStepOld, NPath.comp, NPath.rightLevel]
    have hU : fullCtxNew.upperLevel k = fullCtxOld.upperLevel k :=
      NPath.upperLevel_comp_swap k pR (ndStepNew.comp ctx) (ndStepOld.comp ctx) rfl rfl rfl
    have hlevEq : tree.levelAt k = if k = 0 then fullCtxNew.leftLevel 0 ++ [leaf.addr] ++ fullCtxNew.rightLevel 0 else fullCtxNew.upperLevel k := by
      rw [← hfullPlug]
      by_cases hk0 : k = 0
      · subst hk0; rw [hL, hR, fullCtxOld.plug_levelAt_le leaf le_rfl]; rfl
      · simp only [hk0, ↓reduceIte]; rw [hU]; exact fullCtxOld.plug_levelAt_gt leaf (by omega)
    rw [← hlevEq]
    refine dllAt_of_lookup_eq_on (hdll2 _ (hdllN k hk)) (fun a ha => ?_)
    have haNode : a ∈ tree.allNodeAddrs := (tree.mem_allNodeAddrs_iff a).mpr ⟨k, hk, ha⟩
    have haNotIt : a ∉ (preI ++ [tgt] ++ sufI).map Item.addr := fun hm =>
      nodup_ne_of_mem_lr hndTree (by change a ∈ tree.inOrder.map Item.addr; rw [hinOrder]; exact hm) haNode rfl
    exact hlk3 a (fun e => haNotIt (e ▸ by simp))
      (fun p ps hp e => haNotIt (by simp [List.map_append, hp, e]))
      (fun s0 ss hs e => haNotIt (by simp [List.map_append, hs, e]))
  have hrootEqNew : fullCtxNew.rootOf leaf.addr = tree.rootAddr := by
    rw [← hfullPlug, fullCtxOld.plug_rootAddr leaf]
    simp only [fullCtxNew, fullCtxOld, NPath.rootOf_comp, ndStepNew, ndStepOld, NPath.comp, NPath.rootOf]
  have hndLeaf : (leaf.items.map Item.addr).Nodup := by
    have hsub : (leafFront.map Item.addr ++ [prv.addr]).Sublist
        ((pR.ctxAddrs ++ [leaf.addr] ++ leafFront.map Item.addr ++ ctx.ctxAddrs ++ lIts.map Item.addr ++ rIts.map Item.addr ++
          lCs.flatMap NTree.allAddrs ++ (cR :: rCs).flatMap NTree.allAddrs) ++ [nd.addr, prv.addr, tgt.addr]) := by
      refine List.Sublist.append ?_ (by simp)
      exact List.Sublist.trans (List.sublist_append_right _ _)
        (List.Sublist.trans (List.sublist_append_left _ _)
          (List.Sublist.trans (List.sublist_append_left _ _)
            (List.Sublist.trans (List.sublist_append_left _ _)
              (List.Sublist.trans (List.sublist_append_left _ _) (List.sublist_append_left _ _)))))
    rw [hleafSplit]; simpa [List.map_append] using hndDec.sublist hsub
  have hdy : BottomDeleteReady fullCtxNew leaf leafFront [] prv.addr (preI ++ sufI) o3 ⟨reg9', o3 ∪ frame⟩ frame :=
    ⟨rfl, hd3,
      by dsimp only [reg9', reg8', reg7', reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd; rw [hregRoot, hrootEqNew],
      by dsimp only [reg9', reg8', reg7', reg6', reg5', reg4', reg3, reg2, reg1]; eval_upd,
      by dsimp only [reg9']; eval_upd,
      by dsimp only [reg9', reg8', reg7', reg6', reg5', reg4']; eval_upd,
      by rw [hleafSplit]; simp, hndLeaf, hitems', hndRem, hsorted', hk3Eq,
      hfullCtxNewSt, hleafRow3,
      fun it hit => by
        rw [List.append_nil] at hit
        obtain ⟨h1, h2, h3⟩ := hmemNot3 it.addr (by simp [List.mem_map.mpr ⟨it, hit, rfl⟩])
        exact (hitsL it (by rw [hleafSplit]; simp [hit])).congr (hagAll it.addr h1 h2 h3),
      by simpa [List.map_append] using hdllI3, hdllN3⟩
  obtain ⟨u, huExec, huSz, huPost⟩ := removeFromLeafStep_exec hdy
  have hszPre : (⟨reg9', o3 ∪ frame⟩ : Store24).size ≤ (⟨reg, owned ∪ frame⟩ : Store24).size := by
    simp only [Store.size, rows_union_card hd3, rows_union_card hdisj, hk3, hk2]
    have := Finset.card_erase_le (s := owned.keys) (a := tgt.addr); omega
  refine ⟨fullCtxNew, leaf, u, ?_, huSz.trans hszPre, hcreditEq, huPost⟩
  have hfalse : (Step.seqList [
      .read rItem prevField reg6, .read reg6 parentField reg7,
      .read reg5 item0Field reg15, .read reg5 item1Field reg16,
      .ifEq rItem reg15 (.write reg5 item0Field reg6)
        (.ifEq rItem reg16 (.write reg5 item1Field reg6) (.write reg5 item2Field reg6)),
      .write reg6 parentField reg5, dllUnlinkFreeStep rItem reg19 reg20, .copy reg7 reg5]).exec ⟨reg3, owned ∪ frame⟩ =
      some ⟨reg9', o3 ∪ frame⟩ :=
    Step.exec_seq hstF1 (Step.exec_seq hstF2 (Step.exec_seq hstF3 (Step.exec_seq hstF4
      (Step.exec_seq hstRepl (Step.exec_seq hstRep (Step.exec_seq hstUnlink hstCp))))))
  exact Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq hst3
    (Step.exec_seq (Step.exec_ifEq_false h19Ne hfalse) huExec)))

/-- Unified execution theorem for `deletePreStep`: handles both leaf items and internal items! -/
theorem deletePreStep_exec {root phi : ℕ} {preI sufI : List Item} {tgt : Item}
    {owned frame : Rows} {s : Store24}
    (hmod : Tree24Model root (preI ++ [tgt] ++ sufI) phi owned)
    (hheap : s.heap = owned ∪ frame) (hdisj : owned.Disjoint frame)
    (hregRoot : s.reg rRoot = .ptr root) (hregItem : s.reg rItem = .ptr tgt.addr) :
    ∃ (H : ℕ) (ctx : NPath 0 H) (leaf : NTree 0) (u : Store24),
      deletePreStep.exec s = some u ∧ u.size ≤ s.size ∧
      ctx.credit + leaf.credit = phi ∧
      BottomDeletePost ctx leaf (preI ++ sufI) u frame := by
  obtain ⟨H, tree, hrootEq, hinOrder, hndTree, hsorted, hkeys, hnodes, hdllI, hdllN, hphiEq⟩ := hmod
  subst hrootEq; subst hphiEq
  have htgtIn : tgt ∈ tree.inOrder := by rw [hinOrder]; simp
  match tree.locateItem tgt htgtIn with
  | .bottom ctx leaf lIts rIts hplug hleaf =>
      obtain ⟨u, huExec, huSz, huPost⟩ := deletePreStep_leaf_exec hplug hleaf hinOrder hndTree hsorted
        hkeys hnodes (hinOrder ▸ hdllI) hdllN hheap hdisj hregRoot hregItem
      exact ⟨H, ctx, leaf, u, huExec, huSz, by rw [← ctx.plug_credit leaf, hplug], huPost⟩
  | .internal ctx nd lIts rIts lCs cL cR rCs hplug hits hcs hl hr =>
      obtain ⟨fullCtx, leaf, u, huExec, huSz, hcr, huPost⟩ := deletePreStep_internal_exec hplug hits hcs hl hr
        hinOrder hndTree hsorted hkeys hnodes (hinOrder ▸ hdllI) hdllN hheap hdisj hregRoot hregItem
      exact ⟨H, fullCtx, leaf, u, huExec, huSz, hcr, huPost⟩

/-- Main Paper Theorem 20 (Deletion): `deleteItemRoutine` executes with ZERO net allocations
(`peak = s.size`), real hardware `.release` of the deleted item and every fused/collapsed node,
ZERO leaked rows (emptying the tree returns `t.heap = frame`, `t.reg rRoot = .nil`), and
TRUE `O(1)` amortized work `work + C_pot_del * phi' ≤ C_pot_del * phi + C_del`! -/
theorem deleteItemRoutine_runs {root phi : ℕ} {preI sufI : List Item} {tgt : Item}
    {owned frame : Rows} {s : Store24}
    (hmod : Tree24Model root (preI ++ [tgt] ++ sufI) phi owned)
    (hheap : s.heap = owned ∪ frame) (hdisj : owned.Disjoint frame)
    (hregRoot : s.reg rRoot = .ptr root) (hregItem : s.reg rItem = .ptr tgt.addr) :
    ∃ t work,
      deleteItemRoutine.Runs s t work s.size ∧ t.size ≤ s.size ∧
      (preI ++ sufI = [] → t.heap = frame ∧ t.reg rRoot = .nil ∧ work ≤ C_del) ∧
      (preI ++ sufI ≠ [] → ∃ owned' root' phi',
        t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
        t.reg rRoot = .ptr root' ∧
        Tree24Model root' (preI ++ sufI) phi' owned' ∧
        work + C_pot_del * phi' ≤ C_pot_del * phi + C_del ∧
        t.size ≤ frame.keys.card + 2 * (preI.length + sufI.length)) := by
  obtain ⟨H, ctx, leaf, u, huExec, huSz, hcrEq, huPost⟩ :=
    deletePreStep_exec hmod hheap hdisj hregRoot hregItem
  have hpreRun := (deletePreStep.sound rGuard huExec).1
  rw [deletePreStep_allocs, Nat.add_zero] at hpreRun
  rcases huPost with ⟨hEmp, hhU, hrRU, hrNU, hr4U⟩ |
      ⟨owned', root', phi', hNe, hhU, hdU, hrRU, hrNU, hr4U, hmod', hphi'⟩ |
      ⟨ownedU, hinvU, hcrU⟩
  · -- Case 1: tree became empty (`preI ++ sufI = []`), zero leaked rows!
    have hloopDone : repairLoopRoutine.Runs u u 1 u.size :=
      whileNeq_done (by rw [hr4U, hrNU])
    have hfull := Routine.seq_runs rGuard hpreRun hloopDone
    refine ⟨u, deletePreStep.cost + 1 + 1, hfull.mono le_rfl (by simp only [max_le_iff]; omega), huSz,
      fun _ => ⟨hhU, hrRU, by simp only [C_del]; omega⟩, fun hne => (hne hEmp).elim⟩
  · -- Case 2: bottom leaf stayed non-empty, immediate valid `Tree24Model`!
    have hloopDone : repairLoopRoutine.Runs u u 1 u.size :=
      whileNeq_done (by rw [hr4U, hrNU])
    have hfull := Routine.seq_runs rGuard hpreRun hloopDone
    have hszBound : u.size ≤ frame.keys.card + 2 * (preI.length + sufI.length) := by
      have hle := hmod'.card_le; simp only [List.length_append] at hle
      simp only [Store.size, hhU, rows_union_card hdU]; omega
    refine ⟨u, deletePreStep.cost + 1 + 1, hfull.mono le_rfl (by simp only [max_le_iff]; omega), huSz,
      fun hEmp => (hNe hEmp).elim,
      fun _ => ⟨owned', root', phi', hhU, hdU, hrRU, hmod', ?_, hszBound⟩⟩
    have h1 : K_del * phi' ≤ K_del * (phi + 1) := Nat.mul_le_mul_left K_del (hcrEq ▸ hphi')
    have h2 : K_del * (phi + 1) = K_del * phi + K_del := by ring
    simp only [C_pot_del, C_del]; omega
  · -- Case 3: non-root leaf underflowed → run `repairLoopRoutine_runs`!
    obtain ⟨t, owned', root', phi', workR, hloopRun, htSz, hhT, hdT, hrRT, _, hmod', hworkR⟩ :=
      repairLoopRoutine_runs (underCredit ctx ()) rfl hinvU
    have hfull := Routine.seq_runs rGuard hpreRun hloopRun
    have hszBound : t.size ≤ frame.keys.card + 2 * (preI.length + sufI.length) := by
      have hle := hmod'.card_le; simp only [List.length_append] at hle
      simp only [Store.size, hhT, rows_union_card hdT]; omega
    refine ⟨t, deletePreStep.cost + 1 + workR, hfull.mono le_rfl (by simp only [max_le_iff]; omega),
      htSz.trans huSz,
      fun hEmp => (hinvU.hnonempty hEmp).elim,
      fun _ => ⟨owned', root', phi', hhT, hdT, hrRT, hmod', ?_, hszBound⟩⟩
    have h1 : K_del * underCredit ctx () ≤ K_del * phi := Nat.mul_le_mul_left K_del (hcrEq ▸ hcrU)
    have hK : K_del = repairStep.cost + 3 := rfl
    simp only [C_pot_del, C_del]; omega

end DCH.Unified.Merger.FingerTree24Mut
