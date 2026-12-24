module

public import DCH.Unified.Merger.FingerTree24SplitJoin.OpenLinks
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

theorem openLoad_exec {h H : ℕ} {parAddr : ℕ}
    {lIts rIts : List Item} {lCs rCs : List (NTree h)}
    {hlenL : lCs.length = lIts.length} {hlenR : rCs.length = rIts.length}
    {hlo : 1 ≤ lIts.length + rIts.length} {hhi : lIts.length + rIts.length ≤ 3}
    {outer : NPath (h + 1) H} {fL fR : NTree h} {mid : Item}
    {items : List Item} {owned frame : Rows} {s : Store24}
    (inv : OpenInv border (.up parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer) fL fR mid items owned s frame)
    (hreg8 : s.reg reg8 = .ptr parAddr) :
    let allCs := lCs ++ [fL, fR] ++ rCs
    let allIts := lIts ++ [mid] ++ rIts
    ∃ reg',
      loadInsertParStep.exec s = some ⟨reg', owned ∪ frame⟩ ∧
      reg' rRoot = s.reg rRoot ∧ reg' reg4 = s.reg reg4 ∧ reg' reg5 = s.reg reg5 ∧
      reg' reg6 = s.reg reg6 ∧ reg' reg7 = s.reg reg7 ∧ reg' reg8 = s.reg reg8 ∧
      reg' rNull = .nil ∧
      reg' reg10 = optPtr (allCs[0]?.map NTree.rootAddr) ∧
      reg' reg11 = optPtr (allCs[1]?.map NTree.rootAddr) ∧
      reg' reg12 = optPtr (allCs[2]?.map NTree.rootAddr) ∧
      reg' reg13 = optPtr (allCs[3]?.map NTree.rootAddr) ∧
      reg' reg14 = optPtr (allCs[4]?.map NTree.rootAddr) ∧
      reg' reg15 = optPtr (allIts[0]?.map Item.addr) ∧
      reg' reg16 = optPtr (allIts[1]?.map Item.addr) ∧
      reg' reg17 = optPtr (allIts[2]?.map Item.addr) ∧
      reg' reg18 = optPtr (allIts[3]?.map Item.addr) := by
  intro allCs allIts
  have hsEq : s = ⟨s.reg, owned ∪ frame⟩ := by cases s; cases inv.hheap; rfl
  obtain ⟨⟨row, hl, _, hc0, hc1, hc2, hc3, hi0, hi1, hi2⟩, _, _, _, _⟩ := inv.hctxNodes
  have hndAll : (outer.ctxAddrs ++ [parAddr] ++ lIts.map Item.addr ++ rIts.map Item.addr ++
      lCs.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++ fL.allAddrs ++ [mid.addr] ++ fR.allAddrs).Nodup := by
    have hp1 := NPath.ctxAddrs_split_perm (.up parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer) fL fR mid
    have hp2 := NPath.ctxAddrs_up_perm parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer
    have hp3 : (NPath.up parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer |>.splitAllAddrs fL fR mid).Perm
        (outer.ctxAddrs ++ [parAddr] ++ lIts.map Item.addr ++ rIts.map Item.addr ++
          lCs.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++ fL.allAddrs ++ [mid.addr] ++ fR.allAddrs) := by
      refine hp1.trans ?_
      have hsub := ((hp2.append_right fL.allAddrs).append_right [mid.addr]).append_right fR.allAddrs
      simpa [List.append_assoc] using hsub
    exact hp3.nodup_iff.mp inv.hnodup
  have hfLrootMem : fL.rootAddr ∈ fL.allAddrs :=
    List.mem_append_right _ ((fL.mem_allNodeAddrs_iff fL.rootAddr).mpr ⟨h, le_rfl, by rw [fL.levelAt_self]; simp⟩)
  have hfLneLc : ∀ c ∈ lCs, fL.rootAddr ≠ c.rootAddr := by
    intro c hc eq
    have hcMem : c.rootAddr ∈ lCs.flatMap NTree.allAddrs :=
      List.mem_flatMap.mpr ⟨c, hc, List.mem_append_right _ ((c.mem_allNodeAddrs_iff c.rootAddr).mpr ⟨h, le_rfl, by rw [c.levelAt_self]; simp⟩)⟩
    have h1 := List.nodup_append.mp hndAll
    have h2 := List.nodup_append.mp h1.1
    have h3 := List.nodup_append.mp h2.1
    exact h3.2.2 c.rootAddr (List.mem_append_left _ (List.mem_append_right _ hcMem)) fL.rootAddr hfLrootMem eq.symm
  let oldCs := lCs.map NTree.rootAddr ++ [fL.rootAddr] ++ rCs.map NTree.rootAddr
  let oldIts := lIts ++ rIts
  let rA1 := Function.update s.reg reg10 (optPtr oldCs[0]?)
  let rA2 := Function.update rA1 reg11 (optPtr oldCs[1]?)
  let rA3 := Function.update rA2 reg12 (optPtr oldCs[2]?)
  let rA4 := Function.update rA3 reg13 (optPtr oldCs[3]?)
  let rA5 := Function.update rA4 reg15 (optPtr (oldIts[0]?.map Item.addr))
  let rA6 := Function.update rA5 reg16 (optPtr (oldIts[1]?.map Item.addr))
  let rA  := Function.update rA6 reg17 (optPtr (oldIts[2]?.map Item.addr))
  have hread7 : (Step.seqList [
      .read reg8 child0Field reg10, .read reg8 child1Field reg11,
      .read reg8 child2Field reg12, .read reg8 child3Field reg13,
      .read reg8 item0Field reg15, .read reg8 item1Field reg16,
      .read reg8 item2Field reg17]).exec ⟨s.reg, owned ∪ frame⟩ = some ⟨rA, owned ∪ frame⟩ := by
    have hlk : (owned ∪ frame).lookup parAddr = some row := lookup_union_owned hl
    have hr1 : (Step.read reg8 child0Field reg10).exec ⟨s.reg, owned ∪ frame⟩ = some ⟨rA1, owned ∪ frame⟩ := by
      have h := Step.exec_read reg8 child0Field reg10 (s := ⟨s.reg, owned ∪ frame⟩) hreg8 hlk
      rw [Store.put, hc0] at h; exact h
    have hr2 : (Step.read reg8 child1Field reg11).exec ⟨rA1, owned ∪ frame⟩ = some ⟨rA2, owned ∪ frame⟩ := by
      have h := Step.exec_read reg8 child1Field reg11 (s := ⟨rA1, owned ∪ frame⟩)
        (by dsimp only [rA1]; rw [Function.update_of_ne (by decide)]; exact hreg8) hlk
      rw [Store.put, hc1] at h; exact h
    have hr3 : (Step.read reg8 child2Field reg12).exec ⟨rA2, owned ∪ frame⟩ = some ⟨rA3, owned ∪ frame⟩ := by
      have h := Step.exec_read reg8 child2Field reg12 (s := ⟨rA2, owned ∪ frame⟩)
        (by dsimp only [rA2, rA1]; repeat rw [Function.update_of_ne (by decide)]; exact hreg8) hlk
      rw [Store.put, hc2] at h; exact h
    have hr4 : (Step.read reg8 child3Field reg13).exec ⟨rA3, owned ∪ frame⟩ = some ⟨rA4, owned ∪ frame⟩ := by
      have h := Step.exec_read reg8 child3Field reg13 (s := ⟨rA3, owned ∪ frame⟩)
        (by dsimp only [rA3, rA2, rA1]; repeat rw [Function.update_of_ne (by decide)]; exact hreg8) hlk
      rw [Store.put, hc3] at h; exact h
    have hr5 : (Step.read reg8 item0Field reg15).exec ⟨rA4, owned ∪ frame⟩ = some ⟨rA5, owned ∪ frame⟩ := by
      have h := Step.exec_read reg8 item0Field reg15 (s := ⟨rA4, owned ∪ frame⟩)
        (by dsimp only [rA4, rA3, rA2, rA1]; repeat rw [Function.update_of_ne (by decide)]; exact hreg8) hlk
      rw [Store.put, hi0] at h; exact h
    have hr6 : (Step.read reg8 item1Field reg16).exec ⟨rA5, owned ∪ frame⟩ = some ⟨rA6, owned ∪ frame⟩ := by
      have h := Step.exec_read reg8 item1Field reg16 (s := ⟨rA5, owned ∪ frame⟩)
        (by dsimp only [rA5, rA4, rA3, rA2, rA1]; repeat rw [Function.update_of_ne (by decide)]; exact hreg8) hlk
      rw [Store.put, hi1] at h; exact h
    have hr7 : (Step.read reg8 item2Field reg17).exec ⟨rA6, owned ∪ frame⟩ = some ⟨rA, owned ∪ frame⟩ := by
      have h := Step.exec_read reg8 item2Field reg17 (s := ⟨rA6, owned ∪ frame⟩)
        (by dsimp only [rA6, rA5, rA4, rA3, rA2, rA1]; repeat rw [Function.update_of_ne (by decide)]; exact hreg8) hlk
      rw [Store.put, hi2] at h; exact h
    exact Step.exec_seq hr1 (Step.exec_seq hr2 (Step.exec_seq hr3 (Step.exec_seq hr4 (Step.exec_seq hr5 (Step.exec_seq hr6 hr7)))))
  have hsplitLoad : ∀ (tail : Step R 10) (reg' : Fin R → Word),
      tail.exec ⟨rA, owned ∪ frame⟩ = some ⟨reg', owned ∪ frame⟩ →
      (Step.seqList [
        .read reg8 child0Field reg10, .read reg8 child1Field reg11,
        .read reg8 child2Field reg12, .read reg8 child3Field reg13,
        .read reg8 item0Field reg15, .read reg8 item1Field reg16,
        .read reg8 item2Field reg17, tail]).exec s = some ⟨reg', owned ∪ frame⟩ := by
    intro tail reg' htail
    rw [hsEq]
    have hr := hread7
    simp only [Step.seqList, Step.exec, Option.bind_eq_some_iff] at hr ⊢
    rcases hr with ⟨s1, h1, s2, h2, s3, h3, s4, h4, s5, h5, s6, h6, h7⟩
    exact ⟨s1, h1, s2, h2, s3, h3, s4, h4, s5, h5, s6, h6, ⟨rA, owned ∪ frame⟩, h7, htail⟩
  have hbase : ∀ (r : Fin R), r ≠ reg10 → r ≠ reg11 → r ≠ reg12 → r ≠ reg13 → r ≠ reg15 → r ≠ reg16 → r ≠ reg17 →
      rA r = s.reg r := by
    intro r h10 h11 h12 h13 h15 h16 h17
    dsimp only [rA, rA6, rA5, rA4, rA3, rA2, rA1]
    rw [Function.update_of_ne h17, Function.update_of_ne h16, Function.update_of_ne h15,
      Function.update_of_ne h13, Function.update_of_ne h12, Function.update_of_ne h11, Function.update_of_ne h10]
  have hrA5 : rA reg5 = .ptr fL.rootAddr := by rw [hbase reg5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact inv.hregL
  have hrA6 : rA reg6 = .ptr mid.addr := by rw [hbase reg6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact inv.hregMid
  have hrA7 : rA reg7 = .ptr fR.rootAddr := by rw [hbase reg7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact inv.hregR
  have hrA10 : rA reg10 = optPtr oldCs[0]? := by dsimp only [rA, rA6, rA5, rA4, rA3, rA2, rA1]; eval_upd
  have hrA11 : rA reg11 = optPtr oldCs[1]? := by dsimp only [rA, rA6, rA5, rA4, rA3, rA2, rA1]; eval_upd
  have hrA12 : rA reg12 = optPtr oldCs[2]? := by dsimp only [rA, rA6, rA5, rA4, rA3, rA2, rA1]; eval_upd
  have hrA13 : rA reg13 = optPtr oldCs[3]? := by dsimp only [rA, rA6, rA5, rA4, rA3, rA2, rA1]; eval_upd
  have hrA15 : rA reg15 = optPtr (oldIts[0]?.map Item.addr) := by dsimp only [rA, rA6, rA5, rA4, rA3, rA2, rA1]; eval_upd
  have hrA16 : rA reg16 = optPtr (oldIts[1]?.map Item.addr) := by dsimp only [rA, rA6, rA5, rA4, rA3, rA2, rA1]; eval_upd
  have hrA17 : rA reg17 = optPtr (oldIts[2]?.map Item.addr) := by dsimp only [rA, rA6, rA5, rA4, rA3, rA2, rA1]; eval_upd
  cases lCs with
  | nil =>
      cases lIts with
      | cons _ _ => simp at hlenL
      | nil =>
          have hEq0 : rA reg5 = rA reg10 := by simp [hrA5, hrA10, oldCs, optPtr]
          let reg' := Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update (Function.update (Function.update rA
              reg14 (rA reg13)) reg13 (rA reg12)) reg12 (rA reg11)) reg11 (rA reg7))
              reg18 (rA reg17)) reg17 (rA reg16)) reg16 (rA reg15)) reg15 (rA reg6)
          refine ⟨reg', hsplitLoad _ reg' ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · apply Step.exec_ifEq_true hEq0
            simp [Step.seqList, Step.exec, Store.put, reg',
              Function.update_of_ne (by decide : reg12 ≠ reg14),
              Function.update_of_ne (by decide : reg11 ≠ reg13), Function.update_of_ne (by decide : reg11 ≠ reg14),
              Function.update_of_ne (by decide : reg7 ≠ reg12), Function.update_of_ne (by decide : reg7 ≠ reg13), Function.update_of_ne (by decide : reg7 ≠ reg14),
              Function.update_of_ne (by decide : reg17 ≠ reg11), Function.update_of_ne (by decide : reg17 ≠ reg12), Function.update_of_ne (by decide : reg17 ≠ reg13), Function.update_of_ne (by decide : reg17 ≠ reg14),
              Function.update_of_ne (by decide : reg16 ≠ reg18), Function.update_of_ne (by decide : reg16 ≠ reg11), Function.update_of_ne (by decide : reg16 ≠ reg12), Function.update_of_ne (by decide : reg16 ≠ reg13), Function.update_of_ne (by decide : reg16 ≠ reg14),
              Function.update_of_ne (by decide : reg15 ≠ reg17), Function.update_of_ne (by decide : reg15 ≠ reg18), Function.update_of_ne (by decide : reg15 ≠ reg11), Function.update_of_ne (by decide : reg15 ≠ reg12), Function.update_of_ne (by decide : reg15 ≠ reg13), Function.update_of_ne (by decide : reg15 ≠ reg14),
              Function.update_of_ne (by decide : reg6 ≠ reg16), Function.update_of_ne (by decide : reg6 ≠ reg17), Function.update_of_ne (by decide : reg6 ≠ reg18), Function.update_of_ne (by decide : reg6 ≠ reg11), Function.update_of_ne (by decide : reg6 ≠ reg12), Function.update_of_ne (by decide : reg6 ≠ reg13), Function.update_of_ne (by decide : reg6 ≠ reg14)]
          · dsimp only [reg']; eval_upd; exact hbase rRoot (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · dsimp only [reg']; eval_upd; exact hbase reg4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · dsimp only [reg']; eval_upd; exact hbase reg5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · dsimp only [reg']; eval_upd; exact hbase reg6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · dsimp only [reg']; eval_upd; exact hbase reg7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · dsimp only [reg']; eval_upd; exact hbase reg8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          · dsimp only [reg']; eval_upd; rw [hbase rNull (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact inv.hregNull
          · dsimp only [reg']; eval_upd; simp [hrA10, oldCs, allCs, optPtr]
          · dsimp only [reg']; eval_upd; simp [hrA7, allCs, optPtr]
          · dsimp only [reg']; eval_upd; simp [hrA11, oldCs, allCs, List.getElem?_map]
          · dsimp only [reg']; eval_upd; simp [hrA12, oldCs, allCs, List.getElem?_map]
          · dsimp only [reg']; eval_upd; simp [hrA13, oldCs, allCs, List.getElem?_map]
          · dsimp only [reg']; eval_upd; simp [hrA6, allIts, optPtr]
          · dsimp only [reg']; eval_upd; simp [hrA15, oldIts, allIts]
          · dsimp only [reg']; eval_upd; simp [hrA16, oldIts, allIts]
          · dsimp only [reg']; eval_upd; simp [hrA17, oldIts, allIts]
  | cons c0 lCs1 =>
      cases lIts with
      | nil => simp at hlenL
      | cons i0 lIts1 =>
          have hne0 : rA reg5 ≠ rA reg10 := by
            rw [hrA5, hrA10]; simp only [oldCs, List.map_cons, List.cons_append, List.getElem?_cons_zero, optPtr]
            exact fun h => hfLneLc c0 (by simp) (Word.ptr.inj h)
          cases lCs1 with
          | nil =>
              cases lIts1 with
              | cons _ _ => simp at hlenL
              | nil =>
                  have hEq1 : rA reg5 = rA reg11 := by simp [hrA5, hrA11, oldCs, optPtr]
                  let reg' := Function.update (Function.update (Function.update
                    (Function.update (Function.update (Function.update rA
                      reg14 (rA reg13)) reg13 (rA reg12)) reg12 (rA reg7))
                      reg18 (rA reg17)) reg17 (rA reg16)) reg16 (rA reg6)
                  refine ⟨reg', hsplitLoad _ reg' ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · apply Step.exec_ifEq_false hne0
                    apply Step.exec_ifEq_true hEq1
                    simp [Step.seqList, Step.exec, Store.put, reg',
                      Function.update_of_ne (by decide : reg12 ≠ reg14),
                      Function.update_of_ne (by decide : reg7 ≠ reg13), Function.update_of_ne (by decide : reg7 ≠ reg14),
                      Function.update_of_ne (by decide : reg17 ≠ reg12), Function.update_of_ne (by decide : reg17 ≠ reg13), Function.update_of_ne (by decide : reg17 ≠ reg14),
                      Function.update_of_ne (by decide : reg16 ≠ reg18), Function.update_of_ne (by decide : reg16 ≠ reg12), Function.update_of_ne (by decide : reg16 ≠ reg13), Function.update_of_ne (by decide : reg16 ≠ reg14),
                      Function.update_of_ne (by decide : reg6 ≠ reg17), Function.update_of_ne (by decide : reg6 ≠ reg18), Function.update_of_ne (by decide : reg6 ≠ reg12), Function.update_of_ne (by decide : reg6 ≠ reg13), Function.update_of_ne (by decide : reg6 ≠ reg14)]
                  · dsimp only [reg']; eval_upd; exact hbase rRoot (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  · dsimp only [reg']; eval_upd; exact hbase reg4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  · dsimp only [reg']; eval_upd; exact hbase reg5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  · dsimp only [reg']; eval_upd; exact hbase reg6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  · dsimp only [reg']; eval_upd; exact hbase reg7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  · dsimp only [reg']; eval_upd; exact hbase reg8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  · dsimp only [reg']; eval_upd; rw [hbase rNull (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact inv.hregNull
                  · dsimp only [reg']; eval_upd; simp [hrA10, oldCs, allCs, optPtr]
                  · dsimp only [reg']; eval_upd; simp [hrA11, oldCs, allCs, optPtr]
                  · dsimp only [reg']; eval_upd; simp [hrA7, allCs, optPtr]
                  · dsimp only [reg']; eval_upd; simp [hrA12, oldCs, allCs, List.getElem?_map]
                  · dsimp only [reg']; eval_upd; simp [hrA13, oldCs, allCs, List.getElem?_map]
                  · dsimp only [reg']; eval_upd; simp [hrA15, oldIts, allIts, optPtr]
                  · dsimp only [reg']; eval_upd; simp [hrA6, allIts, optPtr]
                  · dsimp only [reg']; eval_upd; simp [hrA16, oldIts, allIts]
                  · dsimp only [reg']; eval_upd; simp [hrA17, oldIts, allIts]
          | cons c1 lCs2 =>
              cases lIts1 with
              | nil => simp at hlenL
              | cons i1 lIts2 =>
                  have hne1 : rA reg5 ≠ rA reg11 := by
                    rw [hrA5, hrA11]; simp only [oldCs, List.map_cons, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, optPtr]
                    exact fun h => hfLneLc c1 (by simp) (Word.ptr.inj h)
                  cases lCs2 with
                  | nil =>
                      cases lIts2 with
                      | cons _ _ => simp at hlenL
                      | nil =>
                          have hEq2 : rA reg5 = rA reg12 := by simp [hrA5, hrA12, oldCs, optPtr]
                          let reg' := Function.update (Function.update
                            (Function.update (Function.update rA
                              reg14 (rA reg13)) reg13 (rA reg7))
                              reg18 (rA reg17)) reg17 (rA reg6)
                          refine ⟨reg', hsplitLoad _ reg' ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                          · apply Step.exec_ifEq_false hne0
                            apply Step.exec_ifEq_false hne1
                            apply Step.exec_ifEq_true hEq2
                            simp [Step.seqList, Step.exec, Store.put, reg',
                              Function.update_of_ne (by decide : reg7 ≠ reg14),
                              Function.update_of_ne (by decide : reg17 ≠ reg13), Function.update_of_ne (by decide : reg17 ≠ reg14),
                              Function.update_of_ne (by decide : reg6 ≠ reg18), Function.update_of_ne (by decide : reg6 ≠ reg13), Function.update_of_ne (by decide : reg6 ≠ reg14)]
                          · dsimp only [reg']; eval_upd; exact hbase rRoot (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          · dsimp only [reg']; eval_upd; exact hbase reg4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          · dsimp only [reg']; eval_upd; exact hbase reg5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          · dsimp only [reg']; eval_upd; exact hbase reg6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          · dsimp only [reg']; eval_upd; exact hbase reg7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          · dsimp only [reg']; eval_upd; exact hbase reg8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                          · dsimp only [reg']; eval_upd; rw [hbase rNull (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact inv.hregNull
                          · dsimp only [reg']; eval_upd; simp [hrA10, oldCs, allCs, optPtr]
                          · dsimp only [reg']; eval_upd; simp [hrA11, oldCs, allCs, optPtr]
                          · dsimp only [reg']; eval_upd; simp [hrA12, oldCs, allCs, optPtr]
                          · dsimp only [reg']; eval_upd; simp [hrA7, allCs, optPtr]
                          · dsimp only [reg']; eval_upd; simp [hrA13, oldCs, allCs, List.getElem?_map]
                          · dsimp only [reg']; eval_upd; simp [hrA15, oldIts, allIts, optPtr]
                          · dsimp only [reg']; eval_upd; simp [hrA16, oldIts, allIts, optPtr]
                          · dsimp only [reg']; eval_upd; simp [hrA6, allIts, optPtr]
                          · dsimp only [reg']; eval_upd; simp [hrA17, oldIts, allIts]
                  | cons c2 lCs3 =>
                      cases lIts2 with
                      | nil => simp at hlenL
                      | cons i2 lIts3 =>
                          cases lCs3 with
                          | cons _ _ => simp at hlenL hhi; omega
                          | nil =>
                              cases lIts3 with
                              | cons _ _ => simp at hlenL
                              | nil =>
                                  cases rCs with
                                  | cons _ _ => simp only [List.length_cons] at hlenR hhi; omega
                                  | nil =>
                                      cases rIts with
                                      | cons _ _ => simp at hlenR
                                      | nil =>
                                          have hne2 : rA reg5 ≠ rA reg12 := by
                                            rw [hrA5, hrA12]; simp only [oldCs, List.map_cons, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, optPtr]
                                            exact fun h => hfLneLc c2 (by simp) (Word.ptr.inj h)
                                          let reg' := Function.update (Function.update rA reg14 (rA reg7)) reg18 (rA reg6)
                                          refine ⟨reg', hsplitLoad _ reg' ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                                          · apply Step.exec_ifEq_false hne0
                                            apply Step.exec_ifEq_false hne1
                                            apply Step.exec_ifEq_false hne2
                                            simp [Step.seqList, Step.exec, Store.put, reg',
                                              Function.update_of_ne (by decide : reg6 ≠ reg14)]
                                          · dsimp only [reg']; eval_upd; exact hbase rRoot (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                          · dsimp only [reg']; eval_upd; exact hbase reg4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                          · dsimp only [reg']; eval_upd; exact hbase reg5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                          · dsimp only [reg']; eval_upd; exact hbase reg6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                          · dsimp only [reg']; eval_upd; exact hbase reg7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                          · dsimp only [reg']; eval_upd; exact hbase reg8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                                          · dsimp only [reg']; eval_upd; rw [hbase rNull (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact inv.hregNull
                                          · dsimp only [reg']; eval_upd; simp [hrA10, oldCs, allCs, optPtr]
                                          · dsimp only [reg']; eval_upd; simp [hrA11, oldCs, allCs, optPtr]
                                          · dsimp only [reg']; eval_upd; simp [hrA12, oldCs, allCs, optPtr]
                                          · dsimp only [reg']; eval_upd; simp [hrA13, oldCs, allCs, optPtr]
                                          · dsimp only [reg']; eval_upd; simp [hrA7, allCs, optPtr]
                                          · dsimp only [reg']; eval_upd; simp [hrA15, oldIts, allIts, optPtr]
                                          · dsimp only [reg']; eval_upd; simp [hrA16, oldIts, allIts, optPtr]
                                          · dsimp only [reg']; eval_upd; simp [hrA17, oldIts, allIts, optPtr]
                                          · dsimp only [reg']; eval_upd; simp [hrA6, allIts, optPtr]
