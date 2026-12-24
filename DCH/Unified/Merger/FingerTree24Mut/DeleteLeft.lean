module

public import DCH.Unified.Merger.FingerTree24Mut.DeleteRight
import Mathlib.Tactic

/-! Left-sibling borrow/fuse steps (with real hardware `.release`) for mutable `(2,4)`-finger-tree deletion. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24Mut

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open DCH.Unified.Merger.FingerTree24
open scoped Classical

local macro "eval_upd" : tactic =>
  `(tactic| repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (by decide)]))

/-- Borrow from left sibling (`reg6`, which has ≥ 2 items): pop `(sLast, cLast)` from `sib`,
pull `sep` (`reg7`) down into `u` (`reg4`) with `[cLast, uChild]`, replace `sep` in `par`
(`reg5`) with `sLast`, and terminate (`reg4 := nil`). Handles both `h = 0` and `h > 0`. -/
def borrowLeftStep : Step R 10 :=
  Step.seqList [
    .read reg6 item2Field reg20,
    .ifEq reg20 rNull
      (Step.seqList [
        .copy reg19 reg8,
        .read reg6 child2Field reg9,
        .write reg6 item1Field rNull,
        .write reg6 child2Field rNull
      ])
      (Step.seqList [
        .copy reg20 reg8,
        .read reg6 child3Field reg9,
        .write reg6 item2Field rNull,
        .write reg6 child3Field rNull
      ]),
    .read reg4 child0Field reg18,
    .write reg4 child0Field reg9,
    .write reg4 child1Field reg18,
    .write reg4 item0Field reg7,
    .write reg7 parentField reg4,
    .ifEq reg9 rNull .skip (.write reg9 parentField reg4),
    .ifEq reg4 reg11
      (.write reg5 item0Field reg8)
      (.ifEq reg4 reg12
        (.write reg5 item1Field reg8)
        (.write reg5 item2Field reg8)),
    .write reg8 parentField reg5,
    .clear reg4
  ]

/-- Fuse underflowing `u` (`reg4`) into 1-item left sibling `sib` (`reg6`): append `(sep, uChild)`
to `sib`, unlink and physically `.free` `u` (real hardware `.release`), compact `par` (`reg5`),
and continue upward iff `par` now has 0 items (`par.item0 == rNull`). -/
def fuseLeftStep : Step R 10 :=
  Step.seqList [
    .read reg4 child0Field reg18,
    .write reg6 item1Field reg7,
    .write reg6 child2Field reg18,
    .write reg7 parentField reg6,
    .ifEq reg18 rNull .skip (.write reg18 parentField reg6),
    dllUnlinkFreeStep reg4 reg19 reg20,
    .ifEq reg4 reg11
      (writeNodeFieldsStep reg5 reg10 reg12 reg13 rNull reg16 reg17 rNull)
      (.ifEq reg4 reg12
        (writeNodeFieldsStep reg5 reg10 reg11 reg13 rNull reg15 reg17 rNull)
        (writeNodeFieldsStep reg5 reg10 reg11 reg12 rNull reg15 reg16 rNull)),
    .read reg5 item0Field reg19,
    .ifEq reg19 rNull (.copy reg5 reg4) (.clear reg4)
  ]

/-- Height-polymorphic helper: replaces `sep` with `sLast` (`reg8`) in `par` (`reg5`) at
position `lIts'.length ∈ {0, 1, 2}` for `borrowLeftStep`. -/
theorem writeParItemSlot_exec {h : ℕ} {parAddr uAddr : ℕ}
    {lIts' rIts : List Item} {sep sLast : Item} {lCs' rCs : List (NTree h)} {sib : NTree h}
    {owned frame : Rows} {reg : Fin R → Word} {rPar : Record}
    (hlenL : lCs'.length = lIts'.length)
    (hhi : (lIts' ++ [sep]).length + rIts.length ≤ 3)
    (hndCs : (lCs'.map NTree.rootAddr ++ [sib.rootAddr, uAddr] ++ rCs.map NTree.rootAddr).Nodup)
    (hdisj : owned.Disjoint frame)
    (hlPar : owned.lookup parAddr = some rPar)
    (hi0 : rPar item0Field = optPtr ((lIts' ++ [sep] ++ rIts)[0]?.map Item.addr))
    (hi1 : rPar item1Field = optPtr ((lIts' ++ [sep] ++ rIts)[1]?.map Item.addr))
    (hi2 : rPar item2Field = optPtr ((lIts' ++ [sep] ++ rIts)[2]?.map Item.addr))
    (hreg4 : reg reg4 = .ptr uAddr)
    (hreg5 : reg reg5 = .ptr parAddr)
    (hreg8 : reg reg8 = .ptr sLast.addr)
    (hreg11 : reg reg11 = optPtr (lCs'.map NTree.rootAddr ++ [sib.rootAddr, uAddr] ++ rCs.map NTree.rootAddr)[1]?)
    (hreg12 : reg reg12 = optPtr (lCs'.map NTree.rootAddr ++ [sib.rootAddr, uAddr] ++ rCs.map NTree.rootAddr)[2]?) :
    ∃ rPar' : Record,
      (Step.ifEq reg4 reg11 (.write reg5 item0Field reg8)
        (.ifEq reg4 reg12 (.write reg5 item1Field reg8) (.write reg5 item2Field reg8))).exec
        ⟨reg, owned ∪ frame⟩ = some ⟨reg, owned.insert parAddr rPar' ∪ frame⟩ ∧
      (owned.insert parAddr rPar').Disjoint frame ∧
      (owned.insert parAddr rPar').keys = owned.keys ∧
      rPar' parentField = rPar parentField ∧
      rPar' child0Field = rPar child0Field ∧
      rPar' child1Field = rPar child1Field ∧
      rPar' child2Field = rPar child2Field ∧
      rPar' child3Field = rPar child3Field ∧
      rPar' item0Field = optPtr ((lIts' ++ [sLast] ++ rIts)[0]?.map Item.addr) ∧
      rPar' item1Field = optPtr ((lIts' ++ [sLast] ++ rIts)[1]?.map Item.addr) ∧
      rPar' item2Field = optPtr ((lIts' ++ [sLast] ++ rIts)[2]?.map Item.addr) ∧
      (∀ L, DLLAt owned L → DLLAt (owned.insert parAddr rPar') L) ∧
      (∀ b, b ≠ parAddr → AgreeStruct owned (owned.insert parAddr rPar') b) := by
  have hparNotF : parAddr ∉ frame := fun hf => hdisj parAddr (Finmap.mem_of_lookup_eq_some hlPar) hf
  cases hlC : lCs' with
  | nil =>
      have hlI : lIts' = [] := List.eq_nil_of_length_eq_zero (by rw [hlC] at hlenL; simpa using hlenL.symm)
      subst hlI
      have hEq11 : reg reg4 = reg reg11 := by rw [hreg4, hreg11, hlC]; simp [optPtr]
      let rPar' := Function.update rPar item0Field (.ptr sLast.addr)
      refine ⟨rPar', Step.exec_ifEq_true hEq11 (by
          have h := exec_write_owned (b := reg5) (f := item0Field) (v := reg8) hreg5 hlPar hdisj
          rw [hreg8] at h; exact h),
        rows_disjoint_insert_left hdisj hparNotF, keys_insert_of_lookup hlPar,
        by dsimp only [rPar']; eval_upd, by dsimp only [rPar']; eval_upd, by dsimp only [rPar']; eval_upd,
        by dsimp only [rPar']; eval_upd, by dsimp only [rPar']; eval_upd,
        by dsimp only [rPar']; eval_upd; rfl,
        by dsimp only [rPar']; eval_upd; simpa using hi1,
        by dsimp only [rPar']; eval_upd; simpa using hi2,
        fun L hL => hL.congr_insert_struct hlPar (by decide), fun _ hb => agreeStruct_insert_ne hb⟩
  | cons lc0 lCs1 =>
      cases hlI : lIts' with
      | nil => rw [hlC, hlI] at hlenL; simp at hlenL
      | cons li0 lIts1 =>
      have hne11 : reg reg4 ≠ reg reg11 := by
        rw [hreg4, hreg11, hlC]
        cases lCs1 with
        | nil =>
            simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, optPtr]
            simp only [hlC, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hndCs
            exact fun e => hndCs.2.1 (.inl (Word.ptr.inj e).symm)
        | cons lc1 lCs2 =>
            simp only [List.map_cons, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, optPtr]
            simp only [hlC, List.map_cons, List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons] at hndCs
            exact fun e => hndCs.2.1 (.inl (.inr (.inr (.inl (Word.ptr.inj e).symm))))
      cases hlC1 : lCs1 with
      | nil =>
          have hlI1 : lIts1 = [] := by rw [hlC, hlC1, hlI] at hlenL; simpa using hlenL.symm
          subst hlI1
          have hEq12 : reg reg4 = reg reg12 := by rw [hreg4, hreg12, hlC, hlC1]; simp [optPtr]
          let rPar' := Function.update rPar item1Field (.ptr sLast.addr)
          refine ⟨rPar', Step.exec_ifEq_false hne11 (Step.exec_ifEq_true hEq12 (by
              have h := exec_write_owned (b := reg5) (f := item1Field) (v := reg8) hreg5 hlPar hdisj
              rw [hreg8] at h; exact h)),
            rows_disjoint_insert_left hdisj hparNotF, keys_insert_of_lookup hlPar,
            by dsimp only [rPar']; eval_upd, by dsimp only [rPar']; eval_upd, by dsimp only [rPar']; eval_upd,
            by dsimp only [rPar']; eval_upd, by dsimp only [rPar']; eval_upd,
            by dsimp only [rPar']; eval_upd; simpa [hlI] using hi0,
            by dsimp only [rPar']; eval_upd; simp [optPtr],
            by dsimp only [rPar']; eval_upd; simpa [hlI] using hi2,
            fun L hL => hL.congr_insert_struct hlPar (by decide), fun _ hb => agreeStruct_insert_ne hb⟩
      | cons lc1 lCs2 =>
          cases hlC2 : lCs2 with
          | cons _ _ => rw [hlC, hlC1, hlC2] at hlenL; simp at hhi hlenL; omega
          | nil =>
              cases hlI1 : lIts1 with
              | nil => rw [hlC, hlC1, hlC2, hlI, hlI1] at hlenL; simp at hlenL
              | cons li1 lIts2 =>
                  have hlI2 : lIts2 = [] := by rw [hlC, hlC1, hlC2, hlI, hlI1] at hlenL; simpa using hlenL.symm
                  subst hlI2
                  have hne12 : reg reg4 ≠ reg reg12 := by
                    rw [hreg4, hreg12, hlC, hlC1, hlC2]
                    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, optPtr]
                    simp only [hlC, hlC1, hlC2, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hndCs
                    exact fun e => hndCs.2.2.1 (.inl (Word.ptr.inj e).symm)
                  let rPar' := Function.update rPar item2Field (.ptr sLast.addr)
                  refine ⟨rPar', Step.exec_ifEq_false hne11 (Step.exec_ifEq_false hne12 (by
                      have h := exec_write_owned (b := reg5) (f := item2Field) (v := reg8) hreg5 hlPar hdisj
                      rw [hreg8] at h; exact h)),
                    rows_disjoint_insert_left hdisj hparNotF, keys_insert_of_lookup hlPar,
                    by dsimp only [rPar']; eval_upd, by dsimp only [rPar']; eval_upd, by dsimp only [rPar']; eval_upd,
                    by dsimp only [rPar']; eval_upd, by dsimp only [rPar']; eval_upd,
                    by dsimp only [rPar']; eval_upd; simpa [hlI, hlI1] using hi0,
                    by dsimp only [rPar']; eval_upd; simpa [hlI, hlI1] using hi1,
                    by dsimp only [rPar']; eval_upd; simp [optPtr],
                    fun L hL => hL.congr_insert_struct hlPar (by decide), fun _ hb => agreeStruct_insert_ne hb⟩

/-- Height-polymorphic helper: compacts `par` (`reg5`) after `fuseLeftStep` removes `(sep, u)`
at position `lCs'.length ∈ {0, 1, 2}`. -/
theorem compactParLeft_exec {h : ℕ} {parAddr uAddr : ℕ}
    {lIts' rIts : List Item} {sep : Item} {lCs' rCs : List (NTree h)} {sib : NTree h}
    {owned frame : Rows} {reg : Fin R → Word} {rPar : Record}
    (hlenL : lCs'.length = lIts'.length)
    (hlenR : rCs.length = rIts.length)
    (hhi : (lIts' ++ [sep]).length + rIts.length ≤ 3)
    (hndCs : (lCs'.map NTree.rootAddr ++ [sib.rootAddr, uAddr] ++ rCs.map NTree.rootAddr).Nodup)
    (hdisj : owned.Disjoint frame)
    (hlPar : owned.lookup parAddr = some rPar)
    (hregNull : reg rNull = .nil)
    (hreg4 : reg reg4 = .ptr uAddr)
    (hreg5 : reg reg5 = .ptr parAddr)
    (hreg10 : reg reg10 = optPtr (lCs'.map NTree.rootAddr ++ [sib.rootAddr, uAddr] ++ rCs.map NTree.rootAddr)[0]?)
    (hreg11 : reg reg11 = optPtr (lCs'.map NTree.rootAddr ++ [sib.rootAddr, uAddr] ++ rCs.map NTree.rootAddr)[1]?)
    (hreg12 : reg reg12 = optPtr (lCs'.map NTree.rootAddr ++ [sib.rootAddr, uAddr] ++ rCs.map NTree.rootAddr)[2]?)
    (hreg13 : reg reg13 = optPtr (lCs'.map NTree.rootAddr ++ [sib.rootAddr, uAddr] ++ rCs.map NTree.rootAddr)[3]?)
    (hreg15 : reg reg15 = optPtr ((lIts' ++ [sep] ++ rIts)[0]?.map Item.addr))
    (hreg16 : reg reg16 = optPtr ((lIts' ++ [sep] ++ rIts)[1]?.map Item.addr))
    (hreg17 : reg reg17 = optPtr ((lIts' ++ [sep] ++ rIts)[2]?.map Item.addr)) :
    ∃ rPar' : Record,
      (Step.ifEq reg4 reg11
        (writeNodeFieldsStep reg5 reg10 reg12 reg13 rNull reg16 reg17 rNull)
        (.ifEq reg4 reg12
          (writeNodeFieldsStep reg5 reg10 reg11 reg13 rNull reg15 reg17 rNull)
          (writeNodeFieldsStep reg5 reg10 reg11 reg12 rNull reg15 reg16 rNull))).exec
        ⟨reg, owned ∪ frame⟩ = some ⟨reg, owned.insert parAddr rPar' ∪ frame⟩ ∧
      (owned.insert parAddr rPar').Disjoint frame ∧
      (owned.insert parAddr rPar').keys = owned.keys ∧
      rPar' parentField = rPar parentField ∧
      rPar' child0Field = optPtr ((lCs' ++ [sib] ++ rCs)[0]?.map NTree.rootAddr) ∧
      rPar' child1Field = optPtr ((lCs' ++ [sib] ++ rCs)[1]?.map NTree.rootAddr) ∧
      rPar' child2Field = optPtr ((lCs' ++ [sib] ++ rCs)[2]?.map NTree.rootAddr) ∧
      rPar' child3Field = optPtr ((lCs' ++ [sib] ++ rCs)[3]?.map NTree.rootAddr) ∧
      rPar' item0Field = optPtr ((lIts' ++ rIts)[0]?.map Item.addr) ∧
      rPar' item1Field = optPtr ((lIts' ++ rIts)[1]?.map Item.addr) ∧
      rPar' item2Field = optPtr ((lIts' ++ rIts)[2]?.map Item.addr) ∧
      (∀ L, DLLAt owned L → DLLAt (owned.insert parAddr rPar') L) ∧
      (∀ b, b ≠ parAddr → AgreeStruct owned (owned.insert parAddr rPar') b) := by
  cases hlC : lCs' with
  | nil =>
      have hlI : lIts' = [] := List.eq_nil_of_length_eq_zero (by rw [hlC] at hlenL; simpa using hlenL.symm)
      subst hlI
      have hrLe : rIts.length ≤ 2 := by simp at hhi; omega
      have hrcLe : rCs.length ≤ 2 := by omega
      have hEq11 : reg reg4 = reg reg11 := by rw [hreg4, hreg11, hlC]; simp [optPtr]
      obtain ⟨rPar', hst, hd', hk', _, _, hp', hc0', hc1', hc2', hc3', hi0', hi1', hi2', hdll', hag'⟩ :=
        writeNodeFieldsStep_exec reg5 reg10 reg12 reg13 rNull reg16 reg17 rNull hreg5 hlPar hdisj
      refine ⟨rPar', Step.exec_ifEq_true hEq11 hst, hd', hk', hp',
        by rw [hc0', hreg10, hlC]; simp [optPtr],
        by rw [hc1', hreg12, hlC]; simp [List.getElem?_map],
        by rw [hc2', hreg13, hlC]; simp [List.getElem?_map],
        by rw [hc3', hregNull]; cases rCs with | nil => rfl | cons _ r1 => cases r1 with | nil => rfl | cons _ r2 => cases r2 with | nil => rfl | cons _ _ => simp at hrcLe,
        by rw [hi0', hreg16]; simp,
        by rw [hi1', hreg17]; simp,
        by rw [hi2', hregNull]; cases rIts with | nil => rfl | cons _ r1 => cases r1 with | nil => rfl | cons _ r2 => cases r2 with | nil => rfl | cons _ _ => simp at hrLe,
        hdll', hag'⟩
  | cons lc0 lCs1 =>
      cases hlI : lIts' with
      | nil => rw [hlC, hlI] at hlenL; simp at hlenL
      | cons li0 lIts1 =>
      have hne11 : reg reg4 ≠ reg reg11 := by
        rw [hreg4, hreg11, hlC]
        cases lCs1 with
        | nil =>
            simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, optPtr]
            simp only [hlC, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hndCs
            exact fun e => hndCs.2.1 (.inl (Word.ptr.inj e).symm)
        | cons lc1 lCs2 =>
            simp only [List.map_cons, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, optPtr]
            simp only [hlC, List.map_cons, List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons] at hndCs
            exact fun e => hndCs.2.1 (.inl (.inr (.inr (.inl (Word.ptr.inj e).symm))))
      cases hlC1 : lCs1 with
      | nil =>
          have hlI1 : lIts1 = [] := by rw [hlC, hlC1, hlI] at hlenL; simpa using hlenL.symm
          subst hlI1
          have hrLe : rIts.length ≤ 1 := by rw [hlI] at hhi; simp at hhi; omega
          have hrcLe : rCs.length ≤ 1 := by omega
          have hEq12 : reg reg4 = reg reg12 := by rw [hreg4, hreg12, hlC, hlC1]; simp [optPtr]
          obtain ⟨rPar', hst, hd', hk', _, _, hp', hc0', hc1', hc2', hc3', hi0', hi1', hi2', hdll', hag'⟩ :=
            writeNodeFieldsStep_exec reg5 reg10 reg11 reg13 rNull reg15 reg17 rNull hreg5 hlPar hdisj
          refine ⟨rPar', Step.exec_ifEq_false hne11 (Step.exec_ifEq_true hEq12 hst), hd', hk', hp',
            by rw [hc0', hreg10, hlC, hlC1]; simp [optPtr],
            by rw [hc1', hreg11, hlC, hlC1]; simp [optPtr],
            by rw [hc2', hreg13, hlC, hlC1]; simp [List.getElem?_map],
            by rw [hc3', hregNull]; cases rCs with | nil => rfl | cons _ r1 => cases r1 with | nil => rfl | cons _ _ => simp at hrcLe,
            by rw [hi0', hreg15, hlI]; simp [optPtr],
            by rw [hi1', hreg17, hlI]; simp,
            by rw [hi2', hregNull]; cases rIts with | nil => rfl | cons _ r1 => cases r1 with | nil => rfl | cons _ _ => simp at hrLe,
            hdll', hag'⟩
      | cons lc1 lCs2 =>
          cases hlC2 : lCs2 with
          | cons _ _ => rw [hlC, hlC1, hlC2] at hlenL; simp at hhi hlenL; omega
          | nil =>
              cases hlI1 : lIts1 with
              | nil => rw [hlC, hlC1, hlC2, hlI, hlI1] at hlenL; simp at hlenL
              | cons li1 lIts2 =>
                  have hlI2 : lIts2 = [] := by rw [hlC, hlC1, hlC2, hlI, hlI1] at hlenL; simpa using hlenL.symm
                  subst hlI2
                  have hrNil : rIts = [] := by
                    have h1 := hhi; simp only [hlI, hlI1, List.length_append, List.length_cons, List.length_nil] at h1
                    exact List.eq_nil_of_length_eq_zero (by omega)
                  have hrcNil : rCs = [] := by have h1 := hlenR; rw [hrNil] at h1; simpa using h1
                  have hne12 : reg reg4 ≠ reg reg12 := by
                    rw [hreg4, hreg12, hlC, hlC1, hlC2]
                    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, optPtr]
                    simp only [hlC, hlC1, hlC2, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hndCs
                    exact fun e => hndCs.2.2.1 (.inl (Word.ptr.inj e).symm)
                  obtain ⟨rPar', hst, hd', hk', _, _, hp', hc0', hc1', hc2', hc3', hi0', hi1', hi2', hdll', hag'⟩ :=
                    writeNodeFieldsStep_exec reg5 reg10 reg11 reg12 rNull reg15 reg16 rNull hreg5 hlPar hdisj
                  refine ⟨rPar', Step.exec_ifEq_false hne11 (Step.exec_ifEq_false hne12 hst), hd', hk', hp',
                    by rw [hc0', hreg10, hlC, hlC1, hlC2]; simp [optPtr],
                    by rw [hc1', hreg11, hlC, hlC1, hlC2]; simp [optPtr],
                    by rw [hc2', hreg12, hlC, hlC1, hlC2]; simp [optPtr],
                    by rw [hc3', hregNull, hrcNil]; rfl,
                    by rw [hi0', hreg15, hlI, hlI1]; simp [optPtr],
                    by rw [hi1', hreg16, hlI, hlI1]; simp [optPtr],
                    by rw [hi2', hregNull, hrNil]; rfl,
                    hdll', hag'⟩

theorem borrowLeftStep_exec_zero {H parAddr uAddr : ℕ}
    {lIts' rIts : List Item} {sep : Item} {lCs' rCs : List (NTree 0)} {sib : NTree 0}
    {hlenL : (lCs' ++ [sib]).length = (lIts' ++ [sep]).length}
    {hlenR : rCs.length = rIts.length}
    {hlo : 1 ≤ (lIts' ++ [sep]).length + rIts.length}
    {hhi : (lIts' ++ [sep]).length + rIts.length ≤ 3}
    {outer : NPath 1 H}
    {items : List Item} {owned frame : Rows} {reg0 reg : Fin R → Word}
    {sFront : List Item} {sLast : Item}
    (hinv : UnderInv (.up parAddr (lIts' ++ [sep]) rIts (lCs' ++ [sib]) rCs hlenL hlenR hlo hhi outer)
      uAddr () items owned ⟨reg0, owned ∪ frame⟩ frame)
    (hsibItems : sib.items = sFront ++ [sLast])
    (hsFrontNe : sFront ≠ [])
    (hregRoot : reg rRoot = .ptr (outer.rootOf parAddr))
    (hregNull : reg rNull = .nil)
    (hreg4 : reg reg4 = .ptr uAddr)
    (hreg5 : reg reg5 = .ptr parAddr)
    (hreg6 : reg reg6 = .ptr sib.addr)
    (hreg7 : reg reg7 = .ptr sep.addr)
    (hreg11 : reg reg11 = optPtr (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr)[1]?)
    (hreg12 : reg reg12 = optPtr (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr)[2]?)
    (hreg19 : reg reg19 = optPtr (sib.items[1]?.map Item.addr)) :
    ∃ t, borrowLeftStep.exec ⟨reg, owned ∪ frame⟩ = some t ∧
      RepairStepPost H items
        (underCredit (.up parAddr (lIts' ++ [sep]) rIts (lCs' ++ [sib]) rCs hlenL hlenR hlo hhi outer) ())
        t frame := by
  let ctx : NPath 0 H := NPath.up parAddr (lIts' ++ [sep]) rIts (lCs' ++ [sib]) rCs hlenL hlenR hlo hhi outer
  have hlenL' : lCs'.length = lIts'.length := by simp at hlenL; exact hlenL
  have hctxPerm : (ctx.underAllAddrs uAddr ()).Perm
      (outer.ctxAddrs ++ [parAddr, sep.addr] ++ lIts'.map Item.addr ++ rIts.map Item.addr ++
        sib.allAddrs ++ lCs'.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++ [uAddr]) := by
    refine (ctx.ctxAddrs_under_perm uAddr ()).trans ?_
    refine ((NPath.ctxAddrs_up_perm parAddr (lIts' ++ [sep]) rIts (lCs' ++ [sib]) rCs hlenL hlenR hlo hhi outer).append_right _).trans ?_
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, UnderFocus.allAddrs]
    rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hndMain := (hctxPerm.nodup_iff).mp hinv.hnodup
  have hsibPerm : sib.allAddrs.Perm (sib.addr :: sLast.addr :: sFront.map Item.addr) := by
    refine (NTree.allAddrs_leaf_perm sib).trans ?_
    rw [hsibItems]; simp only [List.map_append, List.map_cons, List.map_nil]
    rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hndFlat : ([sib.addr, uAddr, sep.addr, parAddr, sLast.addr] ++
      (outer.ctxAddrs ++ lIts'.map Item.addr ++ rIts.map Item.addr ++ sFront.map Item.addr ++
        lCs'.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs)).Nodup := by
    have hp : (outer.ctxAddrs ++ [parAddr, sep.addr] ++ lIts'.map Item.addr ++ rIts.map Item.addr ++
        sib.allAddrs ++ lCs'.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++ [uAddr]).Perm
        ([sib.addr, uAddr, sep.addr, parAddr, sLast.addr] ++
          (outer.ctxAddrs ++ lIts'.map Item.addr ++ rIts.map Item.addr ++ sFront.map Item.addr ++
            lCs'.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs)) := by
      rw [List.perm_iff_count]; intro x
      have hsx := List.perm_iff_count.mp hsibPerm x
      simp only [List.count_append, List.count_cons, List.count_nil] at hsx ⊢; omega
    exact (hp.nodup_iff).mp hndMain
  have hnd5 := (List.nodup_append.mp hndFlat).1
  have h5 := List.nodup_cons.mp hnd5
  have h4 := List.nodup_cons.mp h5.2
  have h3 := List.nodup_cons.mp h4.2
  have h2 := List.nodup_cons.mp h3.2
  have hsibNeU : sib.addr ≠ uAddr := fun e => h5.1 (by simp [e])
  have hsibNeSep : sib.addr ≠ sep.addr := fun e => h5.1 (by simp [e])
  have hsibNePar : sib.addr ≠ parAddr := fun e => h5.1 (by simp [e])
  have hsibNeSLast : sib.addr ≠ sLast.addr := fun e => h5.1 (by simp [e])
  have huNeSep : uAddr ≠ sep.addr := fun e => h4.1 (by simp [e])
  have huNePar : uAddr ≠ parAddr := fun e => h4.1 (by simp [e])
  have huNeSLast : uAddr ≠ sLast.addr := fun e => h4.1 (by simp [e])
  have hsepNePar : sep.addr ≠ parAddr := fun e => h3.1 (by simp [e])
  have hsepNeSLast : sep.addr ≠ sLast.addr := fun e => h3.1 (by simp [e])
  have hparNeSLast : parAddr ≠ sLast.addr := fun e => h2.1 (by simp [e])
  have hndCs : (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr).Nodup := by
    have hlev0 : (ctx.underLevel 0 uAddr ()).Nodup := by
      have h1 := (List.nodup_append.mp hinv.hnodup).2.1
      exact (List.nodup_flatten.mp h1).1 _ (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩)
    have hlvEq : ctx.underLevel 0 uAddr () =
        outer.leftLevel 0 ++ (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr) ++ outer.rightLevel 0 := by
      have hfm : ∀ cs : List (NTree 0), cs.flatMap (NTree.levelAt 0) = cs.map NTree.rootAddr := by
        intro cs; induction cs with | nil => rfl | cons a as ih => simp only [List.flatMap_cons, List.map_cons, ih]; rfl
      simp [ctx, NPath.underLevel, NPath.leftLevel, NPath.rightLevel, UnderFocus.levelAt, hfm, NTree.rootAddr, List.append_assoc]
    rw [hlvEq] at hlev0
    exact (List.nodup_append.mp (List.nodup_append.mp hlev0).1).2.1
  obtain ⟨⟨rPar, hlPar, hpPar, hc0Par, hc1Par, hc2Par, hc3Par, hi0Par, hi1Par, hi2Par⟩,
    hitsPar, hlchPar, hrchPar, houtSt⟩ := hinv.hctxNodes
  have hsepSt : ItemStored owned parAddr sep := hitsPar sep (by simp)
  have ⟨rSep, hlSep, _, _⟩ := hsepSt
  have hsibSt : sib.NodesStored owned parAddr := hlchPar sib (by simp)
  obtain ⟨⟨rSib, hlSib, hpSib, hc0Sib, hc1Sib, hc2Sib, hc3Sib, hi0Sib, hi1Sib, hi2Sib⟩, hitsSib⟩ := hsibSt
  have hsLastSt : ItemStored owned sib.addr sLast := hitsSib sLast (by rw [hsibItems]; simp)
  have ⟨rSLast, hlSLast, _, _⟩ := hsLastSt
  obtain ⟨rU, hlU, hpU, hc0U, _, hc2U, hc3U, _, hi1U, hi2U⟩ := hinv.huNodes
  have hsFrontLen : sFront.length = 1 ∨ sFront.length = 2 := by
    have hloS := sib.hlo; have hhiS := sib.hhi; rw [hsibItems] at hloS hhiS; simp at hloS hhiS
    have hpos : 0 < sFront.length := List.length_pos_of_ne_nil hsFrontNe
    omega
  -- Step 1: pop `(sLast, nil)` from `sib` (`reg6`), clearing its vacated slot!
  have hpop : ∃ (regP : Fin R → Word) (rSib' : Record),
      (Step.seq (.read reg6 item2Field reg20)
        (.ifEq reg20 rNull
          (Step.seqList [.copy reg19 reg8, .read reg6 child2Field reg9, .write reg6 item1Field rNull, .write reg6 child2Field rNull])
          (Step.seqList [.copy reg20 reg8, .read reg6 child3Field reg9, .write reg6 item2Field rNull, .write reg6 child3Field rNull]))).exec
        ⟨reg, owned ∪ frame⟩ = some ⟨regP, owned.insert sib.addr rSib' ∪ frame⟩ ∧
      (owned.insert sib.addr rSib').Disjoint frame ∧
      (owned.insert sib.addr rSib').keys = owned.keys ∧
      (∀ r, r ≠ reg20 → r ≠ reg8 → r ≠ reg9 → regP r = reg r) ∧
      regP reg8 = .ptr sLast.addr ∧ regP reg9 = .nil ∧
      rSib' parentField = .ptr parAddr ∧
      rSib' child0Field = .nil ∧ rSib' child1Field = .nil ∧ rSib' child2Field = .nil ∧ rSib' child3Field = .nil ∧
      rSib' item0Field = optPtr (sFront[0]?.map Item.addr) ∧
      rSib' item1Field = optPtr (sFront[1]?.map Item.addr) ∧
      rSib' item2Field = optPtr (sFront[2]?.map Item.addr) ∧
      (∀ L, DLLAt owned L → DLLAt (owned.insert sib.addr rSib') L) := by
    have hsibNotF : sib.addr ∉ frame := fun hf => hinv.hdisj sib.addr (Finmap.mem_of_lookup_eq_some hlSib) hf
    rcases hsFrontLen with hlen1 | hlen2
    · obtain ⟨s0, hsF⟩ := List.length_eq_one_iff.mp hlen1
      let reg1 := Function.update reg reg20 .nil
      have hstR : (Step.read reg6 item2Field reg20).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
        have h := Step.exec_read reg6 item2Field reg20 (s := ⟨reg, owned ∪ frame⟩) hreg6 (lookup_union_owned hlSib)
        rw [Store.put, hi2Sib, hsibItems, hsF] at h; simpa [reg1, optPtr] using h
      let reg2 := Function.update reg1 reg8 (.ptr sLast.addr)
      let reg3 := Function.update reg2 reg9 .nil
      have hstC : (Step.copy reg19 reg8).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
        have h19 : reg1 reg19 = .ptr sLast.addr := by
          dsimp only [reg1]; eval_upd; rw [hreg19, hsibItems, hsF]; rfl
        simp [Step.exec, Store.put, h19, reg2]
      have hstRC : (Step.read reg6 child2Field reg9).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ := by
        have h := Step.exec_read reg6 child2Field reg9 (s := ⟨reg2, owned ∪ frame⟩)
          (by dsimp only [reg2, reg1]; eval_upd; exact hreg6) (lookup_union_owned hlSib)
        rw [Store.put, hc2Sib] at h; exact h
      let rS1 := Function.update rSib item1Field .nil
      let rS2 := Function.update rS1 child2Field .nil
      have hstW1 : (Step.write reg6 item1Field rNull).exec ⟨reg3, owned ∪ frame⟩ = some ⟨reg3, owned.insert sib.addr rS1 ∪ frame⟩ := by
        have h := exec_write_owned (b := reg6) (f := item1Field) (v := rNull) (reg := reg3)
          (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hreg6) hlSib hinv.hdisj
        have hv : reg3 rNull = .nil := by dsimp only [reg3, reg2, reg1]; eval_upd; exact hregNull
        rw [hv] at h; exact h
      have hstW2 : (Step.write reg6 child2Field rNull).exec ⟨reg3, owned.insert sib.addr rS1 ∪ frame⟩ =
          some ⟨reg3, owned.insert sib.addr rS2 ∪ frame⟩ := by
        have h := exec_write_owned (b := reg6) (f := child2Field) (v := rNull) (reg := reg3)
          (owned := owned.insert sib.addr rS1) (row := rS1)
          (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hreg6) (Finmap.lookup_insert _) (rows_disjoint_insert_left hinv.hdisj hsibNotF)
        have hv : reg3 rNull = .nil := by dsimp only [reg3, reg2, reg1]; eval_upd; exact hregNull
        rw [hv, rows_insert_same] at h; exact h
      refine ⟨reg3, rS2, Step.exec_seq hstR (Step.exec_ifEq_true
          (by dsimp only [reg1]; eval_upd; exact hregNull.symm)
          (Step.exec_seq hstC (Step.exec_seq hstRC (Step.exec_seq hstW1 hstW2)))),
        rows_disjoint_insert_left hinv.hdisj hsibNotF, keys_insert_of_lookup hlSib,
        fun r h20 h8 h9 => by dsimp only [reg3, reg2, reg1]; rw [Function.update_of_ne h9, Function.update_of_ne h8, Function.update_of_ne h20],
        by dsimp only [reg3, reg2]; eval_upd, by dsimp only [reg3]; eval_upd,
        by dsimp only [rS2, rS1]; eval_upd; exact hpSib,
        by dsimp only [rS2, rS1]; eval_upd; exact hc0Sib,
        by dsimp only [rS2, rS1]; eval_upd; exact hc1Sib,
        by dsimp only [rS2]; eval_upd,
        by dsimp only [rS2, rS1]; eval_upd; exact hc3Sib,
        by dsimp only [rS2, rS1]; eval_upd; rw [hi0Sib, hsibItems, hsF]; rfl,
        by dsimp only [rS2, rS1]; eval_upd; rw [hsF]; rfl,
        by dsimp only [rS2, rS1]; eval_upd; rw [hi2Sib, hsibItems, hsF]; rfl,
        fun L hL => by
          have h1 := hL.congr_insert_struct hlSib (f := item1Field) (w := .nil) (by decide)
          have h2 := h1.congr_insert_struct (Finmap.lookup_insert _) (f := child2Field) (w := .nil) (by decide)
          rw [rows_insert_same] at h2; exact h2⟩
    · obtain ⟨s0, s1, hsF⟩ := List.length_eq_two.mp hlen2
      let reg1 := Function.update reg reg20 (.ptr sLast.addr)
      have hstR : (Step.read reg6 item2Field reg20).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
        have h := Step.exec_read reg6 item2Field reg20 (s := ⟨reg, owned ∪ frame⟩) hreg6 (lookup_union_owned hlSib)
        rw [Store.put, hi2Sib, hsibItems, hsF] at h; simpa [reg1, optPtr] using h
      let reg2 := Function.update reg1 reg8 (.ptr sLast.addr)
      let reg3 := Function.update reg2 reg9 .nil
      have hstC : (Step.copy reg20 reg8).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
        have h20 : reg1 reg20 = .ptr sLast.addr := by dsimp only [reg1]; eval_upd
        simp [Step.exec, Store.put, h20, reg2]
      have hstRC : (Step.read reg6 child3Field reg9).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ := by
        have h := Step.exec_read reg6 child3Field reg9 (s := ⟨reg2, owned ∪ frame⟩)
          (by dsimp only [reg2, reg1]; eval_upd; exact hreg6) (lookup_union_owned hlSib)
        rw [Store.put, hc3Sib] at h; exact h
      let rS1 := Function.update rSib item2Field .nil
      let rS2 := Function.update rS1 child3Field .nil
      have hstW1 : (Step.write reg6 item2Field rNull).exec ⟨reg3, owned ∪ frame⟩ = some ⟨reg3, owned.insert sib.addr rS1 ∪ frame⟩ := by
        have h := exec_write_owned (b := reg6) (f := item2Field) (v := rNull) (reg := reg3)
          (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hreg6) hlSib hinv.hdisj
        have hv : reg3 rNull = .nil := by dsimp only [reg3, reg2, reg1]; eval_upd; exact hregNull
        rw [hv] at h; exact h
      have hstW2 : (Step.write reg6 child3Field rNull).exec ⟨reg3, owned.insert sib.addr rS1 ∪ frame⟩ =
          some ⟨reg3, owned.insert sib.addr rS2 ∪ frame⟩ := by
        have h := exec_write_owned (b := reg6) (f := child3Field) (v := rNull) (reg := reg3)
          (owned := owned.insert sib.addr rS1) (row := rS1)
          (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hreg6) (Finmap.lookup_insert _) (rows_disjoint_insert_left hinv.hdisj hsibNotF)
        have hv : reg3 rNull = .nil := by dsimp only [reg3, reg2, reg1]; eval_upd; exact hregNull
        rw [hv, rows_insert_same] at h; exact h
      refine ⟨reg3, rS2, Step.exec_seq hstR (Step.exec_ifEq_false
          (by change reg1 reg20 ≠ reg1 rNull
              have h20 : reg1 reg20 = .ptr sLast.addr := by dsimp only [reg1]; eval_upd
              have hN : reg1 rNull = .nil := by dsimp only [reg1]; eval_upd; exact hregNull
              rw [h20, hN]; simp)
          (Step.exec_seq hstC (Step.exec_seq hstRC (Step.exec_seq hstW1 hstW2)))),
        rows_disjoint_insert_left hinv.hdisj hsibNotF, keys_insert_of_lookup hlSib,
        fun r h20 h8 h9 => by dsimp only [reg3, reg2, reg1]; rw [Function.update_of_ne h9, Function.update_of_ne h8, Function.update_of_ne h20],
        by dsimp only [reg3, reg2]; eval_upd, by dsimp only [reg3]; eval_upd,
        by dsimp only [rS2, rS1]; eval_upd; exact hpSib,
        by dsimp only [rS2, rS1]; eval_upd; exact hc0Sib,
        by dsimp only [rS2, rS1]; eval_upd; exact hc1Sib,
        by dsimp only [rS2, rS1]; eval_upd; exact hc2Sib,
        by dsimp only [rS2]; eval_upd,
        by dsimp only [rS2, rS1]; eval_upd; rw [hi0Sib, hsibItems, hsF]; rfl,
        by dsimp only [rS2, rS1]; eval_upd; rw [hi1Sib, hsibItems, hsF]; rfl,
        by dsimp only [rS2, rS1]; eval_upd; rw [hsF]; rfl,
        fun L hL => by
          have h1 := hL.congr_insert_struct hlSib (f := item2Field) (w := .nil) (by decide)
          have h2 := h1.congr_insert_struct (Finmap.lookup_insert _) (f := child3Field) (w := .nil) (by decide)
          rw [rows_insert_same] at h2; exact h2⟩
  obtain ⟨regP, rSib', hstPop, hd1, hk1, hregP_eq, hrP8, hrP9, hpSib', hc0Sib', hc1Sib', hc2Sib', hc3Sib',
    hi0Sib', hi1Sib', hi2Sib', hdll1⟩ := hpop
  let o1 := owned.insert sib.addr rSib'
  have hlU1 : o1.lookup uAddr = some rU := by rw [Finmap.lookup_insert_of_ne _ hsibNeU.symm]; exact hlU
  let regP1 := Function.update regP reg18 .nil
  have hstRU : (Step.read reg4 child0Field reg18).exec ⟨regP, o1 ∪ frame⟩ = some ⟨regP1, o1 ∪ frame⟩ := by
    have h := Step.exec_read reg4 child0Field reg18 (s := ⟨regP, o1 ∪ frame⟩)
      (by change regP reg4 = _; rw [hregP_eq reg4 (by decide) (by decide) (by decide)]; exact hreg4) (lookup_union_owned hlU1)
    rw [Store.put, hc0U] at h; exact h
  have huNotF : uAddr ∉ frame := fun hf => hinv.hdisj uAddr (Finmap.mem_of_lookup_eq_some hlU) hf
  let rU1 := Function.update rU child0Field .nil
  let rU2 := Function.update rU1 child1Field .nil
  let rU3 := Function.update rU2 item0Field (.ptr sep.addr)
  let o2 := o1.insert uAddr rU3
  have hd2 : o2.Disjoint frame := rows_disjoint_insert_left hd1 huNotF
  have hstWU : (Step.seqList [.write reg4 child0Field reg9, .write reg4 child1Field reg18, .write reg4 item0Field reg7]).exec
      ⟨regP1, o1 ∪ frame⟩ = some ⟨regP1, o2 ∪ frame⟩ := by
    have hr4 : regP1 reg4 = .ptr uAddr := by dsimp only [regP1]; eval_upd; rw [hregP_eq reg4 (by decide) (by decide) (by decide)]; exact hreg4
    have hr9 : regP1 reg9 = .nil := by dsimp only [regP1]; eval_upd; exact hrP9
    have hr18 : regP1 reg18 = .nil := by dsimp only [regP1]; eval_upd
    have hr7 : regP1 reg7 = .ptr sep.addr := by dsimp only [regP1]; eval_upd; rw [hregP_eq reg7 (by decide) (by decide) (by decide)]; exact hreg7
    refine Step.exec_seq (u := ⟨regP1, o1.insert uAddr rU1 ∪ frame⟩) ?_
      (Step.exec_seq (u := ⟨regP1, o1.insert uAddr rU2 ∪ frame⟩) ?_ ?_)
    · have h := exec_write_owned (b := reg4) (f := child0Field) (v := reg9) hr4 hlU1 hd1; rw [hr9] at h; exact h
    · have h := exec_write_owned (b := reg4) (f := child1Field) (v := reg18) (owned := o1.insert uAddr rU1) (row := rU1)
        hr4 (Finmap.lookup_insert _) (rows_disjoint_insert_left hd1 huNotF)
      rw [hr18, rows_insert_same] at h; exact h
    · have h := exec_write_owned (b := reg4) (f := item0Field) (v := reg7) (owned := o1.insert uAddr rU2) (row := rU2)
        hr4 (Finmap.lookup_insert _) (rows_disjoint_insert_left hd1 huNotF)
      rw [hr7, rows_insert_same] at h; exact h
  have hlSep2 : o2.lookup sep.addr = some rSep := by
    rw [Finmap.lookup_insert_of_ne _ huNeSep.symm, Finmap.lookup_insert_of_ne _ hsibNeSep.symm]; exact hlSep
  let rSep' := Function.update rSep parentField (.ptr uAddr)
  let o3 := o2.insert sep.addr rSep'
  have hd3 : o3.Disjoint frame := rows_disjoint_insert_left hd2 (fun hf => hinv.hdisj sep.addr (Finmap.mem_of_lookup_eq_some hlSep) hf)
  have hstWSep : (Step.write reg7 parentField reg4).exec ⟨regP1, o2 ∪ frame⟩ = some ⟨regP1, o3 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg7) (f := parentField) (v := reg4) (reg := regP1)
      (by dsimp only [regP1]; eval_upd; rw [hregP_eq reg7 (by decide) (by decide) (by decide)]; exact hreg7) hlSep2 hd2
    have hv : regP1 reg4 = .ptr uAddr := by dsimp only [regP1]; eval_upd; rw [hregP_eq reg4 (by decide) (by decide) (by decide)]; exact hreg4
    rw [hv] at h; exact h
  have hstIf : (Step.ifEq reg9 rNull .skip (.write reg9 parentField reg4)).exec ⟨regP1, o3 ∪ frame⟩ = some ⟨regP1, o3 ∪ frame⟩ :=
    Step.exec_ifEq_true (by
      dsimp only [regP1]; eval_upd; rw [hrP9, hregP_eq rNull (by decide) (by decide) (by decide), hregNull]) (Step.exec_skip _)
  have hlPar3 : o3.lookup parAddr = some rPar := by
    rw [Finmap.lookup_insert_of_ne _ hsepNePar.symm, Finmap.lookup_insert_of_ne _ huNePar.symm,
      Finmap.lookup_insert_of_ne _ hsibNePar.symm]; exact hlPar
  obtain ⟨rPar', hstPar, hd4, hk4, hpPar', hc0Par', hc1Par', hc2Par', hc3Par', hi0Par', hi1Par', hi2Par', hdllPar', hagPar'⟩ :=
    writeParItemSlot_exec (sLast := sLast) (reg := regP1) hlenL' hhi hndCs hd3 hlPar3 hi0Par hi1Par hi2Par
      (by dsimp only [regP1]; eval_upd; rw [hregP_eq reg4 (by decide) (by decide) (by decide)]; exact hreg4)
      (by dsimp only [regP1]; eval_upd; rw [hregP_eq reg5 (by decide) (by decide) (by decide)]; exact hreg5)
      (by dsimp only [regP1]; eval_upd; exact hrP8)
      (by dsimp only [regP1]; eval_upd; rw [hregP_eq reg11 (by decide) (by decide) (by decide)]; exact hreg11)
      (by dsimp only [regP1]; eval_upd; rw [hregP_eq reg12 (by decide) (by decide) (by decide)]; exact hreg12)
  let o4 := o3.insert parAddr rPar'
  have hlSLast4 : o4.lookup sLast.addr = some rSLast := by
    rw [Finmap.lookup_insert_of_ne _ hparNeSLast.symm, Finmap.lookup_insert_of_ne _ hsepNeSLast.symm,
      Finmap.lookup_insert_of_ne _ huNeSLast.symm, Finmap.lookup_insert_of_ne _ hsibNeSLast.symm]; exact hlSLast
  let rSLast' := Function.update rSLast parentField (.ptr parAddr)
  let o5 := o4.insert sLast.addr rSLast'
  have hd5 : o5.Disjoint frame := rows_disjoint_insert_left hd4 (fun hf => hinv.hdisj sLast.addr (Finmap.mem_of_lookup_eq_some hlSLast) hf)
  have hstWSLast : (Step.write reg8 parentField reg5).exec ⟨regP1, o4 ∪ frame⟩ = some ⟨regP1, o5 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg8) (f := parentField) (v := reg5) (reg := regP1)
      (by dsimp only [regP1]; eval_upd; exact hrP8) hlSLast4 hd4
    have hv : regP1 reg5 = .ptr parAddr := by dsimp only [regP1]; eval_upd; rw [hregP_eq reg5 (by decide) (by decide) (by decide)]; exact hreg5
    rw [hv] at h; exact h
  let regF := Function.update regP1 reg4 .nil
  have hstClr : (Step.clear reg4).exec ⟨regP1, o5 ∪ frame⟩ = some ⟨regF, o5 ∪ frame⟩ := by
    simp [Step.exec, Store.put, regF]
  -- Construct the updated tree!
  let sibNew : NTree 0 := ⟨sib.addr, sFront, List.length_pos_of_ne_nil hsFrontNe,
    by rcases hsFrontLen with h | h <;> omega⟩
  let uNew : NTree 0 := ⟨uAddr, [sep], by simp, by simp⟩
  let parNew : NTree 1 := ⟨parAddr, lIts' ++ [sLast] ++ rIts, lCs' ++ [sibNew, uNew] ++ rCs,
    by simp; omega, by simp at hhi ⊢; omega, by simp [hlenL', hlenR]; omega⟩
  let newTree : NTree H := outer.plug parNew
  have hcreditLe : newTree.credit ≤ underCredit ctx () + 2 := by
    rw [outer.plug_credit parNew]
    have hsibCr : sibNew.credit ≤ 1 := by
      change degreeCredit (sFront.length + 1) ≤ 1
      rcases hsFrontLen with h | h <;> simp [h, degreeCredit]
    have huCr : uNew.credit = 1 := rfl
    have hparCr : degreeCredit ((lIts' ++ [sLast] ++ rIts).length + 1) =
        degreeCredit ((lIts' ++ [sep]).length + rIts.length + 1) := by congr 1; simp; omega
    change outer.credit + (degreeCredit ((lIts' ++ [sLast] ++ rIts).length + 1) +
      ((lCs' ++ [sibNew, uNew] ++ rCs).map NTree.credit).sum) ≤
      (degreeCredit ((lIts' ++ [sep]).length + rIts.length + 1) +
        ((lCs' ++ [sib]).map NTree.credit).sum + (rCs.map NTree.credit).sum + outer.credit) + 0 + 2
    rw [hparCr]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    omega
  have hinOrd : newTree.inOrder = items := by
    rw [← hinv.hitems, outer.plug_inOrder parNew]
    have hparIn : parNew.inOrder =
        interleavePrefix (lCs'.map NTree.inOrder) lIts' ++ sFront ++ [sLast, sep] ++ interleaveSuffix rIts (rCs.map NTree.inOrder) := by
      change interleave ((lCs' ++ [sibNew, uNew] ++ rCs).map NTree.inOrder) (lIts' ++ [sLast] ++ rIts) = _
      have hcEq : lCs' ++ [sibNew, uNew] ++ rCs = lCs' ++ [sibNew] ++ (uNew :: rCs) := by simp [List.append_assoc]
      have hiEq : lIts' ++ [sLast] ++ rIts = lIts' ++ (sLast :: rIts) := by simp [List.append_assoc]
      rw [hcEq, hiEq, List.map_append, List.map_append, List.map_singleton, List.map_cons]
      have h1 := interleave_split (lCs'.map NTree.inOrder) lIts' sibNew.inOrder (sLast :: rIts) (uNew.inOrder :: rCs.map NTree.inOrder)
        (by simp [hlenL']) (by simp [hlenR])
      rw [h1]
      simp [sibNew, uNew, NTree.inOrder, interleaveSuffix, List.append_assoc]
    have hctxIn : ctx.underItems () =
        outer.leftInOrder ++ (interleavePrefix (lCs'.map NTree.inOrder) lIts' ++ (sFront ++ [sLast]) ++ [sep]) ++
        interleaveSuffix rIts (rCs.map NTree.inOrder) ++ outer.rightInOrder := by
      simp only [ctx, NPath.underItems, NPath.leftInOrder, NPath.rightInOrder, UnderFocus.inOrder, List.append_nil,
        List.map_append, List.map_singleton]
      rw [interleavePrefix_append_one (lCs'.map NTree.inOrder) lIts' sib.inOrder sep (by simp [hlenL'])]
      simp [NTree.inOrder, hsibItems, List.append_assoc]
    rw [hparIn, hctxIn]; simp [List.append_assoc]
  have hlevEq : ∀ d ≤ H, newTree.levelAt d = ctx.underLevel d uAddr () := by
    intro d _
    by_cases hd0 : d = 0
    · subst hd0
      rw [outer.plug_levelAt_le parNew (by omega)]
      have hparLv : parNew.levelAt 0 = lCs'.flatMap (NTree.levelAt 0) ++ [sib.addr, uAddr] ++ rCs.flatMap (NTree.levelAt 0) := by
        change (lCs' ++ [sibNew, uNew] ++ rCs).flatMap (NTree.levelAt 0) = _
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        change lCs'.flatMap (NTree.levelAt 0) ++ ([sib.addr] ++ [uAddr]) ++ rCs.flatMap (NTree.levelAt 0) = _
        rfl
      rw [hparLv]
      simp [ctx, NPath.underLevel, NPath.leftLevel, NPath.rightLevel, UnderFocus.levelAt,
        List.flatMap_append, NTree.levelAt, List.append_assoc]
    · by_cases hd1 : d = 1
      · subst hd1
        rw [outer.plug_levelAt_le parNew le_rfl, NTree.levelAt_self parNew]
        simp [parNew, NTree.rootAddr, ctx, NPath.underLevel, NPath.upperLevel]
      · rw [outer.plug_levelAt_gt parNew (by omega)]
        simp [ctx, NPath.underLevel, NPath.upperLevel, hd0, hd1]
  have hallPerm : newTree.allAddrs.Perm (ctx.underAllAddrs uAddr ()) := by
    have h1 : newTree.allAddrs = newTree.inOrder.map Item.addr ++
        ((List.range (H + 1)).map (fun d => newTree.levelAt d)).flatten := by
      simp [NTree.allAddrs, NTree.allItemAddrs, NTree.allNodeAddrs, NTree.nodeLevels]
    rw [h1, hinOrd, ← hinv.hitems]
    have hmapEq : (List.range (H + 1)).map (fun d => newTree.levelAt d) =
        (List.range (H + 1)).map (fun d => ctx.underLevel d uAddr ()) :=
      List.map_congr_left (fun d hd => hlevEq d (Nat.lt_succ_iff.mp (List.mem_range.mp hd)))
    rw [hmapEq]; exact List.Perm.refl _
  have hkeys5 : o5.keys = newTree.allAddrs.toFinset := by
    rw [keys_insert_of_lookup hlSLast4, hk4, keys_insert_of_lookup hlSep2, keys_insert_of_lookup hlU1, hk1, hinv.hkeys]
    ext x; simp only [List.mem_toFinset]; exact hallPerm.mem_iff.symm
  have hagAll : ∀ a, a ≠ sib.addr → a ≠ uAddr → a ≠ sep.addr → a ≠ parAddr → a ≠ sLast.addr →
      AgreeStruct owned o5 a := fun a hasib hau hasep hapar hasL =>
    agreeStruct_trans (agreeStruct_insert_ne hasib)
      (agreeStruct_trans (agreeStruct_insert_ne hau)
        (agreeStruct_trans (agreeStruct_insert_ne hasep)
          (agreeStruct_trans (hagPar' a hapar) (agreeStruct_insert_ne hasL))))
  have hparChEq : ∀ j : ℕ,
      (List.map NTree.rootAddr (lCs' ++ [sib]) ++ [uAddr] ++ List.map NTree.rootAddr rCs)[j]? =
        parNew.children[j]?.map NTree.rootAddr := fun j => by
    rw [← List.getElem?_map]; congr 1
    simp [parNew, sibNew, uNew, NTree.rootAddr, List.map_append, List.append_assoc]; rfl
  have hnodes5 : newTree.NodesStored o5 newTree.rootAddr := by
    rw [outer.plug_rootAddr parNew, NPath.NodesStored_plug]
    refine ⟨houtSt.congr_ctxAddrs (fun a ha => hagAll a
      (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
      (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
      (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
      (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
      (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm), ?_⟩
    refine ⟨⟨rPar', by rw [Finmap.lookup_insert_of_ne _ hparNeSLast]; exact Finmap.lookup_insert _,
      (hpPar'.trans hpPar).trans rfl,
      hc0Par'.trans (hc0Par.trans (by rw [hparChEq 0])),
      hc1Par'.trans (hc1Par.trans (by rw [hparChEq 1])),
      hc2Par'.trans (hc2Par.trans (by rw [hparChEq 2])),
      hc3Par'.trans (hc3Par.trans (by rw [hparChEq 3])),
      hi0Par', hi1Par', hi2Par'⟩, ?_, ?_⟩
    · intro it hit
      simp only [parNew, List.mem_append, List.mem_singleton] at hit
      rcases hit with (hL | hEq) | hR
      · have hitMem : it.addr ∈ lIts'.map Item.addr := List.mem_map.mpr ⟨it, hL, rfl⟩
        exact (hitsPar it (by simp [hL])).congr (hagAll it.addr
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm)
      · subst it
        have hsLSt4 : ItemStored o4 sib.addr sLast := hsLastSt.congr
          (agreeStruct_trans (agreeStruct_insert_ne hsibNeSLast.symm)
            (agreeStruct_trans (agreeStruct_insert_ne huNeSLast.symm)
              (agreeStruct_trans (agreeStruct_insert_ne hsepNeSLast.symm) (hagPar' sLast.addr hparNeSLast.symm))))
        exact hsLSt4.reparent hlSLast4
      · have hitMem : it.addr ∈ rIts.map Item.addr := List.mem_map.mpr ⟨it, hR, rfl⟩
        exact (hitsPar it (by simp [hR])).congr (hagAll it.addr
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm)
    · intro ch hch
      simp only [parNew, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hch
      rcases hch with (hL | hEq | hEq) | hR
      · exact (hlchPar ch (by simp [hL])).congr (fun a ha =>
          have haMem : a ∈ lCs'.flatMap NTree.allAddrs := List.mem_flatMap.mpr ⟨ch, hL, ha⟩
          hagAll a
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm)
      · subst ch
        refine ⟨⟨rSib', by
            rw [Finmap.lookup_insert_of_ne _ hsibNeSLast, Finmap.lookup_insert_of_ne _ hsibNePar,
              Finmap.lookup_insert_of_ne _ hsibNeSep, Finmap.lookup_insert_of_ne _ hsibNeU]; exact Finmap.lookup_insert _,
          hpSib', hc0Sib', hc1Sib', hc2Sib', hc3Sib', hi0Sib', hi1Sib', hi2Sib'⟩, ?_⟩
        intro it hit
        have hitMem : it.addr ∈ sFront.map Item.addr := List.mem_map.mpr ⟨it, hit, rfl⟩
        exact (hitsSib it (by rw [hsibItems]; exact List.mem_append_left _ hit)).congr (hagAll it.addr
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm)
      · subst ch
        refine ⟨⟨rU3, by
            rw [Finmap.lookup_insert_of_ne _ huNeSLast, Finmap.lookup_insert_of_ne _ huNePar,
              Finmap.lookup_insert_of_ne _ huNeSep]; exact Finmap.lookup_insert _,
          by dsimp only [rU3, rU2, rU1]; eval_upd; exact hpU,
          by dsimp only [rU3, rU2, rU1]; eval_upd,
          by dsimp only [rU3, rU2]; eval_upd,
          by dsimp only [rU3, rU2, rU1]; eval_upd; exact hc2U,
          by dsimp only [rU3, rU2, rU1]; eval_upd; exact hc3U,
          by dsimp only [rU3]; eval_upd; rfl,
          by dsimp only [rU3, rU2, rU1]; eval_upd; exact hi1U,
          by dsimp only [rU3, rU2, rU1]; eval_upd; exact hi2U⟩, ?_⟩
        intro it hit
        have hEqI : it = sep := by simpa [uNew] using hit
        subst it
        have hsepSt2 : ItemStored o2 parAddr sep := hsepSt.congr
          (agreeStruct_trans (agreeStruct_insert_ne hsibNeSep.symm) (agreeStruct_insert_ne huNeSep.symm))
        exact (hsepSt2.reparent hlSep2).congr
          (agreeStruct_trans (hagPar' sep.addr hsepNePar) (agreeStruct_insert_ne hsepNeSLast))
      · exact (hrchPar ch hR).congr (fun a ha =>
          have haMem : a ∈ rCs.flatMap NTree.allAddrs := List.mem_flatMap.mpr ⟨ch, hR, ha⟩
          hagAll a
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm)
  have hdllKeep : ∀ L, DLLAt owned L → DLLAt o5 L := fun L hL => by
    have h1 := hdll1 L hL
    have h2 := h1.congr_insert_struct hlU1 (f := child0Field) (w := .nil) (by decide)
    have h2b := h2.congr_insert_struct (Finmap.lookup_insert _) (f := child1Field) (w := .nil) (by decide)
    rw [rows_insert_same] at h2b
    have h2c := h2b.congr_insert_struct (Finmap.lookup_insert _) (f := item0Field) (w := .ptr sep.addr) (by decide)
    rw [rows_insert_same] at h2c
    have h3 := h2c.congr_insert_struct (a := sep.addr) (f := parentField) (w := .ptr uAddr) hlSep2 (by decide)
    have h4 := hdllPar' L h3
    exact h4.congr_insert_struct hlSLast4 (by decide)
  refine ⟨⟨regF, o5 ∪ frame⟩, ?_, .inl ⟨newTree.rootAddr, newTree.credit, o5, rfl, hd5,
    by dsimp only [regF, regP1]; eval_upd; rw [hregP_eq rRoot (by decide) (by decide) (by decide), hregRoot, outer.plug_rootAddr parNew]; rfl,
    by dsimp only [regF, regP1]; eval_upd; rw [hregP_eq rNull (by decide) (by decide) (by decide)]; exact hregNull,
    by dsimp only [regF]; eval_upd,
    ⟨H, newTree, rfl, hinOrd, (hallPerm.nodup_iff).mpr hinv.hnodup, hinv.hsorted, hkeys5,
      hnodes5, hdllKeep _ (hinOrd ▸ hinv.hdllI), fun d hd => hlevEq d hd ▸ hdllKeep _ (hinv.hdllN d hd), rfl⟩,
    hcreditLe⟩⟩
  · have hpop' := hstPop
    simp only [Step.exec, Option.bind_eq_some_iff] at hpop'
    rcases hpop' with ⟨u1, hu1, hu2⟩
    have hwu' := hstWU
    simp only [Step.seqList, Step.exec, Option.bind_eq_some_iff] at hwu'
    rcases hwu' with ⟨w1, hw1, w2, hw2, hw3⟩
    exact Step.exec_seq hu1 (Step.exec_seq hu2 (Step.exec_seq hstRU (Step.exec_seq hw1
      (Step.exec_seq hw2 (Step.exec_seq hw3 (Step.exec_seq hstWSep (Step.exec_seq hstIf
        (Step.exec_seq hstPar (Step.exec_seq hstWSLast hstClr)))))))))

theorem borrowLeftStep_exec_succ {k H parAddr uAddr : ℕ}
    {lIts' rIts : List Item} {sep : Item} {lCs' rCs : List (NTree (k + 1))} {sib : NTree (k + 1)}
    {hlenL : (lCs' ++ [sib]).length = (lIts' ++ [sep]).length}
    {hlenR : rCs.length = rIts.length}
    {hlo : 1 ≤ (lIts' ++ [sep]).length + rIts.length}
    {hhi : (lIts' ++ [sep]).length + rIts.length ≤ 3}
    {outer : NPath (k + 2) H} {c : NTree k}
    {items : List Item} {owned frame : Rows} {reg0 reg : Fin R → Word}
    {sFront : List Item} {sLast : Item}
    (hinv : UnderInv (.up parAddr (lIts' ++ [sep]) rIts (lCs' ++ [sib]) rCs hlenL hlenR hlo hhi outer)
      uAddr c items owned ⟨reg0, owned ∪ frame⟩ frame)
    (hsibItems : sib.items = sFront ++ [sLast])
    (hsFrontNe : sFront ≠ [])
    (hregRoot : reg rRoot = .ptr (outer.rootOf parAddr))
    (hregNull : reg rNull = .nil)
    (hreg4 : reg reg4 = .ptr uAddr)
    (hreg5 : reg reg5 = .ptr parAddr)
    (hreg6 : reg reg6 = .ptr sib.addr)
    (hreg7 : reg reg7 = .ptr sep.addr)
    (hreg11 : reg reg11 = optPtr (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr)[1]?)
    (hreg12 : reg reg12 = optPtr (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr)[2]?)
    (hreg19 : reg reg19 = optPtr (sib.items[1]?.map Item.addr)) :
    ∃ t, borrowLeftStep.exec ⟨reg, owned ∪ frame⟩ = some t ∧
      RepairStepPost H items
        (underCredit (.up parAddr (lIts' ++ [sep]) rIts (lCs' ++ [sib]) rCs hlenL hlenR hlo hhi outer) c)
        t frame := by
  let ctx : NPath (k + 1) H := NPath.up parAddr (lIts' ++ [sep]) rIts (lCs' ++ [sib]) rCs hlenL hlenR hlo hhi outer
  have hlenL' : lCs'.length = lIts'.length := by simp at hlenL; exact hlenL
  have hsFrontLen : sFront.length = 1 ∨ sFront.length = 2 := by
    have hloS := sib.hlo; have hhiS := sib.hhi; rw [hsibItems] at hloS hhiS; simp at hloS hhiS
    have hpos : 0 < sFront.length := List.length_pos_of_ne_nil hsFrontNe
    omega
  have hscNe : sib.children ≠ [] := by
    intro h; have := sib.hlen; rw [h, hsibItems] at this; simp at this
  let scFront := sib.children.dropLast
  let scLast := sib.children.getLast hscNe
  have hscEq : sib.children = scFront ++ [scLast] := (List.dropLast_append_getLast hscNe).symm
  have hscFrontLen : scFront.length = sFront.length + 1 := by
    have := sib.hlen; rw [hscEq, hsibItems] at this; simp at this; omega
  have hctxPerm : (ctx.underAllAddrs uAddr c).Perm
      (outer.ctxAddrs ++ [parAddr, sep.addr] ++ lIts'.map Item.addr ++ rIts.map Item.addr ++
        sib.allAddrs ++ lCs'.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++ (uAddr :: c.allAddrs)) := by
    refine (ctx.ctxAddrs_under_perm uAddr c).trans ?_
    refine ((NPath.ctxAddrs_up_perm parAddr (lIts' ++ [sep]) rIts (lCs' ++ [sib]) rCs hlenL hlenR hlo hhi outer).append_right _).trans ?_
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, UnderFocus.allAddrs]
    rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hndMain := (hctxPerm.nodup_iff).mp hinv.hnodup
  have hsibPerm : sib.allAddrs.Perm
      (sib.addr :: sLast.addr :: sFront.map Item.addr ++ scFront.flatMap NTree.allAddrs ++ scLast.allAddrs) := by
    refine (NTree.allAddrs_branch_perm sib).trans ?_
    rw [hsibItems, hscEq]
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
    rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hscLastIn : scLast.rootAddr ∈ scLast.allAddrs :=
    List.mem_append_right _ ((scLast.mem_allNodeAddrs_iff scLast.rootAddr).mpr ⟨k, le_rfl, by simp [NTree.levelAt_self]⟩)
  have hndFlat : ([sib.addr, uAddr, sep.addr, parAddr, sLast.addr] ++
      (outer.ctxAddrs ++ lIts'.map Item.addr ++ rIts.map Item.addr ++ sFront.map Item.addr ++
        scFront.flatMap NTree.allAddrs ++ lCs'.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++
        c.allAddrs ++ scLast.allAddrs)).Nodup := by
    have hp : (outer.ctxAddrs ++ [parAddr, sep.addr] ++ lIts'.map Item.addr ++ rIts.map Item.addr ++
        sib.allAddrs ++ lCs'.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++ (uAddr :: c.allAddrs)).Perm
        ([sib.addr, uAddr, sep.addr, parAddr, sLast.addr] ++
          (outer.ctxAddrs ++ lIts'.map Item.addr ++ rIts.map Item.addr ++ sFront.map Item.addr ++
            scFront.flatMap NTree.allAddrs ++ lCs'.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++
            c.allAddrs ++ scLast.allAddrs)) := by
      rw [List.perm_iff_count]; intro x
      have hsx := List.perm_iff_count.mp hsibPerm x
      simp only [List.count_append, List.count_cons, List.count_nil] at hsx ⊢; omega
    exact (hp.nodup_iff).mp hndMain
  have hnd5 := (List.nodup_append.mp hndFlat).1
  have h5 := List.nodup_cons.mp hnd5
  have h4 := List.nodup_cons.mp h5.2
  have h3 := List.nodup_cons.mp h4.2
  have h2 := List.nodup_cons.mp h3.2
  have hsibNeU : sib.addr ≠ uAddr := fun e => h5.1 (by simp [e])
  have hsibNeSep : sib.addr ≠ sep.addr := fun e => h5.1 (by simp [e])
  have hsibNePar : sib.addr ≠ parAddr := fun e => h5.1 (by simp [e])
  have hsibNeSLast : sib.addr ≠ sLast.addr := fun e => h5.1 (by simp [e])
  have huNeSep : uAddr ≠ sep.addr := fun e => h4.1 (by simp [e])
  have huNePar : uAddr ≠ parAddr := fun e => h4.1 (by simp [e])
  have huNeSLast : uAddr ≠ sLast.addr := fun e => h4.1 (by simp [e])
  have hsepNePar : sep.addr ≠ parAddr := fun e => h3.1 (by simp [e])
  have hsepNeSLast : sep.addr ≠ sLast.addr := fun e => h3.1 (by simp [e])
  have hparNeSLast : parAddr ≠ sLast.addr := fun e => h2.1 (by simp [e])
  have hndRest := (List.nodup_append.mp hndFlat).2.1
  have hndScLast : scLast.allAddrs.Nodup := (List.nodup_append.mp hndRest).2.1
  have hscLastNe5 : ∀ x ∈ ([sib.addr, uAddr, sep.addr, parAddr, sLast.addr] : List ℕ), x ≠ scLast.rootAddr :=
    fun x hx => nodup_ne_of_mem_lr hndFlat hx (by simp [hscLastIn])
  have hnotScLast : ∀ {a : ℕ},
      a ∈ outer.ctxAddrs ++ lIts'.map Item.addr ++ rIts.map Item.addr ++ sFront.map Item.addr ++
        scFront.flatMap NTree.allAddrs ++ lCs'.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++
        c.allAddrs →
      a ≠ scLast.rootAddr :=
    fun ha => (List.nodup_append.mp hndRest).2.2 _ ha scLast.rootAddr hscLastIn
  have hndCs : (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr).Nodup := by
    have hHge : k + 2 ≤ H := outer.height_le
    have hlevK : (ctx.underLevel (k + 1) uAddr c).Nodup := by
      have h1 := (List.nodup_append.mp hinv.hnodup).2.1
      exact (List.nodup_flatten.mp h1).1 _ (List.mem_map.mpr ⟨k + 1, List.mem_range.mpr (by omega), rfl⟩)
    have hlvEq : ctx.underLevel (k + 1) uAddr c =
        outer.leftLevel (k + 1) ++ (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr) ++
        outer.rightLevel (k + 1) := by
      have hfm : ∀ cs : List (NTree (k + 1)), cs.flatMap (NTree.levelAt (k + 1)) = cs.map NTree.rootAddr := by
        intro cs; induction cs with | nil => rfl | cons a as ih => simp only [List.flatMap_cons, List.map_cons, NTree.levelAt_self, ih]; rfl
      simp [ctx, NPath.underLevel, NPath.leftLevel, NPath.rightLevel, UnderFocus.levelAt, hfm, NTree.rootAddr, List.append_assoc]
    rw [hlvEq] at hlevK
    exact (List.nodup_append.mp (List.nodup_append.mp hlevK).1).2.1
  obtain ⟨⟨rPar, hlPar, hpPar, hc0Par, hc1Par, hc2Par, hc3Par, hi0Par, hi1Par, hi2Par⟩,
    hitsPar, hlchPar, hrchPar, houtSt⟩ := hinv.hctxNodes
  have hsepSt : ItemStored owned parAddr sep := hitsPar sep (by simp)
  have ⟨rSep, hlSep, _, _⟩ := hsepSt
  have hsibSt : sib.NodesStored owned parAddr := hlchPar sib (by simp)
  obtain ⟨⟨rSib, hlSib, hpSib, hc0Sib, hc1Sib, hc2Sib, hc3Sib, hi0Sib, hi1Sib, hi2Sib⟩, hitsSib, hchSib⟩ := hsibSt
  have hsLastSt : ItemStored owned sib.addr sLast := hitsSib sLast (by rw [hsibItems]; simp)
  have ⟨rSLast, hlSLast, _, _⟩ := hsLastSt
  have hscLastSt : scLast.NodesStored owned sib.addr := hchSib scLast (by rw [hscEq]; simp)
  obtain ⟨rScLast, hlScLast⟩ : ∃ r, owned.lookup scLast.rootAddr = some r := by
    cases k with | zero => obtain ⟨⟨r, hl, _⟩, _⟩ := hscLastSt; exact ⟨r, hl⟩ | succ _ => obtain ⟨⟨r, hl, _⟩, _, _⟩ := hscLastSt; exact ⟨r, hl⟩
  obtain ⟨⟨rU, hlU, hpU, hc0U, _, hc2U, hc3U, _, hi1U, hi2U⟩, hcSt⟩ := hinv.huNodes
  -- Step 1: pop `(sLast, scLast)` from `sib` (`reg6`), clearing its vacated slots!
  have hpop : ∃ (regP : Fin R → Word) (rSib' : Record),
      (Step.seq (.read reg6 item2Field reg20)
        (.ifEq reg20 rNull
          (Step.seqList [.copy reg19 reg8, .read reg6 child2Field reg9, .write reg6 item1Field rNull, .write reg6 child2Field rNull])
          (Step.seqList [.copy reg20 reg8, .read reg6 child3Field reg9, .write reg6 item2Field rNull, .write reg6 child3Field rNull]))).exec
        ⟨reg, owned ∪ frame⟩ = some ⟨regP, owned.insert sib.addr rSib' ∪ frame⟩ ∧
      (owned.insert sib.addr rSib').Disjoint frame ∧
      (owned.insert sib.addr rSib').keys = owned.keys ∧
      (∀ r, r ≠ reg20 → r ≠ reg8 → r ≠ reg9 → regP r = reg r) ∧
      regP reg8 = .ptr sLast.addr ∧ regP reg9 = .ptr scLast.rootAddr ∧
      rSib' parentField = .ptr parAddr ∧
      rSib' child0Field = optPtr (scFront[0]?.map NTree.rootAddr) ∧
      rSib' child1Field = optPtr (scFront[1]?.map NTree.rootAddr) ∧
      rSib' child2Field = optPtr (scFront[2]?.map NTree.rootAddr) ∧
      rSib' child3Field = optPtr (scFront[3]?.map NTree.rootAddr) ∧
      rSib' item0Field = optPtr (sFront[0]?.map Item.addr) ∧
      rSib' item1Field = optPtr (sFront[1]?.map Item.addr) ∧
      rSib' item2Field = optPtr (sFront[2]?.map Item.addr) ∧
      (∀ L, DLLAt owned L → DLLAt (owned.insert sib.addr rSib') L) := by
    have hsibNotF : sib.addr ∉ frame := fun hf => hinv.hdisj sib.addr (Finmap.mem_of_lookup_eq_some hlSib) hf
    rcases hsFrontLen with hlen1 | hlen2
    · obtain ⟨s0, hsF⟩ := List.length_eq_one_iff.mp hlen1
      obtain ⟨sc0, sc1, hscF⟩ := List.length_eq_two.mp (show scFront.length = 2 by omega)
      let reg1 := Function.update reg reg20 .nil
      have hstR : (Step.read reg6 item2Field reg20).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
        have h := Step.exec_read reg6 item2Field reg20 (s := ⟨reg, owned ∪ frame⟩) hreg6 (lookup_union_owned hlSib)
        rw [Store.put, hi2Sib, hsibItems, hsF] at h; simpa [reg1, optPtr] using h
      let reg2 := Function.update reg1 reg8 (.ptr sLast.addr)
      let reg3 := Function.update reg2 reg9 (.ptr scLast.rootAddr)
      have hstC : (Step.copy reg19 reg8).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
        have h19 : reg1 reg19 = .ptr sLast.addr := by
          dsimp only [reg1]; eval_upd; rw [hreg19, hsibItems, hsF]; rfl
        simp [Step.exec, Store.put, h19, reg2]
      have hstRC : (Step.read reg6 child2Field reg9).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ := by
        have h := Step.exec_read reg6 child2Field reg9 (s := ⟨reg2, owned ∪ frame⟩)
          (by dsimp only [reg2, reg1]; eval_upd; exact hreg6) (lookup_union_owned hlSib)
        rw [Store.put, hc2Sib, hscEq, hscF] at h; simpa [reg3, optPtr] using h
      let rS1 := Function.update rSib item1Field .nil
      let rS2 := Function.update rS1 child2Field .nil
      have hstW1 : (Step.write reg6 item1Field rNull).exec ⟨reg3, owned ∪ frame⟩ = some ⟨reg3, owned.insert sib.addr rS1 ∪ frame⟩ := by
        have h := exec_write_owned (b := reg6) (f := item1Field) (v := rNull) (reg := reg3)
          (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hreg6) hlSib hinv.hdisj
        have hv : reg3 rNull = .nil := by dsimp only [reg3, reg2, reg1]; eval_upd; exact hregNull
        rw [hv] at h; exact h
      have hstW2 : (Step.write reg6 child2Field rNull).exec ⟨reg3, owned.insert sib.addr rS1 ∪ frame⟩ =
          some ⟨reg3, owned.insert sib.addr rS2 ∪ frame⟩ := by
        have h := exec_write_owned (b := reg6) (f := child2Field) (v := rNull) (reg := reg3)
          (owned := owned.insert sib.addr rS1) (row := rS1)
          (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hreg6) (Finmap.lookup_insert _) (rows_disjoint_insert_left hinv.hdisj hsibNotF)
        have hv : reg3 rNull = .nil := by dsimp only [reg3, reg2, reg1]; eval_upd; exact hregNull
        rw [hv, rows_insert_same] at h; exact h
      refine ⟨reg3, rS2, Step.exec_seq hstR (Step.exec_ifEq_true
          (by dsimp only [reg1]; eval_upd; exact hregNull.symm)
          (Step.exec_seq hstC (Step.exec_seq hstRC (Step.exec_seq hstW1 hstW2)))),
        rows_disjoint_insert_left hinv.hdisj hsibNotF, keys_insert_of_lookup hlSib,
        fun r h20 h8 h9 => by dsimp only [reg3, reg2, reg1]; rw [Function.update_of_ne h9, Function.update_of_ne h8, Function.update_of_ne h20],
        by dsimp only [reg3, reg2]; eval_upd, by dsimp only [reg3]; eval_upd,
        by dsimp only [rS2, rS1]; eval_upd; exact hpSib,
        by dsimp only [rS2, rS1]; eval_upd; rw [hc0Sib, hscEq, hscF]; rfl,
        by dsimp only [rS2, rS1]; eval_upd; rw [hc1Sib, hscEq, hscF]; rfl,
        by dsimp only [rS2]; eval_upd; rw [hscF]; rfl,
        by dsimp only [rS2, rS1]; eval_upd; rw [hc3Sib, hscEq, hscF]; rfl,
        by dsimp only [rS2, rS1]; eval_upd; rw [hi0Sib, hsibItems, hsF]; rfl,
        by dsimp only [rS2, rS1]; eval_upd; rw [hsF]; rfl,
        by dsimp only [rS2, rS1]; eval_upd; rw [hi2Sib, hsibItems, hsF]; rfl,
        fun L hL => by
          have h1 := hL.congr_insert_struct hlSib (f := item1Field) (w := .nil) (by decide)
          have h2 := h1.congr_insert_struct (Finmap.lookup_insert _) (f := child2Field) (w := .nil) (by decide)
          rw [rows_insert_same] at h2; exact h2⟩
    · obtain ⟨s0, s1, hsF⟩ := List.length_eq_two.mp hlen2
      obtain ⟨sc0, sc1, sc2, hscF⟩ := List.length_eq_three.mp (show scFront.length = 3 by omega)
      let reg1 := Function.update reg reg20 (.ptr sLast.addr)
      have hstR : (Step.read reg6 item2Field reg20).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
        have h := Step.exec_read reg6 item2Field reg20 (s := ⟨reg, owned ∪ frame⟩) hreg6 (lookup_union_owned hlSib)
        rw [Store.put, hi2Sib, hsibItems, hsF] at h; simpa [reg1, optPtr] using h
      let reg2 := Function.update reg1 reg8 (.ptr sLast.addr)
      let reg3 := Function.update reg2 reg9 (.ptr scLast.rootAddr)
      have hstC : (Step.copy reg20 reg8).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
        have h20 : reg1 reg20 = .ptr sLast.addr := by dsimp only [reg1]; eval_upd
        simp [Step.exec, Store.put, h20, reg2]
      have hstRC : (Step.read reg6 child3Field reg9).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg3, owned ∪ frame⟩ := by
        have h := Step.exec_read reg6 child3Field reg9 (s := ⟨reg2, owned ∪ frame⟩)
          (by dsimp only [reg2, reg1]; eval_upd; exact hreg6) (lookup_union_owned hlSib)
        rw [Store.put, hc3Sib, hscEq, hscF] at h; simpa [reg3, optPtr] using h
      let rS1 := Function.update rSib item2Field .nil
      let rS2 := Function.update rS1 child3Field .nil
      have hstW1 : (Step.write reg6 item2Field rNull).exec ⟨reg3, owned ∪ frame⟩ = some ⟨reg3, owned.insert sib.addr rS1 ∪ frame⟩ := by
        have h := exec_write_owned (b := reg6) (f := item2Field) (v := rNull) (reg := reg3)
          (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hreg6) hlSib hinv.hdisj
        have hv : reg3 rNull = .nil := by dsimp only [reg3, reg2, reg1]; eval_upd; exact hregNull
        rw [hv] at h; exact h
      have hstW2 : (Step.write reg6 child3Field rNull).exec ⟨reg3, owned.insert sib.addr rS1 ∪ frame⟩ =
          some ⟨reg3, owned.insert sib.addr rS2 ∪ frame⟩ := by
        have h := exec_write_owned (b := reg6) (f := child3Field) (v := rNull) (reg := reg3)
          (owned := owned.insert sib.addr rS1) (row := rS1)
          (by dsimp only [reg3, reg2, reg1]; eval_upd; exact hreg6) (Finmap.lookup_insert _) (rows_disjoint_insert_left hinv.hdisj hsibNotF)
        have hv : reg3 rNull = .nil := by dsimp only [reg3, reg2, reg1]; eval_upd; exact hregNull
        rw [hv, rows_insert_same] at h; exact h
      refine ⟨reg3, rS2, Step.exec_seq hstR (Step.exec_ifEq_false
          (by change reg1 reg20 ≠ reg1 rNull
              have h20 : reg1 reg20 = .ptr sLast.addr := by dsimp only [reg1]; eval_upd
              have hN : reg1 rNull = .nil := by dsimp only [reg1]; eval_upd; exact hregNull
              rw [h20, hN]; simp)
          (Step.exec_seq hstC (Step.exec_seq hstRC (Step.exec_seq hstW1 hstW2)))),
        rows_disjoint_insert_left hinv.hdisj hsibNotF, keys_insert_of_lookup hlSib,
        fun r h20 h8 h9 => by dsimp only [reg3, reg2, reg1]; rw [Function.update_of_ne h9, Function.update_of_ne h8, Function.update_of_ne h20],
        by dsimp only [reg3, reg2]; eval_upd, by dsimp only [reg3]; eval_upd,
        by dsimp only [rS2, rS1]; eval_upd; exact hpSib,
        by dsimp only [rS2, rS1]; eval_upd; rw [hc0Sib, hscEq, hscF]; rfl,
        by dsimp only [rS2, rS1]; eval_upd; rw [hc1Sib, hscEq, hscF]; rfl,
        by dsimp only [rS2, rS1]; eval_upd; rw [hc2Sib, hscEq, hscF]; rfl,
        by dsimp only [rS2]; eval_upd; rw [hscF]; rfl,
        by dsimp only [rS2, rS1]; eval_upd; rw [hi0Sib, hsibItems, hsF]; rfl,
        by dsimp only [rS2, rS1]; eval_upd; rw [hi1Sib, hsibItems, hsF]; rfl,
        by dsimp only [rS2, rS1]; eval_upd; rw [hsF]; rfl,
        fun L hL => by
          have h1 := hL.congr_insert_struct hlSib (f := item2Field) (w := .nil) (by decide)
          have h2 := h1.congr_insert_struct (Finmap.lookup_insert _) (f := child3Field) (w := .nil) (by decide)
          rw [rows_insert_same] at h2; exact h2⟩
  obtain ⟨regP, rSib', hstPop, hd1, hk1, hregP_eq, hrP8, hrP9, hpSib', hc0Sib', hc1Sib', hc2Sib', hc3Sib',
    hi0Sib', hi1Sib', hi2Sib', hdll1⟩ := hpop
  let o1 := owned.insert sib.addr rSib'
  have hlU1 : o1.lookup uAddr = some rU := by rw [Finmap.lookup_insert_of_ne _ hsibNeU.symm]; exact hlU
  let regP1 := Function.update regP reg18 (.ptr c.rootAddr)
  have hstRU : (Step.read reg4 child0Field reg18).exec ⟨regP, o1 ∪ frame⟩ = some ⟨regP1, o1 ∪ frame⟩ := by
    have h := Step.exec_read reg4 child0Field reg18 (s := ⟨regP, o1 ∪ frame⟩)
      (by change regP reg4 = _; rw [hregP_eq reg4 (by decide) (by decide) (by decide)]; exact hreg4) (lookup_union_owned hlU1)
    rw [Store.put, hc0U] at h; exact h
  have huNotF : uAddr ∉ frame := fun hf => hinv.hdisj uAddr (Finmap.mem_of_lookup_eq_some hlU) hf
  let rU1 := Function.update rU child0Field (.ptr scLast.rootAddr)
  let rU2 := Function.update rU1 child1Field (.ptr c.rootAddr)
  let rU3 := Function.update rU2 item0Field (.ptr sep.addr)
  let o2 := o1.insert uAddr rU3
  have hd2 : o2.Disjoint frame := rows_disjoint_insert_left hd1 huNotF
  have hstWU : (Step.seqList [.write reg4 child0Field reg9, .write reg4 child1Field reg18, .write reg4 item0Field reg7]).exec
      ⟨regP1, o1 ∪ frame⟩ = some ⟨regP1, o2 ∪ frame⟩ := by
    have hr4 : regP1 reg4 = .ptr uAddr := by dsimp only [regP1]; eval_upd; rw [hregP_eq reg4 (by decide) (by decide) (by decide)]; exact hreg4
    have hr9 : regP1 reg9 = .ptr scLast.rootAddr := by dsimp only [regP1]; eval_upd; exact hrP9
    have hr18 : regP1 reg18 = .ptr c.rootAddr := by dsimp only [regP1]; eval_upd
    have hr7 : regP1 reg7 = .ptr sep.addr := by dsimp only [regP1]; eval_upd; rw [hregP_eq reg7 (by decide) (by decide) (by decide)]; exact hreg7
    refine Step.exec_seq (u := ⟨regP1, o1.insert uAddr rU1 ∪ frame⟩) ?_
      (Step.exec_seq (u := ⟨regP1, o1.insert uAddr rU2 ∪ frame⟩) ?_ ?_)
    · have h := exec_write_owned (b := reg4) (f := child0Field) (v := reg9) hr4 hlU1 hd1; rw [hr9] at h; exact h
    · have h := exec_write_owned (b := reg4) (f := child1Field) (v := reg18) (owned := o1.insert uAddr rU1) (row := rU1)
        hr4 (Finmap.lookup_insert _) (rows_disjoint_insert_left hd1 huNotF)
      rw [hr18, rows_insert_same] at h; exact h
    · have h := exec_write_owned (b := reg4) (f := item0Field) (v := reg7) (owned := o1.insert uAddr rU2) (row := rU2)
        hr4 (Finmap.lookup_insert _) (rows_disjoint_insert_left hd1 huNotF)
      rw [hr7, rows_insert_same] at h; exact h
  have hlSep2 : o2.lookup sep.addr = some rSep := by
    rw [Finmap.lookup_insert_of_ne _ huNeSep.symm, Finmap.lookup_insert_of_ne _ hsibNeSep.symm]; exact hlSep
  let rSep' := Function.update rSep parentField (.ptr uAddr)
  let o3 := o2.insert sep.addr rSep'
  have hd3 : o3.Disjoint frame := rows_disjoint_insert_left hd2 (fun hf => hinv.hdisj sep.addr (Finmap.mem_of_lookup_eq_some hlSep) hf)
  have hstWSep : (Step.write reg7 parentField reg4).exec ⟨regP1, o2 ∪ frame⟩ = some ⟨regP1, o3 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg7) (f := parentField) (v := reg4) (reg := regP1)
      (by dsimp only [regP1]; eval_upd; rw [hregP_eq reg7 (by decide) (by decide) (by decide)]; exact hreg7) hlSep2 hd2
    have hv : regP1 reg4 = .ptr uAddr := by dsimp only [regP1]; eval_upd; rw [hregP_eq reg4 (by decide) (by decide) (by decide)]; exact hreg4
    rw [hv] at h; exact h
  have hlScLast3 : o3.lookup scLast.rootAddr = some rScLast := by
    rw [Finmap.lookup_insert_of_ne _ (hscLastNe5 sep.addr (by simp)).symm,
      Finmap.lookup_insert_of_ne _ (hscLastNe5 uAddr (by simp)).symm,
      Finmap.lookup_insert_of_ne _ (hscLastNe5 sib.addr (by simp)).symm]; exact hlScLast
  let rScLast' := Function.update rScLast parentField (.ptr uAddr)
  let o3b := o3.insert scLast.rootAddr rScLast'
  have hd3b : o3b.Disjoint frame := rows_disjoint_insert_left hd3 (fun hf => hinv.hdisj scLast.rootAddr (Finmap.mem_of_lookup_eq_some hlScLast) hf)
  have hstIf : (Step.ifEq reg9 rNull .skip (.write reg9 parentField reg4)).exec ⟨regP1, o3 ∪ frame⟩ = some ⟨regP1, o3b ∪ frame⟩ := by
    apply Step.exec_ifEq_false (by
      change regP1 reg9 ≠ regP1 rNull
      have h9 : regP1 reg9 = .ptr scLast.rootAddr := by dsimp only [regP1]; eval_upd; exact hrP9
      have hN : regP1 rNull = .nil := by dsimp only [regP1]; eval_upd; rw [hregP_eq rNull (by decide) (by decide) (by decide)]; exact hregNull
      rw [h9, hN]; simp)
    have h := exec_write_owned (b := reg9) (f := parentField) (v := reg4) (reg := regP1)
      (by dsimp only [regP1]; eval_upd; exact hrP9) hlScLast3 hd3
    have hv : regP1 reg4 = .ptr uAddr := by dsimp only [regP1]; eval_upd; rw [hregP_eq reg4 (by decide) (by decide) (by decide)]; exact hreg4
    rw [hv] at h; exact h
  have hlPar3b : o3b.lookup parAddr = some rPar := by
    rw [Finmap.lookup_insert_of_ne _ (hscLastNe5 parAddr (by simp)),
      Finmap.lookup_insert_of_ne _ hsepNePar.symm, Finmap.lookup_insert_of_ne _ huNePar.symm,
      Finmap.lookup_insert_of_ne _ hsibNePar.symm]; exact hlPar
  obtain ⟨rPar', hstPar, hd4, hk4, hpPar', hc0Par', hc1Par', hc2Par', hc3Par', hi0Par', hi1Par', hi2Par', hdllPar', hagPar'⟩ :=
    writeParItemSlot_exec (sLast := sLast) (reg := regP1) hlenL' hhi hndCs hd3b hlPar3b hi0Par hi1Par hi2Par
      (by dsimp only [regP1]; eval_upd; rw [hregP_eq reg4 (by decide) (by decide) (by decide)]; exact hreg4)
      (by dsimp only [regP1]; eval_upd; rw [hregP_eq reg5 (by decide) (by decide) (by decide)]; exact hreg5)
      (by dsimp only [regP1]; eval_upd; exact hrP8)
      (by dsimp only [regP1]; eval_upd; rw [hregP_eq reg11 (by decide) (by decide) (by decide)]; exact hreg11)
      (by dsimp only [regP1]; eval_upd; rw [hregP_eq reg12 (by decide) (by decide) (by decide)]; exact hreg12)
  let o4 := o3b.insert parAddr rPar'
  have hlSLast4 : o4.lookup sLast.addr = some rSLast := by
    rw [Finmap.lookup_insert_of_ne _ hparNeSLast.symm, Finmap.lookup_insert_of_ne _ (hscLastNe5 sLast.addr (by simp)),
      Finmap.lookup_insert_of_ne _ hsepNeSLast.symm, Finmap.lookup_insert_of_ne _ huNeSLast.symm,
      Finmap.lookup_insert_of_ne _ hsibNeSLast.symm]; exact hlSLast
  let rSLast' := Function.update rSLast parentField (.ptr parAddr)
  let o5 := o4.insert sLast.addr rSLast'
  have hd5 : o5.Disjoint frame := rows_disjoint_insert_left hd4 (fun hf => hinv.hdisj sLast.addr (Finmap.mem_of_lookup_eq_some hlSLast) hf)
  have hstWSLast : (Step.write reg8 parentField reg5).exec ⟨regP1, o4 ∪ frame⟩ = some ⟨regP1, o5 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg8) (f := parentField) (v := reg5) (reg := regP1)
      (by dsimp only [regP1]; eval_upd; exact hrP8) hlSLast4 hd4
    have hv : regP1 reg5 = .ptr parAddr := by dsimp only [regP1]; eval_upd; rw [hregP_eq reg5 (by decide) (by decide) (by decide)]; exact hreg5
    rw [hv] at h; exact h
  let regF := Function.update regP1 reg4 .nil
  have hstClr : (Step.clear reg4).exec ⟨regP1, o5 ∪ frame⟩ = some ⟨regF, o5 ∪ frame⟩ := by
    simp [Step.exec, Store.put, regF]
  -- Construct updated tree!
  let sibNew : NTree (k + 1) := ⟨sib.addr, sFront, scFront, List.length_pos_of_ne_nil hsFrontNe,
    by rcases hsFrontLen with h | h <;> omega, hscFrontLen⟩
  let uNew : NTree (k + 1) := ⟨uAddr, [sep], [scLast, c], by simp, by simp, by simp⟩
  let parNew : NTree (k + 2) := ⟨parAddr, lIts' ++ [sLast] ++ rIts, lCs' ++ [sibNew, uNew] ++ rCs,
    by simp; omega, by simp at hhi ⊢; omega, by simp [hlenL', hlenR]; omega⟩
  let newTree : NTree H := outer.plug parNew
  have hcreditLe : newTree.credit ≤ underCredit ctx c + 2 := by
    rw [outer.plug_credit parNew]
    have hsibCr : degreeCredit (sFront.length + 1) ≤ 1 := by
      rcases hsFrontLen with h | h <;> simp [h, degreeCredit]
    have hparCr : degreeCredit ((lIts' ++ [sLast] ++ rIts).length + 1) =
        degreeCredit ((lIts' ++ [sep]).length + rIts.length + 1) := by congr 1; simp; omega
    change outer.credit + (degreeCredit ((lIts' ++ [sLast] ++ rIts).length + 1) +
      ((lCs' ++ [sibNew, uNew] ++ rCs).map NTree.credit).sum) ≤
      (degreeCredit ((lIts' ++ [sep]).length + rIts.length + 1) +
        ((lCs' ++ [sib]).map NTree.credit).sum + (rCs.map NTree.credit).sum + outer.credit) + c.credit + 2
    rw [hparCr]
    have hsibOld : sib.credit = degreeCredit (sib.items.length + 1) + (scFront.map NTree.credit).sum + scLast.credit := by
      change degreeCredit (sib.items.length + 1) + (sib.children.map NTree.credit).sum = _
      rw [hscEq]; simp [List.map_append, List.sum_append, Nat.add_assoc]
    have hsibN : sibNew.credit = degreeCredit (sFront.length + 1) + (scFront.map NTree.credit).sum := rfl
    have huN : uNew.credit = 1 + scLast.credit + c.credit := by
      change degreeCredit 2 + (scLast.credit + (c.credit + 0)) = _
      have : degreeCredit 2 = 1 := rfl; omega
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
      hsibOld, hsibN, huN]
    omega
  have hinOrd : newTree.inOrder = items := by
    rw [← hinv.hitems, outer.plug_inOrder parNew]
    have hsibIn : sib.inOrder = sibNew.inOrder ++ [sLast] ++ scLast.inOrder := by
      change interleave (sib.children.map NTree.inOrder) sib.items = _
      rw [hscEq, hsibItems]
      rcases hsFrontLen with hlen1 | hlen2
      · obtain ⟨s0, hsF⟩ := List.length_eq_one_iff.mp hlen1
        obtain ⟨sc0, sc1, hscF⟩ := List.length_eq_two.mp (show scFront.length = 2 by omega)
        simp [hsF, hscF, sibNew, NTree.inOrder, interleave, List.append_assoc]
      · obtain ⟨s0, s1, hsF⟩ := List.length_eq_two.mp hlen2
        obtain ⟨sc0, sc1, sc2, hscF⟩ := List.length_eq_three.mp (show scFront.length = 3 by omega)
        simp [hsF, hscF, sibNew, NTree.inOrder, interleave, List.append_assoc]
    have hparIn : parNew.inOrder =
        interleavePrefix (lCs'.map NTree.inOrder) lIts' ++ sibNew.inOrder ++ [sLast] ++
        (scLast.inOrder ++ [sep] ++ c.inOrder) ++ interleaveSuffix rIts (rCs.map NTree.inOrder) := by
      change interleave ((lCs' ++ [sibNew, uNew] ++ rCs).map NTree.inOrder) (lIts' ++ [sLast] ++ rIts) = _
      have hcEq : lCs' ++ [sibNew, uNew] ++ rCs = lCs' ++ [sibNew] ++ (uNew :: rCs) := by simp [List.append_assoc]
      have hiEq : lIts' ++ [sLast] ++ rIts = lIts' ++ (sLast :: rIts) := by simp [List.append_assoc]
      rw [hcEq, hiEq, List.map_append, List.map_append, List.map_singleton, List.map_cons]
      have h1 := interleave_split (lCs'.map NTree.inOrder) lIts' sibNew.inOrder (sLast :: rIts) (uNew.inOrder :: rCs.map NTree.inOrder)
        (by simp [hlenL']) (by simp [hlenR])
      rw [h1]
      have huIn : uNew.inOrder = scLast.inOrder ++ [sep] ++ c.inOrder := by
        simp [uNew, NTree.inOrder, interleave, List.append_assoc]
      simp [huIn, interleaveSuffix, List.append_assoc]
    have hctxIn : ctx.underItems c =
        outer.leftInOrder ++ (interleavePrefix (lCs'.map NTree.inOrder) lIts' ++ sib.inOrder ++ [sep]) ++
        c.inOrder ++ interleaveSuffix rIts (rCs.map NTree.inOrder) ++ outer.rightInOrder := by
      simp only [ctx, NPath.underItems, NPath.leftInOrder, NPath.rightInOrder, UnderFocus.inOrder,
        List.map_append, List.map_singleton]
      rw [interleavePrefix_append_one (lCs'.map NTree.inOrder) lIts' sib.inOrder sep (by simp [hlenL'])]
      simp [List.append_assoc]
    rw [hparIn, hctxIn, hsibIn]; simp [List.append_assoc]
  have hlevEq : ∀ d ≤ H, newTree.levelAt d = ctx.underLevel d uAddr c := by
    intro d _
    by_cases hle : d ≤ k + 1
    · rw [outer.plug_levelAt_le parNew (by omega)]
      by_cases heq : d = k + 1
      · subst heq
        have hparLv : parNew.levelAt (k + 1) = lCs'.flatMap (NTree.levelAt (k + 1)) ++ [sib.addr, uAddr] ++ rCs.flatMap (NTree.levelAt (k + 1)) := by
          change (if k + 1 = k + 2 then _ else (lCs' ++ [sibNew, uNew] ++ rCs).flatMap (NTree.levelAt (k + 1))) = _
          simp only [show k + 1 ≠ k + 2 by omega, ↓reduceIte, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, NTree.levelAt_self, List.append_nil]
          simp [sibNew, uNew, NTree.rootAddr, List.append_assoc]
        rw [hparLv]
        simp [ctx, NPath.underLevel, NPath.leftLevel, NPath.rightLevel, UnderFocus.levelAt,
          List.flatMap_append, NTree.levelAt_self, NTree.rootAddr, List.append_assoc]
      · have hne1 : d ≠ k + 2 := by omega
        have hsibLv : sib.levelAt d = scFront.flatMap (NTree.levelAt d) ++ scLast.levelAt d := by
          change (if d = k + 1 then _ else sib.children.flatMap (NTree.levelAt d)) = _
          rw [hscEq]; simp [heq, List.flatMap_append]
        have hparLv : parNew.levelAt d = lCs'.flatMap (NTree.levelAt d) ++ (scFront.flatMap (NTree.levelAt d) ++ scLast.levelAt d) ++
            c.levelAt d ++ rCs.flatMap (NTree.levelAt d) := by
          change (if d = k + 2 then _ else (lCs' ++ [sibNew, uNew] ++ rCs).flatMap (NTree.levelAt d)) = _
          simp only [hne1, ↓reduceIte, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have hsN : sibNew.levelAt d = scFront.flatMap (NTree.levelAt d) := by
            change (if d = k + 1 then _ else scFront.flatMap (NTree.levelAt d)) = _; simp [heq]
          have huN : uNew.levelAt d = scLast.levelAt d ++ c.levelAt d := by
            change (if d = k + 1 then _ else [scLast, c].flatMap (NTree.levelAt d)) = _; simp [heq]
          rw [hsN, huN]; simp [List.append_assoc]
        rw [hparLv]
        simp only [ctx, NPath.underLevel, hle, ↓reduceIte, NPath.leftLevel, NPath.rightLevel,
          UnderFocus.levelAt, heq, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hsibLv, List.append_assoc]
    · by_cases heq : d = k + 2
      · subst heq
        rw [outer.plug_levelAt_le parNew le_rfl, NTree.levelAt_self parNew]
        simp [parNew, NTree.rootAddr, ctx, NPath.underLevel, NPath.upperLevel]
      · rw [outer.plug_levelAt_gt parNew (by omega)]
        simp [ctx, NPath.underLevel, NPath.upperLevel, hle, heq]
  have hallPerm : newTree.allAddrs.Perm (ctx.underAllAddrs uAddr c) := by
    have h1 : newTree.allAddrs = newTree.inOrder.map Item.addr ++
        ((List.range (H + 1)).map (fun d => newTree.levelAt d)).flatten := by
      simp [NTree.allAddrs, NTree.allItemAddrs, NTree.allNodeAddrs, NTree.nodeLevels]
    rw [h1, hinOrd, ← hinv.hitems]
    have hmapEq : (List.range (H + 1)).map (fun d => newTree.levelAt d) =
        (List.range (H + 1)).map (fun d => ctx.underLevel d uAddr c) :=
      List.map_congr_left (fun d hd => hlevEq d (Nat.lt_succ_iff.mp (List.mem_range.mp hd)))
    rw [hmapEq]; exact List.Perm.refl _
  have hkeys5 : o5.keys = newTree.allAddrs.toFinset := by
    rw [keys_insert_of_lookup hlSLast4, hk4, keys_insert_of_lookup hlScLast3, keys_insert_of_lookup hlSep2,
      keys_insert_of_lookup hlU1, hk1, hinv.hkeys]
    ext x; simp only [List.mem_toFinset]; exact hallPerm.mem_iff.symm
  have hagAll : ∀ a, a ≠ sib.addr → a ≠ uAddr → a ≠ sep.addr → a ≠ scLast.rootAddr → a ≠ parAddr → a ≠ sLast.addr →
      AgreeStruct owned o5 a := fun a hasib hau hasep hascL hapar hasL =>
    agreeStruct_trans (agreeStruct_insert_ne hasib)
      (agreeStruct_trans (agreeStruct_insert_ne hau)
        (agreeStruct_trans (agreeStruct_insert_ne hasep)
          (agreeStruct_trans (agreeStruct_insert_ne hascL)
            (agreeStruct_trans (hagPar' a hapar) (agreeStruct_insert_ne hasL)))))
  have hparChEq : ∀ j : ℕ,
      (List.map NTree.rootAddr (lCs' ++ [sib]) ++ [uAddr] ++ List.map NTree.rootAddr rCs)[j]? =
        parNew.children[j]?.map NTree.rootAddr := fun j => by
    rw [← List.getElem?_map]; congr 1
    simp [parNew, sibNew, uNew, NTree.rootAddr, List.map_append, List.append_assoc]; rfl
  have hnodes5 : newTree.NodesStored o5 newTree.rootAddr := by
    rw [outer.plug_rootAddr parNew, NPath.NodesStored_plug]
    refine ⟨houtSt.congr_ctxAddrs (fun a ha => hagAll a
      (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
      (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
      (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
      (hnotScLast (by simp [ha]))
      (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
      (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm), ?_⟩
    refine ⟨⟨rPar', by rw [Finmap.lookup_insert_of_ne _ hparNeSLast]; exact Finmap.lookup_insert _,
      (hpPar'.trans hpPar).trans rfl,
      hc0Par'.trans (hc0Par.trans (by rw [hparChEq 0])),
      hc1Par'.trans (hc1Par.trans (by rw [hparChEq 1])),
      hc2Par'.trans (hc2Par.trans (by rw [hparChEq 2])),
      hc3Par'.trans (hc3Par.trans (by rw [hparChEq 3])),
      hi0Par', hi1Par', hi2Par'⟩, ?_, ?_⟩
    · intro it hit
      simp only [parNew, List.mem_append, List.mem_singleton] at hit
      rcases hit with (hL | hEq) | hR
      · have hitMem : it.addr ∈ lIts'.map Item.addr := List.mem_map.mpr ⟨it, hL, rfl⟩
        exact (hitsPar it (by simp [hL])).congr (hagAll it.addr
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (hnotScLast (by simp [hitMem]))
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm)
      · subst it
        have hsLSt4 : ItemStored o4 sib.addr sLast := hsLastSt.congr
          (agreeStruct_trans (agreeStruct_insert_ne hsibNeSLast.symm)
            (agreeStruct_trans (agreeStruct_insert_ne huNeSLast.symm)
              (agreeStruct_trans (agreeStruct_insert_ne hsepNeSLast.symm)
                (agreeStruct_trans (agreeStruct_insert_ne (hscLastNe5 sLast.addr (by simp)))
                  (hagPar' sLast.addr hparNeSLast.symm)))))
        exact hsLSt4.reparent hlSLast4
      · have hitMem : it.addr ∈ rIts.map Item.addr := List.mem_map.mpr ⟨it, hR, rfl⟩
        exact (hitsPar it (by simp [hR])).congr (hagAll it.addr
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (hnotScLast (by simp [hitMem]))
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm)
    · intro ch hch
      simp only [parNew, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hch
      rcases hch with (hL | hEq | hEq) | hR
      · exact (hlchPar ch (by simp [hL])).congr (fun a ha =>
          have haMem : a ∈ lCs'.flatMap NTree.allAddrs := List.mem_flatMap.mpr ⟨ch, hL, ha⟩
          hagAll a
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
            (hnotScLast (by simp [haMem]))
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm)
      · subst ch
        refine ⟨⟨rSib', by
            rw [Finmap.lookup_insert_of_ne _ hsibNeSLast, Finmap.lookup_insert_of_ne _ hsibNePar,
              Finmap.lookup_insert_of_ne _ (hscLastNe5 sib.addr (by simp)),
              Finmap.lookup_insert_of_ne _ hsibNeSep, Finmap.lookup_insert_of_ne _ hsibNeU]; exact Finmap.lookup_insert _,
          hpSib', hc0Sib', hc1Sib', hc2Sib', hc3Sib', hi0Sib', hi1Sib', hi2Sib'⟩, ?_, ?_⟩
        · intro it hit
          have hitMem : it.addr ∈ sFront.map Item.addr := List.mem_map.mpr ⟨it, hit, rfl⟩
          exact (hitsSib it (by rw [hsibItems]; exact List.mem_append_left _ hit)).congr (hagAll it.addr
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (hnotScLast (by simp [hitMem]))
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm)
        · intro ch' hch'
          exact (hchSib ch' (by rw [hscEq]; exact List.mem_append_left _ hch')).congr (fun a ha =>
            have haMem : a ∈ scFront.flatMap NTree.allAddrs := List.mem_flatMap.mpr ⟨ch', hch', ha⟩
            hagAll a
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (hnotScLast (by simp [haMem]))
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm)
      · subst ch
        refine ⟨⟨rU3, by
            rw [Finmap.lookup_insert_of_ne _ huNeSLast, Finmap.lookup_insert_of_ne _ huNePar,
              Finmap.lookup_insert_of_ne _ (hscLastNe5 uAddr (by simp)),
              Finmap.lookup_insert_of_ne _ huNeSep]; exact Finmap.lookup_insert _,
          by dsimp only [rU3, rU2, rU1]; eval_upd; exact hpU,
          by dsimp only [rU3, rU2, rU1]; eval_upd; rfl,
          by dsimp only [rU3, rU2]; eval_upd; rfl,
          by dsimp only [rU3, rU2, rU1]; eval_upd; exact hc2U,
          by dsimp only [rU3, rU2, rU1]; eval_upd; exact hc3U,
          by dsimp only [rU3]; eval_upd; rfl,
          by dsimp only [rU3, rU2, rU1]; eval_upd; exact hi1U,
          by dsimp only [rU3, rU2, rU1]; eval_upd; exact hi2U⟩, ?_, ?_⟩
        · intro it hit
          have hEqI : it = sep := by simpa [uNew] using hit
          subst it
          have hsepSt2 : ItemStored o2 parAddr sep := hsepSt.congr
            (agreeStruct_trans (agreeStruct_insert_ne hsibNeSep.symm) (agreeStruct_insert_ne huNeSep.symm))
          exact (hsepSt2.reparent hlSep2).congr
            (agreeStruct_trans (agreeStruct_insert_ne (hscLastNe5 sep.addr (by simp)))
              (agreeStruct_trans (hagPar' sep.addr hsepNePar) (agreeStruct_insert_ne hsepNeSLast)))
        · intro ch' hch'
          rcases List.mem_cons.mp hch' with hEq' | hch''
          · subst ch'
            have hscLSt3 : scLast.NodesStored o3 sib.addr := hscLastSt.congr (fun a ha =>
              agreeStruct_trans
                (agreeStruct_insert_ne (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
                (agreeStruct_trans
                  (agreeStruct_insert_ne (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
                  (agreeStruct_insert_ne (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)))
            exact (hscLSt3.reparent hndScLast hlScLast3).congr (fun a ha =>
              agreeStruct_trans
                (hagPar' a (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
                (agreeStruct_insert_ne (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm))
          · have hEq' : ch' = c := by simpa using hch''
            subst ch'
            exact hcSt.congr (fun a ha => hagAll a
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
              (hnotScLast (by simp [ha]))
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
      · exact (hrchPar ch hR).congr (fun a ha =>
          have haMem : a ∈ rCs.flatMap NTree.allAddrs := List.mem_flatMap.mpr ⟨ch, hR, ha⟩
          hagAll a
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
            (hnotScLast (by simp [haMem]))
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm)
  have hdllKeep : ∀ L, DLLAt owned L → DLLAt o5 L := fun L hL => by
    have h1 := hdll1 L hL
    have h2 := h1.congr_insert_struct hlU1 (f := child0Field) (w := .ptr scLast.rootAddr) (by decide)
    have h2b := h2.congr_insert_struct (Finmap.lookup_insert _) (f := child1Field) (w := .ptr c.rootAddr) (by decide)
    rw [rows_insert_same] at h2b
    have h2c := h2b.congr_insert_struct (Finmap.lookup_insert _) (f := item0Field) (w := .ptr sep.addr) (by decide)
    rw [rows_insert_same] at h2c
    have h3 := h2c.congr_insert_struct (a := sep.addr) (f := parentField) (w := .ptr uAddr) hlSep2 (by decide)
    have h3b := h3.congr_insert_struct (a := scLast.rootAddr) (f := parentField) (w := .ptr uAddr) hlScLast3 (by decide)
    have h4 := hdllPar' L h3b
    exact h4.congr_insert_struct hlSLast4 (by decide)
  refine ⟨⟨regF, o5 ∪ frame⟩, ?_, .inl ⟨newTree.rootAddr, newTree.credit, o5, rfl, hd5,
    by dsimp only [regF, regP1]; eval_upd; rw [hregP_eq rRoot (by decide) (by decide) (by decide), hregRoot, outer.plug_rootAddr parNew]; rfl,
    by dsimp only [regF, regP1]; eval_upd; rw [hregP_eq rNull (by decide) (by decide) (by decide)]; exact hregNull,
    by dsimp only [regF]; eval_upd,
    ⟨H, newTree, rfl, hinOrd, (hallPerm.nodup_iff).mpr hinv.hnodup, hinv.hsorted, hkeys5,
      hnodes5, hdllKeep _ (hinOrd ▸ hinv.hdllI), fun d hd => hlevEq d hd ▸ hdllKeep _ (hinv.hdllN d hd), rfl⟩,
    hcreditLe⟩⟩
  · have hpop' := hstPop
    simp only [Step.exec, Option.bind_eq_some_iff] at hpop'
    rcases hpop' with ⟨u1, hu1, hu2⟩
    have hwu' := hstWU
    simp only [Step.seqList, Step.exec, Option.bind_eq_some_iff] at hwu'
    rcases hwu' with ⟨w1, hw1, w2, hw2, hw3⟩
    exact Step.exec_seq hu1 (Step.exec_seq hu2 (Step.exec_seq hstRU (Step.exec_seq hw1
      (Step.exec_seq hw2 (Step.exec_seq hw3 (Step.exec_seq hstWSep (Step.exec_seq hstIf
        (Step.exec_seq hstPar (Step.exec_seq hstWSLast hstClr)))))))))

theorem fuseLeftStep_exec_zero {H parAddr uAddr : ℕ}
    {lIts' rIts : List Item} {sep : Item} {lCs' rCs : List (NTree 0)} {sib : NTree 0}
    {hlenL : (lCs' ++ [sib]).length = (lIts' ++ [sep]).length}
    {hlenR : rCs.length = rIts.length}
    {hlo : 1 ≤ (lIts' ++ [sep]).length + rIts.length}
    {hhi : (lIts' ++ [sep]).length + rIts.length ≤ 3}
    {outer : NPath 1 H}
    {items : List Item} {owned frame : Rows} {reg0 reg : Fin R → Word}
    {s0 : Item}
    (hinv : UnderInv (.up parAddr (lIts' ++ [sep]) rIts (lCs' ++ [sib]) rCs hlenL hlenR hlo hhi outer)
      uAddr () items owned ⟨reg0, owned ∪ frame⟩ frame)
    (hsibItems : sib.items = [s0])
    (hregRoot : reg rRoot = .ptr (outer.rootOf parAddr))
    (hregNull : reg rNull = .nil)
    (hreg4 : reg reg4 = .ptr uAddr)
    (hreg5 : reg reg5 = .ptr parAddr)
    (hreg6 : reg reg6 = .ptr sib.addr)
    (hreg7 : reg reg7 = .ptr sep.addr)
    (hreg10 : reg reg10 = optPtr (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr)[0]?)
    (hreg11 : reg reg11 = optPtr (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr)[1]?)
    (hreg12 : reg reg12 = optPtr (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr)[2]?)
    (hreg13 : reg reg13 = optPtr (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr)[3]?)
    (hreg15 : reg reg15 = optPtr ((lIts' ++ [sep] ++ rIts)[0]?.map Item.addr))
    (hreg16 : reg reg16 = optPtr ((lIts' ++ [sep] ++ rIts)[1]?.map Item.addr))
    (hreg17 : reg reg17 = optPtr ((lIts' ++ [sep] ++ rIts)[2]?.map Item.addr)) :
    ∃ t, fuseLeftStep.exec ⟨reg, owned ∪ frame⟩ = some t ∧
      RepairStepPost H items
        (underCredit (.up parAddr (lIts' ++ [sep]) rIts (lCs' ++ [sib]) rCs hlenL hlenR hlo hhi outer) ())
        t frame := by
  let ctx : NPath 0 H := NPath.up parAddr (lIts' ++ [sep]) rIts (lCs' ++ [sib]) rCs hlenL hlenR hlo hhi outer
  have hlenL' : lCs'.length = lIts'.length := by simp at hlenL; exact hlenL
  have hctxPerm : (ctx.underAllAddrs uAddr ()).Perm
      (outer.ctxAddrs ++ [parAddr, sep.addr] ++ lIts'.map Item.addr ++ rIts.map Item.addr ++
        sib.allAddrs ++ lCs'.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++ [uAddr]) := by
    refine (ctx.ctxAddrs_under_perm uAddr ()).trans ?_
    refine ((NPath.ctxAddrs_up_perm parAddr (lIts' ++ [sep]) rIts (lCs' ++ [sib]) rCs hlenL hlenR hlo hhi outer).append_right _).trans ?_
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, UnderFocus.allAddrs]
    rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hndMain := (hctxPerm.nodup_iff).mp hinv.hnodup
  have hsibPerm : sib.allAddrs.Perm [sib.addr, s0.addr] := by simpa [hsibItems] using NTree.allAddrs_leaf_perm sib
  have hndFlat : ([sib.addr, sep.addr, uAddr, parAddr, s0.addr] ++
      (outer.ctxAddrs ++ lIts'.map Item.addr ++ rIts.map Item.addr ++
        lCs'.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs)).Nodup := by
    have hp : (outer.ctxAddrs ++ [parAddr, sep.addr] ++ lIts'.map Item.addr ++ rIts.map Item.addr ++
        sib.allAddrs ++ lCs'.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++ [uAddr]).Perm
        ([sib.addr, sep.addr, uAddr, parAddr, s0.addr] ++
          (outer.ctxAddrs ++ lIts'.map Item.addr ++ rIts.map Item.addr ++
            lCs'.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs)) := by
      rw [List.perm_iff_count]; intro x
      have hsx := List.perm_iff_count.mp hsibPerm x
      simp only [List.count_append, List.count_cons, List.count_nil] at hsx ⊢; omega
    exact (hp.nodup_iff).mp hndMain
  have hnd5 := (List.nodup_append.mp hndFlat).1
  have h5 := List.nodup_cons.mp hnd5
  have h4 := List.nodup_cons.mp h5.2
  have h3 := List.nodup_cons.mp h4.2
  have h2 := List.nodup_cons.mp h3.2
  have hsibNeSep : sib.addr ≠ sep.addr := fun e => h5.1 (by simp [e])
  have hsibNeU : sib.addr ≠ uAddr := fun e => h5.1 (by simp [e])
  have hsibNePar : sib.addr ≠ parAddr := fun e => h5.1 (by simp [e])
  have hsibNeS0 : sib.addr ≠ s0.addr := fun e => h5.1 (by simp [e])
  have hsepNeU : sep.addr ≠ uAddr := fun e => h4.1 (by simp [e])
  have hsepNePar : sep.addr ≠ parAddr := fun e => h4.1 (by simp [e])
  have hsepNeS0 : sep.addr ≠ s0.addr := fun e => h4.1 (by simp [e])
  have huNePar : uAddr ≠ parAddr := fun e => h3.1 (by simp [e])
  have huNeS0 : uAddr ≠ s0.addr := fun e => h3.1 (by simp [e])
  have hparNeS0 : parAddr ≠ s0.addr := fun e => h2.1 (by simp [e])
  have hndCs : (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr).Nodup := by
    have hlev0 : (ctx.underLevel 0 uAddr ()).Nodup := by
      have h1 := (List.nodup_append.mp hinv.hnodup).2.1
      exact (List.nodup_flatten.mp h1).1 _ (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩)
    have hlvEq : ctx.underLevel 0 uAddr () =
        outer.leftLevel 0 ++ (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr) ++ outer.rightLevel 0 := by
      have hfm : ∀ cs : List (NTree 0), cs.flatMap (NTree.levelAt 0) = cs.map NTree.rootAddr := by
        intro cs; induction cs with | nil => rfl | cons a as ih => simp only [List.flatMap_cons, List.map_cons, ih]; rfl
      simp [ctx, NPath.underLevel, NPath.leftLevel, NPath.rightLevel, UnderFocus.levelAt, hfm, NTree.rootAddr, List.append_assoc]
    rw [hlvEq] at hlev0
    exact (List.nodup_append.mp (List.nodup_append.mp hlev0).1).2.1
  obtain ⟨⟨rPar, hlPar, hpPar, _⟩, hitsPar, hlchPar, hrchPar, houtSt⟩ := hinv.hctxNodes
  have hsepSt : ItemStored owned parAddr sep := hitsPar sep (by simp)
  have ⟨rSep, hlSep, _, _⟩ := hsepSt
  have hsibSt : sib.NodesStored owned parAddr := hlchPar sib (by simp)
  obtain ⟨⟨rSib, hlSib, hpSib, hc0Sib, hc1Sib, _, hc3Sib, hi0Sib, _, hi2Sib⟩, hitsSib⟩ := hsibSt
  have hs0St : ItemStored owned sib.addr s0 := hitsSib s0 (by rw [hsibItems]; simp)
  obtain ⟨rU, hlU, _, hc0U, _⟩ := hinv.huNodes
  -- Step 1: read `u.child0` into `reg18` (`.nil`), update `sib` and `sep`!
  let reg1 := Function.update reg reg18 .nil
  have hstR1 : (Step.read reg4 child0Field reg18).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
    have h := Step.exec_read reg4 child0Field reg18 (s := ⟨reg, owned ∪ frame⟩) hreg4 (lookup_union_owned hlU)
    rw [Store.put, hc0U] at h; exact h
  have hsibNotF : sib.addr ∉ frame := fun hf => hinv.hdisj sib.addr (Finmap.mem_of_lookup_eq_some hlSib) hf
  let rSib1 := Function.update rSib item1Field (.ptr sep.addr)
  let rSib2 := Function.update rSib1 child2Field .nil
  let o1 := owned.insert sib.addr rSib1
  let o2 := owned.insert sib.addr rSib2
  have hd1 : o1.Disjoint frame := rows_disjoint_insert_left hinv.hdisj hsibNotF
  have hd2 : o2.Disjoint frame := rows_disjoint_insert_left hinv.hdisj hsibNotF
  have hstW1 : (Step.write reg6 item1Field reg7).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg1, o1 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg6) (f := item1Field) (v := reg7) (reg := reg1)
      (by dsimp only [reg1]; eval_upd; exact hreg6) hlSib hinv.hdisj
    have hv : reg1 reg7 = .ptr sep.addr := by dsimp only [reg1]; eval_upd; exact hreg7
    rw [hv] at h; exact h
  have hstW2 : (Step.write reg6 child2Field reg18).exec ⟨reg1, o1 ∪ frame⟩ = some ⟨reg1, o2 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg6) (f := child2Field) (v := reg18) (reg := reg1) (owned := o1) (row := rSib1)
      (by dsimp only [reg1]; eval_upd; exact hreg6) (Finmap.lookup_insert _) hd1
    have hv : reg1 reg18 = .nil := by dsimp only [reg1]; eval_upd
    rw [hv, rows_insert_same] at h; exact h
  have hlSep2 : o2.lookup sep.addr = some rSep := by rw [Finmap.lookup_insert_of_ne _ hsibNeSep.symm]; exact hlSep
  let rSep' := Function.update rSep parentField (.ptr sib.addr)
  let o3 := o2.insert sep.addr rSep'
  have hd3 : o3.Disjoint frame := rows_disjoint_insert_left hd2 (fun hf => hinv.hdisj sep.addr (Finmap.mem_of_lookup_eq_some hlSep) hf)
  have hstW3 : (Step.write reg7 parentField reg6).exec ⟨reg1, o2 ∪ frame⟩ = some ⟨reg1, o3 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg7) (f := parentField) (v := reg6) (reg := reg1)
      (by dsimp only [reg1]; eval_upd; exact hreg7) hlSep2 hd2
    have hv : reg1 reg6 = .ptr sib.addr := by dsimp only [reg1]; eval_upd; exact hreg6
    rw [hv] at h; exact h
  have hstIf : (Step.ifEq reg18 rNull .skip (.write reg18 parentField reg6)).exec ⟨reg1, o3 ∪ frame⟩ = some ⟨reg1, o3 ∪ frame⟩ :=
    Step.exec_ifEq_true (by dsimp only [reg1]; eval_upd; exact hregNull.symm) (Step.exec_skip _)
  have hdll3 : ∀ L, DLLAt owned L → DLLAt o3 L := fun L hL => by
    have h1 := hL.congr_insert_struct hlSib (f := item1Field) (w := .ptr sep.addr) (by decide)
    have h2 := h1.congr_insert_struct (Finmap.lookup_insert _) (f := child2Field) (w := .nil) (by decide)
    rw [rows_insert_same] at h2
    exact h2.congr_insert_struct (a := sep.addr) (f := parentField) (w := .ptr sib.addr) hlSep2 (by decide)
  -- Unlink and `.free` `uAddr` from level 0!
  let pre0 := outer.leftLevel 0 ++ lCs'.flatMap (NTree.levelAt 0) ++ [sib.addr]
  let suf0 := rCs.flatMap (NTree.levelAt 0) ++ outer.rightLevel 0
  have hlev0Eq : ctx.underLevel 0 uAddr () = pre0 ++ [uAddr] ++ suf0 := by
    simp [ctx, pre0, suf0, NPath.underLevel, NPath.leftLevel, NPath.rightLevel, UnderFocus.levelAt,
      List.flatMap_append, NTree.levelAt, List.append_assoc]
  have hndLev0 : (pre0 ++ [uAddr] ++ suf0).Nodup := by
    rw [← hlev0Eq]
    have h1 := (List.nodup_append.mp hinv.hnodup).2.1
    exact (List.nodup_flatten.mp h1).1 _ (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩)
  obtain ⟨oFree, hstFree, hdFree, hkFree, hdllLev0F, hagFree, hlkFree⟩ :=
    dllUnlinkFreeStep_exec (rD := reg4) (rP := reg19) (rN := reg20)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨reg1, o3 ∪ frame⟩ o3 frame pre0 suf0 uAddr rfl hd3
      (by dsimp only [reg1]; eval_upd; exact hreg4)
      (by dsimp only [reg1]; eval_upd; exact hregNull)
      (hlev0Eq ▸ hdll3 _ (hinv.hdllN 0 (by omega))) hndLev0
  let reg2 := Function.update (Function.update reg1 reg19
    (optPtr (if pre0 = [] then some uAddr else pre0.getLast?))) reg20 (optPtr suf0.head?)
  have hdisjLv := underAllAddrs_disjoint_levels hinv.hnodup
  have hHge1 : 1 ≤ H := outer.height_le
  have hparInL1 : parAddr ∈ ctx.underLevel 1 uAddr () := by simp [ctx, NPath.underLevel, NPath.upperLevel]
  have hparNotL0 : parAddr ∉ pre0 ++ [uAddr] ++ suf0 :=
    hlev0Eq ▸ hdisjLv.2 1 hHge1 0 (by omega) (by decide) parAddr hparInL1
  have hlPar3 : o3.lookup parAddr = some rPar := by
    rw [Finmap.lookup_insert_of_ne _ hsepNePar.symm, Finmap.lookup_insert_of_ne _ hsibNePar.symm]; exact hlPar
  have hlParFree : oFree.lookup parAddr = some rPar := by
    rw [hlkFree parAddr huNePar.symm
      (fun p ps hp => fun eq => hparNotL0 (by rw [eq, hp]; simp))
      (fun x xs hx => fun eq => hparNotL0 (by rw [eq, hx]; simp))]
    exact hlPar3
  obtain ⟨rPar', hstPar, hdPar, hkPar, hpPar', hc0Par', hc1Par', hc2Par', hc3Par', hi0Par', hi1Par', hi2Par', hdllPar', hagPar'⟩ :=
    compactParLeft_exec (reg := reg2) hlenL' hlenR hhi hndCs hdFree hlParFree
      (by dsimp only [reg2, reg1]; eval_upd; exact hregNull)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg4)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg5)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg10)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg11)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg12)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg13)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg15)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg16)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg17)
  let oFinal := oFree.insert parAddr rPar'
  let reg3 := Function.update reg2 reg19 (optPtr ((lIts' ++ rIts)[0]?.map Item.addr))
  have hstRead0 : (Step.read reg5 item0Field reg19).exec ⟨reg2, oFinal ∪ frame⟩ = some ⟨reg3, oFinal ∪ frame⟩ := by
    have h := Step.exec_read reg5 item0Field reg19 (s := ⟨reg2, oFinal ∪ frame⟩)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg5) (lookup_union_owned (Finmap.lookup_insert _))
    rw [Store.put, hi0Par'] at h; exact h
  have hdllItemsF : DLLAt oFinal (items.map Item.addr) := by
    apply hdllPar'
    refine dllAt_of_lookup_eq_on (hdll3 _ hinv.hdllI) (fun a ha => ?_)
    have haNot0 : a ∉ pre0 ++ [uAddr] ++ suf0 := hlev0Eq ▸ hdisjLv.1 a (hinv.hitems.symm ▸ ha) 0 (by omega)
    exact hlkFree a (fun eq => haNot0 (by rw [eq]; simp))
      (fun p ps hp => fun eq => haNot0 (by rw [eq, hp]; simp))
      (fun x xs hx => fun eq => haNot0 (by rw [eq, hx]; simp))
  have hdllPosF : ∀ d, 1 ≤ d → d ≤ H → DLLAt oFinal (ctx.underLevel d uAddr ()) := by
    intro d hd1 hdH
    apply hdllPar'
    refine dllAt_of_lookup_eq_on (hdll3 _ (hinv.hdllN d hdH)) (fun a ha => ?_)
    have haNot0 : a ∉ pre0 ++ [uAddr] ++ suf0 := hlev0Eq ▸ hdisjLv.2 d hdH 0 (by omega) (by omega) a ha
    exact hlkFree a (fun eq => haNot0 (by rw [eq]; simp))
      (fun p ps hp => fun eq => haNot0 (by rw [eq, hp]; simp))
      (fun x xs hx => fun eq => haNot0 (by rw [eq, hx]; simp))
  have hkeysFinal : oFinal.keys = owned.keys.erase uAddr := by
    rw [hkPar, hkFree, keys_insert_of_lookup hlSep2, keys_insert_of_lookup hlSib]
  have hagFinal : ∀ a, a ≠ sib.addr → a ≠ sep.addr → a ≠ uAddr → a ≠ parAddr →
      AgreeStruct owned oFinal a := fun a hasib hasep hau hapar =>
    agreeStruct_trans (agreeStruct_insert_ne hasib)
      (agreeStruct_trans (agreeStruct_insert_ne hasep)
        (agreeStruct_trans (hagFree a hau) (hagPar' a hapar)))
  let sibNew : NTree 0 := ⟨sib.addr, [s0, sep], by simp, by simp⟩
  have hsibNewSt : sibNew.NodesStored oFinal parAddr := by
    have hsAg : AgreeStruct o3 oFinal sib.addr := agreeStruct_trans (hagFree sib.addr hsibNeU) (hagPar' sib.addr hsibNePar)
    have hlSib3 : o3.lookup sib.addr = some rSib2 := by
      rw [Finmap.lookup_insert_of_ne _ hsibNeSep]; exact Finmap.lookup_insert _
    obtain ⟨rSF, hlSF, hfSF⟩ := hsAg rSib2 hlSib3
    refine ⟨⟨rSF, hlSF,
      (hfSF parentField (by decide)).trans (by dsimp only [rSib2, rSib1]; eval_upd; exact hpSib),
      (hfSF child0Field (by decide)).trans (by dsimp only [rSib2, rSib1]; eval_upd; exact hc0Sib),
      (hfSF child1Field (by decide)).trans (by dsimp only [rSib2, rSib1]; eval_upd; exact hc1Sib),
      (hfSF child2Field (by decide)).trans (by dsimp only [rSib2]; eval_upd),
      (hfSF child3Field (by decide)).trans (by dsimp only [rSib2, rSib1]; eval_upd; exact hc3Sib),
      (hfSF item0Field (by decide)).trans (by dsimp only [rSib2, rSib1]; eval_upd; rw [hi0Sib, hsibItems]; rfl),
      (hfSF item1Field (by decide)).trans (by dsimp only [rSib2, rSib1]; eval_upd; rfl),
      (hfSF item2Field (by decide)).trans (by dsimp only [rSib2, rSib1]; eval_upd; rw [hi2Sib, hsibItems]; rfl)⟩, ?_⟩
    intro it hit
    rcases List.mem_cons.mp hit with hEq | hit1
    · subst it
      exact hs0St.congr (hagFinal s0.addr hsibNeS0.symm hsepNeS0.symm huNeS0.symm hparNeS0.symm)
    · have hEq : it = sep := by simpa using hit1
      subst it
      have hsepSt2 : ItemStored o2 parAddr sep := hsepSt.congr (agreeStruct_insert_ne hsibNeSep.symm)
      exact (hsepSt2.reparent hlSep2).congr
        (agreeStruct_trans (hagFree sep.addr hsepNeU) (hagPar' sep.addr hsepNePar))
  have houtFinal : outer.NodesStored oFinal parAddr := houtSt.congr_ctxAddrs (fun a ha => hagFinal a
    (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
    (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
    (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
    (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
  have hpreSeq : ∀ st u, st.exec ⟨reg3, oFinal ∪ frame⟩ = some u →
      (Step.seqList [
        .read reg4 child0Field reg18, .write reg6 item1Field reg7, .write reg6 child2Field reg18,
        .write reg7 parentField reg6, .ifEq reg18 rNull .skip (.write reg18 parentField reg6),
        dllUnlinkFreeStep reg4 reg19 reg20,
        .ifEq reg4 reg11 (writeNodeFieldsStep reg5 reg10 reg12 reg13 rNull reg16 reg17 rNull)
          (.ifEq reg4 reg12 (writeNodeFieldsStep reg5 reg10 reg11 reg13 rNull reg15 reg17 rNull)
            (writeNodeFieldsStep reg5 reg10 reg11 reg12 rNull reg15 reg16 rNull)),
        .read reg5 item0Field reg19, st]).exec ⟨reg, owned ∪ frame⟩ = some u := fun st u hu =>
    Step.exec_seq hstR1 (Step.exec_seq hstW1 (Step.exec_seq hstW2 (Step.exec_seq hstW3
      (Step.exec_seq hstIf (Step.exec_seq hstFree (Step.exec_seq hstPar (Step.exec_seq hstRead0 hu)))))))
  by_cases hNil : lIts' ++ rIts = []
  · obtain ⟨hlNil, hrNil⟩ := List.append_eq_nil_iff.mp hNil
    have hlcNil : lCs' = [] := List.eq_nil_of_length_eq_zero (by rw [hlenL', hlNil]; rfl)
    have hrcNil : rCs = [] := List.eq_nil_of_length_eq_zero (by rw [hlenR, hrNil]; rfl)
    have h19Nil : reg3 reg19 = reg3 rNull := by
      dsimp only [reg3, reg2, reg1]; eval_upd; rw [hregNull, hNil]; rfl
    let regF := Function.update reg3 reg4 (.ptr parAddr)
    have hstEnd : (Step.ifEq reg19 rNull (.copy reg5 reg4) (.clear reg4)).exec ⟨reg3, oFinal ∪ frame⟩ =
        some ⟨regF, oFinal ∪ frame⟩ := by
      apply Step.exec_ifEq_true h19Nil
      have hr3P : reg3 reg5 = .ptr parAddr := by dsimp only [reg3, reg2, reg1]; eval_upd; exact hreg5
      simp only [Step.exec, Store.put, hr3P]; rfl
    have hitemsNew : outer.underItems (sibNew : UnderFocus 1) = items := by
      rw [← hinv.hitems]
      simp [sibNew, NPath.underItems, NPath.leftInOrder, NPath.rightInOrder, UnderFocus.inOrder,
        NTree.inOrder, interleavePrefix, interleaveSuffix, hsibItems, hlNil, hrNil, hlcNil, hrcNil, List.append_assoc]
    have hpermNew : (ctx.underAllAddrs uAddr ()).Perm (uAddr :: outer.underAllAddrs parAddr (sibNew : UnderFocus 1)) := by
      refine hctxPerm.trans ?_
      have hp2 := outer.ctxAddrs_under_perm parAddr (sibNew : UnderFocus 1)
      refine (List.Perm.trans ?_ (hp2.symm.cons uAddr))
      have hsNP : (sibNew : NTree 0).allAddrs.Perm [sib.addr, s0.addr, sep.addr] := by
        simpa [sibNew] using NTree.allAddrs_leaf_perm sibNew
      rw [hlNil, hrNil, hlcNil, hrcNil]
      simp only [List.map_nil, List.flatMap_nil, UnderFocus.allAddrs]
      rw [List.perm_iff_count]; intro x
      have hsx := List.perm_iff_count.mp hsibPerm x
      have hnx := List.perm_iff_count.mp hsNP x
      simp only [List.count_append, List.count_cons, List.count_nil] at hsx hnx ⊢; omega
    have hndNew := (List.nodup_cons.mp ((hpermNew.nodup_iff).mp hinv.hnodup)).2
    have huNotNew := (List.nodup_cons.mp ((hpermNew.nodup_iff).mp hinv.hnodup)).1
    have hkeysNew : oFinal.keys = (outer.underAllAddrs parAddr (sibNew : UnderFocus 1)).toFinset := by
      rw [hkeysFinal, hinv.hkeys]
      ext x; simp only [Finset.mem_erase, List.mem_toFinset]
      rw [hpermNew.mem_iff, List.mem_cons]
      exact ⟨fun ⟨hne, h⟩ => h.elim (fun e => (hne e).elim) id,
        fun hx => ⟨fun e => huNotNew (e ▸ hx), .inr hx⟩⟩
    have hparUnderSt : UnderFocus.NodesStored (h := 1) oFinal parAddr (outer.parentOf parAddr) sibNew := by
      refine ⟨⟨rPar', Finmap.lookup_insert _, hpPar'.trans hpPar,
        by rw [hc0Par', hlcNil, hrcNil]; rfl,
        by rw [hc1Par', hlcNil, hrcNil]; rfl,
        by rw [hc2Par', hlcNil, hrcNil]; rfl,
        by rw [hc3Par', hlcNil, hrcNil]; rfl,
        by rw [hi0Par', hNil]; rfl,
        by rw [hi1Par', hNil]; rfl,
        by rw [hi2Par', hNil]; rfl⟩, hsibNewSt⟩
    have hdllNew : ∀ d ≤ H, DLLAt oFinal (outer.underLevel d parAddr (sibNew : UnderFocus 1)) := by
      intro d hd
      by_cases hd0 : d = 0
      · subst hd0
        have hEq : outer.underLevel 0 parAddr (sibNew : UnderFocus 1) = pre0 ++ suf0 := by
          simp [pre0, suf0, hlcNil, hrcNil, NPath.underLevel, UnderFocus.levelAt, sibNew, NTree.levelAt, List.append_assoc]
        rw [hEq]; exact hdllPar' _ hdllLev0F
      · have hEq : outer.underLevel d parAddr (sibNew : UnderFocus 1) = ctx.underLevel d uAddr () := by
          by_cases hd1 : d = 1
          · subst hd1; simp [ctx, NPath.underLevel, NPath.upperLevel, UnderFocus.levelAt]
          · simp [ctx, NPath.underLevel, NPath.upperLevel, show ¬ d ≤ 0 by omega, show ¬ d ≤ 1 by omega, hd1]
        rw [hEq]; exact hdllPosF d (by omega) hd
    have hcreditDrop : underCredit outer (sibNew : UnderFocus 1) + 2 = underCredit ctx () := by
      have hsNCr : (sibNew : NTree 0).credit = 0 := rfl
      have hsCr : sib.credit = 1 := by simp [NTree.credit, hsibItems, degreeCredit]
      change outer.credit + (sibNew : NTree 0).credit + 2 =
        (degreeCredit ((lIts' ++ [sep]).length + rIts.length + 1) +
          ((lCs' ++ [sib]).map NTree.credit).sum + (rCs.map NTree.credit).sum + outer.credit) + 0
      rw [hsNCr, hlNil, hrNil, hlcNil, hrcNil]
      simp only [List.nil_append, List.length_singleton, List.length_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, hsCr]
      have hd2' : degreeCredit 2 = 1 := rfl
      simp [hd2']; omega
    exact ⟨⟨regF, oFinal ∪ frame⟩, hpreSeq _ _ hstEnd,
      .inr ⟨1, outer, parAddr, sibNew, oFinal,
        ⟨rfl, hdPar,
          by dsimp only [regF, reg3, reg2, reg1]; eval_upd; exact hregRoot,
          by dsimp only [regF, reg3, reg2, reg1]; eval_upd; exact hregNull,
          by dsimp only [regF]; eval_upd,
          hinv.hnonempty, hitemsNew, hndNew, hinv.hsorted, hkeysNew, houtFinal, hparUnderSt,
          hdllItemsF, hdllNew⟩, hcreditDrop⟩⟩
  · obtain ⟨i0, iRest, hItsEq⟩ := List.exists_cons_of_ne_nil hNil
    have h19Ne : reg3 reg19 ≠ reg3 rNull := by
      dsimp only [reg3, reg2, reg1]; eval_upd; rw [hregNull, hItsEq]; simp [optPtr]
    let regF := Function.update reg3 reg4 .nil
    have hstEnd : (Step.ifEq reg19 rNull (.copy reg5 reg4) (.clear reg4)).exec ⟨reg3, oFinal ∪ frame⟩ =
        some ⟨regF, oFinal ∪ frame⟩ := by
      apply Step.exec_ifEq_false h19Ne; simp [Step.exec, Store.put, regF]
    let parNew : NTree 1 := ⟨parAddr, lIts' ++ rIts, lCs' ++ [sibNew] ++ rCs,
      by rw [hItsEq]; simp, by simp at hhi ⊢; omega, by simp [hlenL', hlenR]; omega⟩
    let newTree : NTree H := outer.plug parNew
    have hinOrd : newTree.inOrder = items := by
      rw [← hinv.hitems, outer.plug_inOrder parNew]
      have hparIn : parNew.inOrder =
          interleavePrefix (lCs'.map NTree.inOrder) lIts' ++ [s0, sep] ++ interleaveSuffix rIts (rCs.map NTree.inOrder) := by
        change interleave ((lCs' ++ [sibNew] ++ rCs).map NTree.inOrder) (lIts' ++ rIts) = _
        rw [List.map_append, List.map_append, List.map_singleton]
        have := interleave_split (lCs'.map NTree.inOrder) lIts' sibNew.inOrder rIts (rCs.map NTree.inOrder)
          (by simp [hlenL']) (by simp [hlenR])
        simpa [sibNew, NTree.inOrder] using this
      have hctxIn : ctx.underItems () =
          outer.leftInOrder ++ (interleavePrefix (lCs'.map NTree.inOrder) lIts' ++ [s0] ++ [sep]) ++
          interleaveSuffix rIts (rCs.map NTree.inOrder) ++ outer.rightInOrder := by
        simp only [ctx, NPath.underItems, NPath.leftInOrder, NPath.rightInOrder, UnderFocus.inOrder,
          List.append_nil, List.map_append, List.map_singleton]
        rw [interleavePrefix_append_one (lCs'.map NTree.inOrder) lIts' sib.inOrder sep (by simp [hlenL'])]
        simp [NTree.inOrder, hsibItems, List.append_assoc]
      rw [hparIn, hctxIn]; simp [List.append_assoc]
    have hlevEq0 : newTree.levelAt 0 = pre0 ++ suf0 := by
      rw [outer.plug_levelAt_le parNew (by omega)]
      have hparLv : parNew.levelAt 0 = lCs'.flatMap (NTree.levelAt 0) ++ [sib.addr] ++ rCs.flatMap (NTree.levelAt 0) := by
        change (lCs' ++ [sibNew] ++ rCs).flatMap (NTree.levelAt 0) = _
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
      rw [hparLv]; simp [pre0, suf0, List.append_assoc]
    have hlevEqPos : ∀ d, 1 ≤ d → d ≤ H → newTree.levelAt d = ctx.underLevel d uAddr () := by
      intro d hd1 _
      by_cases heq : d = 1
      · subst heq
        rw [outer.plug_levelAt_le parNew le_rfl, NTree.levelAt_self parNew]
        simp [parNew, NTree.rootAddr, ctx, NPath.underLevel, NPath.upperLevel]
      · rw [outer.plug_levelAt_gt parNew (by omega)]
        simp [ctx, NPath.underLevel, NPath.upperLevel, heq, show ¬ d ≤ 0 by omega]
    have hpermNew : (ctx.underAllAddrs uAddr ()).Perm (uAddr :: newTree.allAddrs) := by
      refine hctxPerm.trans ?_
      have hp2 := outer.ctxAddrs_plug_perm parNew
      refine (List.Perm.trans ?_ (hp2.symm.cons uAddr))
      have hparP := NTree.allAddrs_branch_perm parNew
      have hsNP : sibNew.allAddrs.Perm [sib.addr, s0.addr, sep.addr] := by
        simpa [sibNew] using NTree.allAddrs_leaf_perm sibNew
      rw [List.perm_iff_count]; intro x
      have hsx := List.perm_iff_count.mp hsibPerm x
      have hpx := List.perm_iff_count.mp hparP x
      have hnx := List.perm_iff_count.mp hsNP x
      simp only [parNew, List.map_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.count_append, List.count_cons, List.count_nil] at hsx hpx hnx ⊢
      omega
    have hndNew := (List.nodup_cons.mp ((hpermNew.nodup_iff).mp hinv.hnodup)).2
    have huNotNew := (List.nodup_cons.mp ((hpermNew.nodup_iff).mp hinv.hnodup)).1
    have hkeysNew : oFinal.keys = newTree.allAddrs.toFinset := by
      rw [hkeysFinal, hinv.hkeys]
      ext x; simp only [Finset.mem_erase, List.mem_toFinset]
      rw [hpermNew.mem_iff, List.mem_cons]
      exact ⟨fun ⟨hne, h⟩ => h.elim (fun e => (hne e).elim) id,
        fun hx => ⟨fun e => huNotNew (e ▸ hx), .inr hx⟩⟩
    have hcreditLe : newTree.credit ≤ underCredit ctx () + 2 := by
      rw [outer.plug_credit parNew]
      have hparCr : degreeCredit ((lIts' ++ rIts).length + 1) ≤ 2 := degreeCredit_le_two _
      have hsNCr : sibNew.credit = 0 := rfl
      change outer.credit + (degreeCredit ((lIts' ++ rIts).length + 1) +
        ((lCs' ++ [sibNew] ++ rCs).map NTree.credit).sum) ≤
        (degreeCredit ((lIts' ++ [sep]).length + rIts.length + 1) +
          ((lCs' ++ [sib]).map NTree.credit).sum + (rCs.map NTree.credit).sum + outer.credit) + 0 + 2
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, hsNCr]
      omega
    have hparChEq : ∀ j : ℕ,
        (lCs' ++ [sib] ++ rCs)[j]?.map NTree.rootAddr = parNew.children[j]?.map NTree.rootAddr := fun j => by
      rw [← List.getElem?_map, ← List.getElem?_map]; congr 1
      simp [parNew, sibNew, NTree.rootAddr, List.map_append]; rfl
    have hnodesNew : newTree.NodesStored oFinal newTree.rootAddr := by
      rw [outer.plug_rootAddr parNew, NPath.NodesStored_plug]
      refine ⟨houtFinal, ?_⟩
      refine ⟨⟨rPar', Finmap.lookup_insert _, (hpPar'.trans hpPar).trans rfl,
        hc0Par'.trans (by rw [hparChEq 0]), hc1Par'.trans (by rw [hparChEq 1]),
        hc2Par'.trans (by rw [hparChEq 2]), hc3Par'.trans (by rw [hparChEq 3]),
        hi0Par', hi1Par', hi2Par'⟩, ?_, ?_⟩
      · intro it hit
        rcases List.mem_append.mp hit with hL | hR
        · have hitMem : it.addr ∈ lIts'.map Item.addr := List.mem_map.mpr ⟨it, hL, rfl⟩
          exact (hitsPar it (by simp [hL])).congr (hagFinal it.addr
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm)
        · have hitMem : it.addr ∈ rIts.map Item.addr := List.mem_map.mpr ⟨it, hR, rfl⟩
          exact (hitsPar it (by simp [hR])).congr (hagFinal it.addr
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm)
      · intro ch hch
        simp only [parNew, List.mem_append, List.mem_singleton] at hch
        rcases hch with (hL | hEq) | hR
        · exact (hlchPar ch (by simp [hL])).congr (fun a ha =>
            have haMem : a ∈ lCs'.flatMap NTree.allAddrs := List.mem_flatMap.mpr ⟨ch, hL, ha⟩
            hagFinal a
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm)
        · subst ch; exact hsibNewSt
        · exact (hrchPar ch hR).congr (fun a ha =>
            have haMem : a ∈ rCs.flatMap NTree.allAddrs := List.mem_flatMap.mpr ⟨ch, hR, ha⟩
            hagFinal a
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm)
    have hdllNew : ∀ d ≤ H, DLLAt oFinal (newTree.levelAt d) := by
      intro d hd
      by_cases hd0 : d = 0
      · subst hd0; rw [hlevEq0]; exact hdllPar' _ hdllLev0F
      · rw [hlevEqPos d (by omega) hd]; exact hdllPosF d (by omega) hd
    exact ⟨⟨regF, oFinal ∪ frame⟩, hpreSeq _ _ hstEnd,
      .inl ⟨newTree.rootAddr, newTree.credit, oFinal, rfl, hdPar,
        by dsimp only [regF, reg3, reg2, reg1]; eval_upd; rw [hregRoot, outer.plug_rootAddr parNew]; rfl,
        by dsimp only [regF, reg3, reg2, reg1]; eval_upd; exact hregNull,
        by dsimp only [regF]; eval_upd,
        ⟨H, newTree, rfl, hinOrd, hndNew, hinv.hsorted, hkeysNew, hnodesNew, hinOrd ▸ hdllItemsF, hdllNew, rfl⟩,
        hcreditLe⟩⟩

theorem fuseLeftStep_exec_succ {k H parAddr uAddr : ℕ}
    {lIts' rIts : List Item} {sep : Item} {lCs' rCs : List (NTree (k + 1))} {sib : NTree (k + 1)}
    {hlenL : (lCs' ++ [sib]).length = (lIts' ++ [sep]).length}
    {hlenR : rCs.length = rIts.length}
    {hlo : 1 ≤ (lIts' ++ [sep]).length + rIts.length}
    {hhi : (lIts' ++ [sep]).length + rIts.length ≤ 3}
    {outer : NPath (k + 2) H} {c : NTree k}
    {items : List Item} {owned frame : Rows} {reg0 reg : Fin R → Word}
    {s0 : Item}
    (hinv : UnderInv (.up parAddr (lIts' ++ [sep]) rIts (lCs' ++ [sib]) rCs hlenL hlenR hlo hhi outer)
      uAddr c items owned ⟨reg0, owned ∪ frame⟩ frame)
    (hsibItems : sib.items = [s0])
    (hregRoot : reg rRoot = .ptr (outer.rootOf parAddr))
    (hregNull : reg rNull = .nil)
    (hreg4 : reg reg4 = .ptr uAddr)
    (hreg5 : reg reg5 = .ptr parAddr)
    (hreg6 : reg reg6 = .ptr sib.addr)
    (hreg7 : reg reg7 = .ptr sep.addr)
    (hreg10 : reg reg10 = optPtr (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr)[0]?)
    (hreg11 : reg reg11 = optPtr (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr)[1]?)
    (hreg12 : reg reg12 = optPtr (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr)[2]?)
    (hreg13 : reg reg13 = optPtr (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr)[3]?)
    (hreg15 : reg reg15 = optPtr ((lIts' ++ [sep] ++ rIts)[0]?.map Item.addr))
    (hreg16 : reg reg16 = optPtr ((lIts' ++ [sep] ++ rIts)[1]?.map Item.addr))
    (hreg17 : reg reg17 = optPtr ((lIts' ++ [sep] ++ rIts)[2]?.map Item.addr)) :
    ∃ t, fuseLeftStep.exec ⟨reg, owned ∪ frame⟩ = some t ∧
      RepairStepPost H items
        (underCredit (.up parAddr (lIts' ++ [sep]) rIts (lCs' ++ [sib]) rCs hlenL hlenR hlo hhi outer) c)
        t frame := by
  let ctx : NPath (k + 1) H := NPath.up parAddr (lIts' ++ [sep]) rIts (lCs' ++ [sib]) rCs hlenL hlenR hlo hhi outer
  have hlenL' : lCs'.length = lIts'.length := by simp at hlenL; exact hlenL
  have hscLen : sib.children.length = 2 := by have := sib.hlen; rw [hsibItems] at this; simp at this; exact this
  obtain ⟨sc0, sc1, hscEq⟩ := List.length_eq_two.mp hscLen
  have hctxPerm : (ctx.underAllAddrs uAddr c).Perm
      (outer.ctxAddrs ++ [parAddr, sep.addr] ++ lIts'.map Item.addr ++ rIts.map Item.addr ++
        sib.allAddrs ++ lCs'.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++ (uAddr :: c.allAddrs)) := by
    refine (ctx.ctxAddrs_under_perm uAddr c).trans ?_
    refine ((NPath.ctxAddrs_up_perm parAddr (lIts' ++ [sep]) rIts (lCs' ++ [sib]) rCs hlenL hlenR hlo hhi outer).append_right _).trans ?_
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, UnderFocus.allAddrs]
    rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hndMain := (hctxPerm.nodup_iff).mp hinv.hnodup
  have hsibPerm : sib.allAddrs.Perm (sib.addr :: s0.addr :: (sc0.allAddrs ++ sc1.allAddrs)) := by
    refine (NTree.allAddrs_branch_perm sib).trans ?_
    simp only [hsibItems, hscEq, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil]
    rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hcIn : c.rootAddr ∈ c.allAddrs :=
    List.mem_append_right _ ((c.mem_allNodeAddrs_iff c.rootAddr).mpr ⟨k, le_rfl, by simp [NTree.levelAt_self]⟩)
  have hndFlat : ([sib.addr, sep.addr, uAddr, parAddr, s0.addr] ++
      (outer.ctxAddrs ++ lIts'.map Item.addr ++ rIts.map Item.addr ++
        sc0.allAddrs ++ sc1.allAddrs ++ lCs'.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++
        c.allAddrs)).Nodup := by
    have hp : (outer.ctxAddrs ++ [parAddr, sep.addr] ++ lIts'.map Item.addr ++ rIts.map Item.addr ++
        sib.allAddrs ++ lCs'.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++ (uAddr :: c.allAddrs)).Perm
        ([sib.addr, sep.addr, uAddr, parAddr, s0.addr] ++
          (outer.ctxAddrs ++ lIts'.map Item.addr ++ rIts.map Item.addr ++
            sc0.allAddrs ++ sc1.allAddrs ++ lCs'.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++
            c.allAddrs)) := by
      rw [List.perm_iff_count]; intro x
      have hsx := List.perm_iff_count.mp hsibPerm x
      simp only [List.count_append, List.count_cons, List.count_nil] at hsx ⊢; omega
    exact (hp.nodup_iff).mp hndMain
  have hnd5 := (List.nodup_append.mp hndFlat).1
  have h5 := List.nodup_cons.mp hnd5
  have h4 := List.nodup_cons.mp h5.2
  have h3 := List.nodup_cons.mp h4.2
  have h2 := List.nodup_cons.mp h3.2
  have hsibNeSep : sib.addr ≠ sep.addr := fun e => h5.1 (by simp [e])
  have hsibNeU : sib.addr ≠ uAddr := fun e => h5.1 (by simp [e])
  have hsibNePar : sib.addr ≠ parAddr := fun e => h5.1 (by simp [e])
  have hsibNeS0 : sib.addr ≠ s0.addr := fun e => h5.1 (by simp [e])
  have hsepNeU : sep.addr ≠ uAddr := fun e => h4.1 (by simp [e])
  have hsepNePar : sep.addr ≠ parAddr := fun e => h4.1 (by simp [e])
  have hsepNeS0 : sep.addr ≠ s0.addr := fun e => h4.1 (by simp [e])
  have huNePar : uAddr ≠ parAddr := fun e => h3.1 (by simp [e])
  have huNeS0 : uAddr ≠ s0.addr := fun e => h3.1 (by simp [e])
  have hparNeS0 : parAddr ≠ s0.addr := fun e => h2.1 (by simp [e])
  have hndRest := (List.nodup_append.mp hndFlat).2.1
  have hndC : c.allAddrs.Nodup := (List.nodup_append.mp hndRest).2.1
  have hcNe5 : ∀ x ∈ ([sib.addr, sep.addr, uAddr, parAddr, s0.addr] : List ℕ), x ≠ c.rootAddr :=
    fun x hx => nodup_ne_of_mem_lr hndFlat hx (by simp [hcIn])
  have hnotC : ∀ {a : ℕ},
      a ∈ outer.ctxAddrs ++ lIts'.map Item.addr ++ rIts.map Item.addr ++
        sc0.allAddrs ++ sc1.allAddrs ++ lCs'.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs →
      a ≠ c.rootAddr :=
    fun ha => (List.nodup_append.mp hndRest).2.2 _ ha c.rootAddr hcIn
  have hHge : k + 2 ≤ H := outer.height_le
  have hndCs : (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr).Nodup := by
    have hlevK : (ctx.underLevel (k + 1) uAddr c).Nodup := by
      have h1 := (List.nodup_append.mp hinv.hnodup).2.1
      exact (List.nodup_flatten.mp h1).1 _ (List.mem_map.mpr ⟨k + 1, List.mem_range.mpr (by omega), rfl⟩)
    have hlvEq : ctx.underLevel (k + 1) uAddr c =
        outer.leftLevel (k + 1) ++ (lCs'.map NTree.rootAddr ++ [sib.addr, uAddr] ++ rCs.map NTree.rootAddr) ++
        outer.rightLevel (k + 1) := by
      have hfm : ∀ cs : List (NTree (k + 1)), cs.flatMap (NTree.levelAt (k + 1)) = cs.map NTree.rootAddr := by
        intro cs; induction cs with | nil => rfl | cons a as ih => simp only [List.flatMap_cons, List.map_cons, NTree.levelAt_self, ih]; rfl
      simp [ctx, NPath.underLevel, NPath.leftLevel, NPath.rightLevel, UnderFocus.levelAt, hfm, NTree.rootAddr, List.append_assoc]
    rw [hlvEq] at hlevK
    exact (List.nodup_append.mp (List.nodup_append.mp hlevK).1).2.1
  obtain ⟨⟨rPar, hlPar, hpPar, _⟩, hitsPar, hlchPar, hrchPar, houtSt⟩ := hinv.hctxNodes
  have hsepSt : ItemStored owned parAddr sep := hitsPar sep (by simp)
  have ⟨rSep, hlSep, _, _⟩ := hsepSt
  have hsibSt : sib.NodesStored owned parAddr := hlchPar sib (by simp)
  obtain ⟨⟨rSib, hlSib, hpSib, hc0Sib, hc1Sib, _, hc3Sib, hi0Sib, _, hi2Sib⟩, hitsSib, hchSib⟩ := hsibSt
  have hs0St : ItemStored owned sib.addr s0 := hitsSib s0 (by rw [hsibItems]; simp)
  have hsc0St : sc0.NodesStored owned sib.addr := hchSib sc0 (by rw [hscEq]; simp)
  have hsc1St : sc1.NodesStored owned sib.addr := hchSib sc1 (by rw [hscEq]; simp)
  obtain ⟨⟨rU, hlU, _, hc0U, _⟩, hcSt⟩ := hinv.huNodes
  obtain ⟨rC, hlC⟩ : ∃ r, owned.lookup c.rootAddr = some r := by
    cases k with | zero => obtain ⟨⟨r, hl, _⟩, _⟩ := hcSt; exact ⟨r, hl⟩ | succ _ => obtain ⟨⟨r, hl, _⟩, _, _⟩ := hcSt; exact ⟨r, hl⟩
  -- Step 1: read `u.child0` into `reg18` (`.ptr c.rootAddr`), update `sib`, `sep`, and `c`!
  let reg1 := Function.update reg reg18 (.ptr c.rootAddr)
  have hstR1 : (Step.read reg4 child0Field reg18).exec ⟨reg, owned ∪ frame⟩ = some ⟨reg1, owned ∪ frame⟩ := by
    have h := Step.exec_read reg4 child0Field reg18 (s := ⟨reg, owned ∪ frame⟩) hreg4 (lookup_union_owned hlU)
    rw [Store.put, hc0U] at h; exact h
  have hsibNotF : sib.addr ∉ frame := fun hf => hinv.hdisj sib.addr (Finmap.mem_of_lookup_eq_some hlSib) hf
  let rSib1 := Function.update rSib item1Field (.ptr sep.addr)
  let rSib2 := Function.update rSib1 child2Field (.ptr c.rootAddr)
  let o1 := owned.insert sib.addr rSib1
  let o2 := owned.insert sib.addr rSib2
  have hd1 : o1.Disjoint frame := rows_disjoint_insert_left hinv.hdisj hsibNotF
  have hd2 : o2.Disjoint frame := rows_disjoint_insert_left hinv.hdisj hsibNotF
  have hstW1 : (Step.write reg6 item1Field reg7).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg1, o1 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg6) (f := item1Field) (v := reg7) (reg := reg1)
      (by dsimp only [reg1]; eval_upd; exact hreg6) hlSib hinv.hdisj
    have hv : reg1 reg7 = .ptr sep.addr := by dsimp only [reg1]; eval_upd; exact hreg7
    rw [hv] at h; exact h
  have hstW2 : (Step.write reg6 child2Field reg18).exec ⟨reg1, o1 ∪ frame⟩ = some ⟨reg1, o2 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg6) (f := child2Field) (v := reg18) (reg := reg1) (owned := o1) (row := rSib1)
      (by dsimp only [reg1]; eval_upd; exact hreg6) (Finmap.lookup_insert _) hd1
    have hv : reg1 reg18 = .ptr c.rootAddr := by dsimp only [reg1]; eval_upd
    rw [hv, rows_insert_same] at h; exact h
  have hlSep2 : o2.lookup sep.addr = some rSep := by rw [Finmap.lookup_insert_of_ne _ hsibNeSep.symm]; exact hlSep
  let rSep' := Function.update rSep parentField (.ptr sib.addr)
  let o3 := o2.insert sep.addr rSep'
  have hd3 : o3.Disjoint frame := rows_disjoint_insert_left hd2 (fun hf => hinv.hdisj sep.addr (Finmap.mem_of_lookup_eq_some hlSep) hf)
  have hstW3 : (Step.write reg7 parentField reg6).exec ⟨reg1, o2 ∪ frame⟩ = some ⟨reg1, o3 ∪ frame⟩ := by
    have h := exec_write_owned (b := reg7) (f := parentField) (v := reg6) (reg := reg1)
      (by dsimp only [reg1]; eval_upd; exact hreg7) hlSep2 hd2
    have hv : reg1 reg6 = .ptr sib.addr := by dsimp only [reg1]; eval_upd; exact hreg6
    rw [hv] at h; exact h
  have hlC3 : o3.lookup c.rootAddr = some rC := by
    rw [Finmap.lookup_insert_of_ne _ (hcNe5 sep.addr (by simp)).symm,
      Finmap.lookup_insert_of_ne _ (hcNe5 sib.addr (by simp)).symm]; exact hlC
  let rC' := Function.update rC parentField (.ptr sib.addr)
  let o4 := o3.insert c.rootAddr rC'
  have hd4 : o4.Disjoint frame := rows_disjoint_insert_left hd3 (fun hf => hinv.hdisj c.rootAddr (Finmap.mem_of_lookup_eq_some hlC) hf)
  have hstIf : (Step.ifEq reg18 rNull .skip (.write reg18 parentField reg6)).exec ⟨reg1, o3 ∪ frame⟩ = some ⟨reg1, o4 ∪ frame⟩ := by
    apply Step.exec_ifEq_false (by
      change reg1 reg18 ≠ reg1 rNull
      have h18 : reg1 reg18 = .ptr c.rootAddr := by dsimp only [reg1]; eval_upd
      have hN : reg1 rNull = .nil := by dsimp only [reg1]; eval_upd; exact hregNull
      rw [h18, hN]; simp)
    have h := exec_write_owned (b := reg18) (f := parentField) (v := reg6) (reg := reg1)
      (by dsimp only [reg1]; eval_upd) hlC3 hd3
    have hv : reg1 reg6 = .ptr sib.addr := by dsimp only [reg1]; eval_upd; exact hreg6
    rw [hv] at h; exact h
  have hdll4 : ∀ L, DLLAt owned L → DLLAt o4 L := fun L hL => by
    have h1 := hL.congr_insert_struct hlSib (f := item1Field) (w := .ptr sep.addr) (by decide)
    have h2 := h1.congr_insert_struct (Finmap.lookup_insert _) (f := child2Field) (w := .ptr c.rootAddr) (by decide)
    rw [rows_insert_same] at h2
    have h3 := h2.congr_insert_struct (a := sep.addr) (f := parentField) (w := .ptr sib.addr) hlSep2 (by decide)
    exact h3.congr_insert_struct (a := c.rootAddr) (f := parentField) (w := .ptr sib.addr) hlC3 (by decide)
  -- Unlink and `.free` `uAddr` from level `k + 1`!
  let preK := outer.leftLevel (k + 1) ++ lCs'.flatMap (NTree.levelAt (k + 1)) ++ [sib.addr]
  let sufK := rCs.flatMap (NTree.levelAt (k + 1)) ++ outer.rightLevel (k + 1)
  have hlevKEq : ctx.underLevel (k + 1) uAddr c = preK ++ [uAddr] ++ sufK := by
    simp [ctx, preK, sufK, NPath.underLevel, NPath.leftLevel, NPath.rightLevel, UnderFocus.levelAt,
      List.flatMap_append, NTree.levelAt_self, NTree.rootAddr, List.append_assoc]
  have hndLevK : (preK ++ [uAddr] ++ sufK).Nodup := by
    rw [← hlevKEq]
    have h1 := (List.nodup_append.mp hinv.hnodup).2.1
    exact (List.nodup_flatten.mp h1).1 _ (List.mem_map.mpr ⟨k + 1, List.mem_range.mpr (by omega), rfl⟩)
  obtain ⟨oFree, hstFree, hdFree, hkFree, hdllLevKF, hagFree, hlkFree⟩ :=
    dllUnlinkFreeStep_exec (rD := reg4) (rP := reg19) (rN := reg20)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨reg1, o4 ∪ frame⟩ o4 frame preK sufK uAddr rfl hd4
      (by dsimp only [reg1]; eval_upd; exact hreg4)
      (by dsimp only [reg1]; eval_upd; exact hregNull)
      (hlevKEq ▸ hdll4 _ (hinv.hdllN (k + 1) (by omega))) hndLevK
  let reg2 := Function.update (Function.update reg1 reg19
    (optPtr (if preK = [] then some uAddr else preK.getLast?))) reg20 (optPtr sufK.head?)
  have hdisjLv := underAllAddrs_disjoint_levels hinv.hnodup
  have hparInLK2 : parAddr ∈ ctx.underLevel (k + 2) uAddr c := by simp [ctx, NPath.underLevel, NPath.upperLevel]
  have hparNotLK : parAddr ∉ preK ++ [uAddr] ++ sufK :=
    hlevKEq ▸ hdisjLv.2 (k + 2) hHge (k + 1) (by omega) (by omega) parAddr hparInLK2
  have hlPar4 : o4.lookup parAddr = some rPar := by
    rw [Finmap.lookup_insert_of_ne _ (hcNe5 parAddr (by simp)),
      Finmap.lookup_insert_of_ne _ hsepNePar.symm, Finmap.lookup_insert_of_ne _ hsibNePar.symm]; exact hlPar
  have hlParFree : oFree.lookup parAddr = some rPar := by
    rw [hlkFree parAddr huNePar.symm
      (fun p ps hp => fun eq => hparNotLK (by rw [eq, hp]; simp))
      (fun x xs hx => fun eq => hparNotLK (by rw [eq, hx]; simp))]
    exact hlPar4
  obtain ⟨rPar', hstPar, hdPar, hkPar, hpPar', hc0Par', hc1Par', hc2Par', hc3Par', hi0Par', hi1Par', hi2Par', hdllPar', hagPar'⟩ :=
    compactParLeft_exec (reg := reg2) hlenL' hlenR hhi hndCs hdFree hlParFree
      (by dsimp only [reg2, reg1]; eval_upd; exact hregNull)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg4)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg5)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg10)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg11)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg12)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg13)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg15)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg16)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg17)
  let oFinal := oFree.insert parAddr rPar'
  let reg3 := Function.update reg2 reg19 (optPtr ((lIts' ++ rIts)[0]?.map Item.addr))
  have hstRead0 : (Step.read reg5 item0Field reg19).exec ⟨reg2, oFinal ∪ frame⟩ = some ⟨reg3, oFinal ∪ frame⟩ := by
    have h := Step.exec_read reg5 item0Field reg19 (s := ⟨reg2, oFinal ∪ frame⟩)
      (by dsimp only [reg2, reg1]; eval_upd; exact hreg5) (lookup_union_owned (Finmap.lookup_insert _))
    rw [Store.put, hi0Par'] at h; exact h
  have hdllItemsF : DLLAt oFinal (items.map Item.addr) := by
    apply hdllPar'
    refine dllAt_of_lookup_eq_on (hdll4 _ hinv.hdllI) (fun a ha => ?_)
    have haNotK : a ∉ preK ++ [uAddr] ++ sufK := hlevKEq ▸ hdisjLv.1 a (hinv.hitems.symm ▸ ha) (k + 1) (by omega)
    exact hlkFree a (fun eq => haNotK (by rw [eq]; simp))
      (fun p ps hp => fun eq => haNotK (by rw [eq, hp]; simp))
      (fun x xs hx => fun eq => haNotK (by rw [eq, hx]; simp))
  have hdllNeKF : ∀ d, d ≤ H → d ≠ k + 1 → DLLAt oFinal (ctx.underLevel d uAddr c) := by
    intro d hdH hne
    apply hdllPar'
    refine dllAt_of_lookup_eq_on (hdll4 _ (hinv.hdllN d hdH)) (fun a ha => ?_)
    have haNotK : a ∉ preK ++ [uAddr] ++ sufK := hlevKEq ▸ hdisjLv.2 d hdH (k + 1) (by omega) hne a ha
    exact hlkFree a (fun eq => haNotK (by rw [eq]; simp))
      (fun p ps hp => fun eq => haNotK (by rw [eq, hp]; simp))
      (fun x xs hx => fun eq => haNotK (by rw [eq, hx]; simp))
  have hkeysFinal : oFinal.keys = owned.keys.erase uAddr := by
    rw [hkPar, hkFree, keys_insert_of_lookup hlC3, keys_insert_of_lookup hlSep2, keys_insert_of_lookup hlSib]
  have hagFinal : ∀ a, a ≠ sib.addr → a ≠ sep.addr → a ≠ c.rootAddr → a ≠ uAddr → a ≠ parAddr →
      AgreeStruct owned oFinal a := fun a hasib hasep hac hau hapar =>
    agreeStruct_trans (agreeStruct_insert_ne hasib)
      (agreeStruct_trans (agreeStruct_insert_ne hasep)
        (agreeStruct_trans (agreeStruct_insert_ne hac)
          (agreeStruct_trans (hagFree a hau) (hagPar' a hapar))))
  let sibNew : NTree (k + 1) := ⟨sib.addr, [s0, sep], [sc0, sc1, c], by simp, by simp, by simp⟩
  have hsibNewSt : sibNew.NodesStored oFinal parAddr := by
    have hsAg : AgreeStruct o4 oFinal sib.addr := agreeStruct_trans (hagFree sib.addr hsibNeU) (hagPar' sib.addr hsibNePar)
    have hlSib4 : o4.lookup sib.addr = some rSib2 := by
      rw [Finmap.lookup_insert_of_ne _ (hcNe5 sib.addr (by simp)),
        Finmap.lookup_insert_of_ne _ hsibNeSep]; exact Finmap.lookup_insert _
    obtain ⟨rSF, hlSF, hfSF⟩ := hsAg rSib2 hlSib4
    refine ⟨⟨rSF, hlSF,
      (hfSF parentField (by decide)).trans (by dsimp only [rSib2, rSib1]; eval_upd; exact hpSib),
      (hfSF child0Field (by decide)).trans (by dsimp only [rSib2, rSib1]; eval_upd; rw [hc0Sib, hscEq]; rfl),
      (hfSF child1Field (by decide)).trans (by dsimp only [rSib2, rSib1]; eval_upd; rw [hc1Sib, hscEq]; rfl),
      (hfSF child2Field (by decide)).trans (by dsimp only [rSib2]; eval_upd; rfl),
      (hfSF child3Field (by decide)).trans (by dsimp only [rSib2, rSib1]; eval_upd; rw [hc3Sib, hscEq]; rfl),
      (hfSF item0Field (by decide)).trans (by dsimp only [rSib2, rSib1]; eval_upd; rw [hi0Sib, hsibItems]; rfl),
      (hfSF item1Field (by decide)).trans (by dsimp only [rSib2, rSib1]; eval_upd; rfl),
      (hfSF item2Field (by decide)).trans (by dsimp only [rSib2, rSib1]; eval_upd; rw [hi2Sib, hsibItems]; rfl)⟩, ?_, ?_⟩
    · intro it hit
      rcases List.mem_cons.mp hit with hEq | hit1
      · subst it
        exact hs0St.congr (hagFinal s0.addr hsibNeS0.symm hsepNeS0.symm (hcNe5 s0.addr (by simp)) huNeS0.symm hparNeS0.symm)
      · have hEq : it = sep := by simpa using hit1
        subst it
        have hsepSt2 : ItemStored o2 parAddr sep := hsepSt.congr (agreeStruct_insert_ne hsibNeSep.symm)
        exact (hsepSt2.reparent hlSep2).congr
          (agreeStruct_trans (agreeStruct_insert_ne (hcNe5 sep.addr (by simp)))
            (agreeStruct_trans (hagFree sep.addr hsepNeU) (hagPar' sep.addr hsepNePar)))
    · intro ch hch
      rcases List.mem_cons.mp hch with hEq | hch1
      · subst ch
        exact hsc0St.congr (fun a ha => hagFinal a
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
          (hnotC (by simp [ha]))
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
          (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
      · rcases List.mem_cons.mp hch1 with hEq | hch2
        · subst ch
          exact hsc1St.congr (fun a ha => hagFinal a
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
            (hnotC (by simp [ha]))
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
        · have hEq : ch = c := by simpa using hch2
          subst ch
          have hcSt3 : c.NodesStored o3 uAddr := hcSt.congr (fun a ha =>
            agreeStruct_trans
              (agreeStruct_insert_ne (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
              (agreeStruct_insert_ne (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm))
          exact (hcSt3.reparent hndC hlC3).congr (fun a ha =>
            agreeStruct_trans
              (hagFree a (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
              (hagPar' a (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm))
  have houtFinal : outer.NodesStored oFinal parAddr := houtSt.congr_ctxAddrs (fun a ha => hagFinal a
    (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
    (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
    (hnotC (by simp [ha]))
    (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm
    (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [ha])).symm)
  have hpreSeq : ∀ st u, st.exec ⟨reg3, oFinal ∪ frame⟩ = some u →
      (Step.seqList [
        .read reg4 child0Field reg18, .write reg6 item1Field reg7, .write reg6 child2Field reg18,
        .write reg7 parentField reg6, .ifEq reg18 rNull .skip (.write reg18 parentField reg6),
        dllUnlinkFreeStep reg4 reg19 reg20,
        .ifEq reg4 reg11 (writeNodeFieldsStep reg5 reg10 reg12 reg13 rNull reg16 reg17 rNull)
          (.ifEq reg4 reg12 (writeNodeFieldsStep reg5 reg10 reg11 reg13 rNull reg15 reg17 rNull)
            (writeNodeFieldsStep reg5 reg10 reg11 reg12 rNull reg15 reg16 rNull)),
        .read reg5 item0Field reg19, st]).exec ⟨reg, owned ∪ frame⟩ = some u := fun st u hu =>
    Step.exec_seq hstR1 (Step.exec_seq hstW1 (Step.exec_seq hstW2 (Step.exec_seq hstW3
      (Step.exec_seq hstIf (Step.exec_seq hstFree (Step.exec_seq hstPar (Step.exec_seq hstRead0 hu)))))))
  have hsibNewIn : sibNew.inOrder = sib.inOrder ++ [sep] ++ c.inOrder := by
    change interleave [sc0.inOrder, sc1.inOrder, c.inOrder] [s0, sep] =
      interleave (sib.children.map NTree.inOrder) sib.items ++ [sep] ++ c.inOrder
    rw [hsibItems, hscEq]; simp [interleave, List.append_assoc]
  have hsibNewPerm : sibNew.allAddrs.Perm (sib.addr :: s0.addr :: sep.addr :: (sc0.allAddrs ++ sc1.allAddrs ++ c.allAddrs)) := by
    refine (NTree.allAddrs_branch_perm sibNew).trans ?_
    simp only [sibNew, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil]
    rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
  by_cases hNil : lIts' ++ rIts = []
  · obtain ⟨hlNil, hrNil⟩ := List.append_eq_nil_iff.mp hNil
    have hlcNil : lCs' = [] := List.eq_nil_of_length_eq_zero (by rw [hlenL', hlNil]; rfl)
    have hrcNil : rCs = [] := List.eq_nil_of_length_eq_zero (by rw [hlenR, hrNil]; rfl)
    have h19Nil : reg3 reg19 = reg3 rNull := by
      dsimp only [reg3, reg2, reg1]; eval_upd; rw [hregNull, hNil]; rfl
    let regF := Function.update reg3 reg4 (.ptr parAddr)
    have hstEnd : (Step.ifEq reg19 rNull (.copy reg5 reg4) (.clear reg4)).exec ⟨reg3, oFinal ∪ frame⟩ =
        some ⟨regF, oFinal ∪ frame⟩ := by
      apply Step.exec_ifEq_true h19Nil
      have hr3P : reg3 reg5 = .ptr parAddr := by dsimp only [reg3, reg2, reg1]; eval_upd; exact hreg5
      simp only [Step.exec, Store.put, hr3P]; rfl
    have hitemsNew : outer.underItems (sibNew : UnderFocus (k + 2)) = items := by
      rw [← hinv.hitems]
      simp [NPath.underItems, NPath.leftInOrder, NPath.rightInOrder, UnderFocus.inOrder,
        hsibNewIn, interleavePrefix, interleaveSuffix, hlNil, hrNil, hlcNil, hrcNil, List.append_assoc]
    have hpermNew : (ctx.underAllAddrs uAddr c).Perm (uAddr :: outer.underAllAddrs parAddr (sibNew : UnderFocus (k + 2))) := by
      refine hctxPerm.trans ?_
      have hp2 := outer.ctxAddrs_under_perm parAddr (sibNew : UnderFocus (k + 2))
      refine (List.Perm.trans ?_ (hp2.symm.cons uAddr))
      rw [hlNil, hrNil, hlcNil, hrcNil]
      simp only [List.map_nil, List.flatMap_nil, UnderFocus.allAddrs]
      rw [List.perm_iff_count]; intro x
      have hsx := List.perm_iff_count.mp hsibPerm x
      have hnx := List.perm_iff_count.mp hsibNewPerm x
      simp only [List.count_append, List.count_cons, List.count_nil] at hsx hnx ⊢; omega
    have hndNew := (List.nodup_cons.mp ((hpermNew.nodup_iff).mp hinv.hnodup)).2
    have huNotNew := (List.nodup_cons.mp ((hpermNew.nodup_iff).mp hinv.hnodup)).1
    have hkeysNew : oFinal.keys = (outer.underAllAddrs parAddr (sibNew : UnderFocus (k + 2))).toFinset := by
      rw [hkeysFinal, hinv.hkeys]
      ext x; simp only [Finset.mem_erase, List.mem_toFinset]
      rw [hpermNew.mem_iff, List.mem_cons]
      exact ⟨fun ⟨hne, h⟩ => h.elim (fun e => (hne e).elim) id,
        fun hx => ⟨fun e => huNotNew (e ▸ hx), .inr hx⟩⟩
    have hparUnderSt : UnderFocus.NodesStored (h := k + 2) oFinal parAddr (outer.parentOf parAddr) sibNew := by
      refine ⟨⟨rPar', Finmap.lookup_insert _, hpPar'.trans hpPar,
        by rw [hc0Par', hlcNil, hrcNil]; rfl,
        by rw [hc1Par', hlcNil, hrcNil]; rfl,
        by rw [hc2Par', hlcNil, hrcNil]; rfl,
        by rw [hc3Par', hlcNil, hrcNil]; rfl,
        by rw [hi0Par', hNil]; rfl,
        by rw [hi1Par', hNil]; rfl,
        by rw [hi2Par', hNil]; rfl⟩, hsibNewSt⟩
    have hdllNew : ∀ d ≤ H, DLLAt oFinal (outer.underLevel d parAddr (sibNew : UnderFocus (k + 2))) := by
      intro d hd
      by_cases hdK : d = k + 1
      · subst hdK
        have hEq : outer.underLevel (k + 1) parAddr (sibNew : UnderFocus (k + 2)) = preK ++ sufK := by
          simp [preK, sufK, hlcNil, hrcNil, NPath.underLevel, UnderFocus.levelAt, NTree.levelAt, sibNew, List.append_assoc]
        rw [hEq]; exact hdllPar' _ hdllLevKF
      · have hEq : outer.underLevel d parAddr (sibNew : UnderFocus (k + 2)) = ctx.underLevel d uAddr c := by
          by_cases hle : d ≤ k + 1
          · have hsNLv : sibNew.levelAt d = sc0.levelAt d ++ sc1.levelAt d ++ c.levelAt d := by
              change (if d = k + 1 then _ else [sc0, sc1, c].flatMap (NTree.levelAt d)) = _
              simp [hdK, List.append_assoc]
            have hsLv : sib.levelAt d = sc0.levelAt d ++ sc1.levelAt d := by
              change (if d = k + 1 then _ else sib.children.flatMap (NTree.levelAt d)) = _
              rw [hscEq]; simp [hdK]
            simp only [ctx, NPath.underLevel, hle, show d ≤ k + 2 by omega, ↓reduceIte, UnderFocus.levelAt,
              show d ≠ k + 2 by omega, hdK, hsNLv, NPath.leftLevel, NPath.rightLevel, hlcNil, hrcNil,
              List.nil_append, List.flatMap_nil, List.flatMap_cons, List.append_nil, hsLv, List.append_assoc]
          · by_cases hd2 : d = k + 2
            · subst hd2; simp [ctx, NPath.underLevel, NPath.upperLevel, UnderFocus.levelAt]
            · simp [ctx, NPath.underLevel, NPath.upperLevel, hle, show ¬ d ≤ k + 2 by omega, hd2]
        rw [hEq]; exact hdllNeKF d hd hdK
    have hcreditDrop : underCredit outer (sibNew : UnderFocus (k + 2)) + 2 = underCredit ctx c := by
      change outer.credit + (degreeCredit 3 + (sc0.credit + (sc1.credit + (c.credit + 0)))) + 2 =
        (degreeCredit ((lIts' ++ [sep]).length + rIts.length + 1) +
          ((lCs' ++ [sib]).map NTree.credit).sum + (rCs.map NTree.credit).sum + outer.credit) + c.credit
      rw [hlNil, hrNil, hlcNil, hrcNil]
      have hsOld : sib.credit = degreeCredit 2 + (sc0.credit + (sc1.credit + 0)) := by
        change degreeCredit (sib.items.length + 1) + (sib.children.map NTree.credit).sum = _
        rw [hsibItems, hscEq]; rfl
      have hd3' : degreeCredit 3 = 0 := rfl
      have hd2' : degreeCredit 2 = 1 := rfl
      simp only [List.nil_append, List.length_singleton, List.length_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, hsOld, hd3', hd2']
      omega
    exact ⟨⟨regF, oFinal ∪ frame⟩, hpreSeq _ _ hstEnd,
      .inr ⟨k + 2, outer, parAddr, sibNew, oFinal,
        ⟨rfl, hdPar,
          by dsimp only [regF, reg3, reg2, reg1]; eval_upd; exact hregRoot,
          by dsimp only [regF, reg3, reg2, reg1]; eval_upd; exact hregNull,
          by dsimp only [regF]; eval_upd,
          hinv.hnonempty, hitemsNew, hndNew, hinv.hsorted, hkeysNew, houtFinal, hparUnderSt,
          hdllItemsF, hdllNew⟩, hcreditDrop⟩⟩
  · obtain ⟨i0, iRest, hItsEq⟩ := List.exists_cons_of_ne_nil hNil
    have h19Ne : reg3 reg19 ≠ reg3 rNull := by
      dsimp only [reg3, reg2, reg1]; eval_upd; rw [hregNull, hItsEq]; simp [optPtr]
    let regF := Function.update reg3 reg4 .nil
    have hstEnd : (Step.ifEq reg19 rNull (.copy reg5 reg4) (.clear reg4)).exec ⟨reg3, oFinal ∪ frame⟩ =
        some ⟨regF, oFinal ∪ frame⟩ := by
      apply Step.exec_ifEq_false h19Ne; simp [Step.exec, Store.put, regF]
    let parNew : NTree (k + 2) := ⟨parAddr, lIts' ++ rIts, lCs' ++ [sibNew] ++ rCs,
      by rw [hItsEq]; simp, by simp at hhi ⊢; omega, by simp [hlenL', hlenR]; omega⟩
    let newTree : NTree H := outer.plug parNew
    have hinOrd : newTree.inOrder = items := by
      rw [← hinv.hitems, outer.plug_inOrder parNew]
      have hparIn : parNew.inOrder =
          interleavePrefix (lCs'.map NTree.inOrder) lIts' ++ sibNew.inOrder ++ interleaveSuffix rIts (rCs.map NTree.inOrder) := by
        change interleave ((lCs' ++ [sibNew] ++ rCs).map NTree.inOrder) (lIts' ++ rIts) = _
        rw [List.map_append, List.map_append, List.map_singleton]
        exact interleave_split (lCs'.map NTree.inOrder) lIts' sibNew.inOrder rIts (rCs.map NTree.inOrder)
          (by simp [hlenL']) (by simp [hlenR])
      have hctxIn : ctx.underItems c =
          outer.leftInOrder ++ (interleavePrefix (lCs'.map NTree.inOrder) lIts' ++ sib.inOrder ++ [sep]) ++
          c.inOrder ++ interleaveSuffix rIts (rCs.map NTree.inOrder) ++ outer.rightInOrder := by
        simp only [ctx, NPath.underItems, NPath.leftInOrder, NPath.rightInOrder, UnderFocus.inOrder,
          List.map_append, List.map_singleton]
        rw [interleavePrefix_append_one (lCs'.map NTree.inOrder) lIts' sib.inOrder sep (by simp [hlenL'])]
        simp [List.append_assoc]
      rw [hparIn, hsibNewIn, hctxIn]; simp [List.append_assoc]
    have hlevEqK : newTree.levelAt (k + 1) = preK ++ sufK := by
      rw [outer.plug_levelAt_le parNew (by omega)]
      have hparLv : parNew.levelAt (k + 1) = lCs'.flatMap (NTree.levelAt (k + 1)) ++ [sib.addr] ++ rCs.flatMap (NTree.levelAt (k + 1)) := by
        change (if k + 1 = k + 2 then _ else (lCs' ++ [sibNew] ++ rCs).flatMap (NTree.levelAt (k + 1))) = _
        simp only [show k + 1 ≠ k + 2 by omega, ↓reduceIte, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, NTree.levelAt_self, List.append_nil]; rfl
      rw [hparLv]; simp [preK, sufK, List.append_assoc]
    have hlevEqNeK : ∀ d, d ≤ H → d ≠ k + 1 → newTree.levelAt d = ctx.underLevel d uAddr c := by
      intro d _ hne
      by_cases hle : d ≤ k + 1
      · rw [outer.plug_levelAt_le parNew (by omega)]
        have hsNLv : sibNew.levelAt d = sc0.levelAt d ++ sc1.levelAt d ++ c.levelAt d := by
          change (if d = k + 1 then _ else [sc0, sc1, c].flatMap (NTree.levelAt d)) = _
          simp [hne, List.append_assoc]
        have hsLv : sib.levelAt d = sc0.levelAt d ++ sc1.levelAt d := by
          change (if d = k + 1 then _ else sib.children.flatMap (NTree.levelAt d)) = _
          rw [hscEq]; simp [hne]
        have hparLv : parNew.levelAt d = lCs'.flatMap (NTree.levelAt d) ++ (sc0.levelAt d ++ sc1.levelAt d ++ c.levelAt d) ++
            rCs.flatMap (NTree.levelAt d) := by
          change (if d = k + 2 then _ else (lCs' ++ [sibNew] ++ rCs).flatMap (NTree.levelAt d)) = _
          simp only [show d ≠ k + 2 by omega, ↓reduceIte, List.flatMap_append, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, hsNLv]
        rw [hparLv]
        simp only [ctx, NPath.underLevel, hle, ↓reduceIte, NPath.leftLevel, NPath.rightLevel,
          UnderFocus.levelAt, hne, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hsLv, List.append_assoc]
      · by_cases hd2 : d = k + 2
        · subst hd2
          rw [outer.plug_levelAt_le parNew le_rfl, NTree.levelAt_self parNew]
          simp [parNew, NTree.rootAddr, ctx, NPath.underLevel, NPath.upperLevel]
        · rw [outer.plug_levelAt_gt parNew (by omega)]
          simp [ctx, NPath.underLevel, NPath.upperLevel, hle, hd2]
    have hpermNew : (ctx.underAllAddrs uAddr c).Perm (uAddr :: newTree.allAddrs) := by
      refine hctxPerm.trans ?_
      have hp2 := outer.ctxAddrs_plug_perm parNew
      refine (List.Perm.trans ?_ (hp2.symm.cons uAddr))
      have hparP := NTree.allAddrs_branch_perm parNew
      rw [List.perm_iff_count]; intro x
      have hsx := List.perm_iff_count.mp hsibPerm x
      have hpx := List.perm_iff_count.mp hparP x
      have hnx := List.perm_iff_count.mp hsibNewPerm x
      simp only [parNew, List.map_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.count_append, List.count_cons, List.count_nil] at hsx hpx hnx ⊢
      omega
    have hndNew := (List.nodup_cons.mp ((hpermNew.nodup_iff).mp hinv.hnodup)).2
    have huNotNew := (List.nodup_cons.mp ((hpermNew.nodup_iff).mp hinv.hnodup)).1
    have hkeysNew : oFinal.keys = newTree.allAddrs.toFinset := by
      rw [hkeysFinal, hinv.hkeys]
      ext x; simp only [Finset.mem_erase, List.mem_toFinset]
      rw [hpermNew.mem_iff, List.mem_cons]
      exact ⟨fun ⟨hne, h⟩ => h.elim (fun e => (hne e).elim) id,
        fun hx => ⟨fun e => huNotNew (e ▸ hx), .inr hx⟩⟩
    have hcreditLe : newTree.credit ≤ underCredit ctx c + 2 := by
      rw [outer.plug_credit parNew]
      have hparCr : degreeCredit ((lIts' ++ rIts).length + 1) ≤ 2 := degreeCredit_le_two _
      have hsOld : sib.credit = degreeCredit 2 + (sc0.credit + (sc1.credit + 0)) := by
        change degreeCredit (sib.items.length + 1) + (sib.children.map NTree.credit).sum = _
        rw [hsibItems, hscEq]; rfl
      have hsNCr : sibNew.credit = sc0.credit + sc1.credit + c.credit := by
        change degreeCredit 3 + (sc0.credit + (sc1.credit + (c.credit + 0))) = _
        have : degreeCredit 3 = 0 := rfl; omega
      change outer.credit + (degreeCredit ((lIts' ++ rIts).length + 1) +
        ((lCs' ++ [sibNew] ++ rCs).map NTree.credit).sum) ≤
        (degreeCredit ((lIts' ++ [sep]).length + rIts.length + 1) +
          ((lCs' ++ [sib]).map NTree.credit).sum + (rCs.map NTree.credit).sum + outer.credit) + c.credit + 2
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
        hsOld, hsNCr]
      omega
    have hparChEq : ∀ j : ℕ,
        (lCs' ++ [sib] ++ rCs)[j]?.map NTree.rootAddr = parNew.children[j]?.map NTree.rootAddr := fun j => by
      rw [← List.getElem?_map, ← List.getElem?_map]; congr 1
      simp [parNew, sibNew, NTree.rootAddr, List.map_append]; rfl
    have hnodesNew : newTree.NodesStored oFinal newTree.rootAddr := by
      rw [outer.plug_rootAddr parNew, NPath.NodesStored_plug]
      refine ⟨houtFinal, ?_⟩
      refine ⟨⟨rPar', Finmap.lookup_insert _, (hpPar'.trans hpPar).trans rfl,
        hc0Par'.trans (by rw [hparChEq 0]), hc1Par'.trans (by rw [hparChEq 1]),
        hc2Par'.trans (by rw [hparChEq 2]), hc3Par'.trans (by rw [hparChEq 3]),
        hi0Par', hi1Par', hi2Par'⟩, ?_, ?_⟩
      · intro it hit
        rcases List.mem_append.mp hit with hL | hR
        · have hitMem : it.addr ∈ lIts'.map Item.addr := List.mem_map.mpr ⟨it, hL, rfl⟩
          exact (hitsPar it (by simp [hL])).congr (hagFinal it.addr
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (hnotC (by simp [hitMem]))
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm)
        · have hitMem : it.addr ∈ rIts.map Item.addr := List.mem_map.mpr ⟨it, hR, rfl⟩
          exact (hitsPar it (by simp [hR])).congr (hagFinal it.addr
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (hnotC (by simp [hitMem]))
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm
            (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [hitMem])).symm)
      · intro ch hch
        simp only [parNew, List.mem_append, List.mem_singleton] at hch
        rcases hch with (hL | hEq) | hR
        · exact (hlchPar ch (by simp [hL])).congr (fun a ha =>
            have haMem : a ∈ lCs'.flatMap NTree.allAddrs := List.mem_flatMap.mpr ⟨ch, hL, ha⟩
            hagFinal a
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (hnotC (by simp [haMem]))
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm)
        · subst ch; exact hsibNewSt
        · exact (hrchPar ch hR).congr (fun a ha =>
            have haMem : a ∈ rCs.flatMap NTree.allAddrs := List.mem_flatMap.mpr ⟨ch, hR, ha⟩
            hagFinal a
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (hnotC (by simp [haMem]))
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm
              (nodup_ne_of_mem_lr hndFlat (by simp) (by simp [haMem])).symm)
    have hdllNew : ∀ d ≤ H, DLLAt oFinal (newTree.levelAt d) := by
      intro d hd
      by_cases hdK : d = k + 1
      · subst hdK; rw [hlevEqK]; exact hdllPar' _ hdllLevKF
      · rw [hlevEqNeK d hd hdK]; exact hdllNeKF d hd hdK
    exact ⟨⟨regF, oFinal ∪ frame⟩, hpreSeq _ _ hstEnd,
      .inl ⟨newTree.rootAddr, newTree.credit, oFinal, rfl, hdPar,
        by dsimp only [regF, reg3, reg2, reg1]; eval_upd; rw [hregRoot, outer.plug_rootAddr parNew]; rfl,
        by dsimp only [regF, reg3, reg2, reg1]; eval_upd; exact hregNull,
        by dsimp only [regF]; eval_upd,
        ⟨H, newTree, rfl, hinOrd, hndNew, hinv.hsorted, hkeysNew, hnodesNew, hinOrd ▸ hdllItemsF, hdllNew, rfl⟩,
        hcreditLe⟩⟩

end DCH.Unified.Merger.FingerTree24Mut
