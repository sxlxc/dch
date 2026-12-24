module

public import DCH.Unified.Merger.FingerTree24Mut.Core
import Mathlib.Tactic

/-! Amortized `O(1)` insertion (`insertAfterRoutine`, `insertBeforeRoutine`) and upward split loop (`splitLoopRoutine`) for mutable `(2,4)`-finger-trees. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24Mut

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open DCH.Unified.Merger.FingerTree24
open scoped Classical

local macro "eval_upd" : tactic =>
  `(tactic| repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (by decide)]))

/-- Carry-split loop invariant at height `h` inside `ctx : NPath h H`. -/
structure SplitInv {h H : ℕ} (ctx : NPath h H) (fL fR : NTree h) (mid : Item)
    (items : List Item) (owned : Rows) (s : Store24) (frame : Rows) : Prop where
  hheap : s.heap = owned ∪ frame
  hdisj : owned.Disjoint frame
  hregRoot : s.reg rRoot = .ptr (ctx.rootOf fL.rootAddr)
  hregNull : s.reg rNull = .nil
  hregL : s.reg reg5 = .ptr fL.rootAddr
  hregMid : s.reg reg6 = .ptr mid.addr
  hregR : s.reg reg7 = .ptr fR.rootAddr
  hitems : ctx.splitItems fL fR mid = items
  hnodup : (ctx.splitAllAddrs fL fR mid).Nodup
  hsorted : List.Pairwise (· < ·) (items.map Item.key)
  hkeys : owned.keys = (ctx.splitAllAddrs fL fR mid).toFinset
  hctxNodes : ctx.NodesStored owned fL.rootAddr
  hfLNodes : fL.NodesStored owned (ctx.parentOf fL.rootAddr)
  hfRNodes : fR.NodesStored owned fR.rootAddr
  hmidNode : ∃ hMid, ItemStored owned hMid mid
  hdllI : DLLAt owned (items.map Item.addr)
  hdllN : ∀ d ≤ H, DLLAt owned (ctx.splitLevel d fL fR)

def splitCredit {h H : ℕ} (ctx : NPath h H) (fL fR : NTree h) : ℕ :=
  ctx.credit + fL.credit + fR.credit

/-- Root split step: allocates a new root with children `(reg5, reg7)` and item `reg6`. -/
def rootSplitStep : Step R 10 :=
  Step.seqList [
    .alloc reg9,
    .write reg9 prevField reg9,
    .write reg9 nextField rNull,
    .write reg9 parentField reg9,
    .write reg9 child0Field reg5,
    .write reg9 child1Field reg7,
    .write reg9 item0Field reg6,
    .write reg5 parentField reg9,
    .write reg7 parentField reg9,
    .write reg6 parentField reg9,
    .copy reg9 rRoot,
    .clear reg6
  ]

/-- Loads `reg8`'s (`par`) children & items into `reg10..reg14` and `reg15..reg18`,
inserting `(reg6 = mid, reg7 = fR)` immediately after `reg5 = fL`. -/
def loadInsertParStep : Step R 10 :=
  Step.seqList [
    .read reg8 child0Field reg10,
    .read reg8 child1Field reg11,
    .read reg8 child2Field reg12,
    .read reg8 child3Field reg13,
    .read reg8 item0Field reg15,
    .read reg8 item1Field reg16,
    .read reg8 item2Field reg17,
    .ifEq reg5 reg10
      (Step.seqList [
        .copy reg13 reg14, .copy reg12 reg13, .copy reg11 reg12, .copy reg7 reg11,
        .copy reg17 reg18, .copy reg16 reg17, .copy reg15 reg16, .copy reg6 reg15])
      (.ifEq reg5 reg11
        (Step.seqList [
          .copy reg13 reg14, .copy reg12 reg13, .copy reg7 reg12,
          .copy reg17 reg18, .copy reg16 reg17, .copy reg6 reg16])
        (.ifEq reg5 reg12
          (Step.seqList [
            .copy reg13 reg14, .copy reg7 reg13,
            .copy reg17 reg18, .copy reg6 reg17])
          (Step.seqList [.copy reg7 reg14, .copy reg6 reg18])))
  ]

/-- Commits the updated parent `reg8` either without split (`reg18 == rNull`) or by
splitting into `reg8` (degree 3) + freshly allocated `reg9` (degree 2) and promoting `reg17`. -/
def commitParStep : Step R 10 :=
  .ifEq reg18 rNull
    (Step.seqList [
      writeNodeFieldsStep reg8 reg10 reg11 reg12 reg13 reg15 reg16 reg17,
      .write reg7 parentField reg8,
      .write reg6 parentField reg8,
      .clear reg6
    ])
    (Step.seqList [
      .alloc reg9,
      dllSpliceAfterStep reg8 reg9 reg19,
      writeNodeFieldsStep reg8 reg10 reg11 reg12 rNull reg15 reg16 rNull,
      .write reg7 parentField reg8,
      .write reg6 parentField reg8,
      .write reg9 parentField reg9,
      writeNodeFieldsStep reg9 reg13 reg14 rNull rNull reg18 rNull rNull,
      .write reg13 parentField reg9,
      .write reg14 parentField reg9,
      .write reg18 parentField reg9,
      .copy reg8 reg5,
      .copy reg17 reg6,
      .copy reg9 reg7
    ])

/-- One iteration of the upward carry-split loop. -/
def splitStep : Step R 10 :=
  .seq (.read reg5 parentField reg8)
    (.ifEq reg8 reg5 rootSplitStep (.seq loadInsertParStep commitParStep))

/-- Shared upward split loop: runs while `reg6 ≠ rNull`. -/
def splitLoopRoutine : Prog24 :=
  repeatWhileNeq reg6 rNull rGuard (splitStep.toRoutine rGuard)

theorem rootSplitStep_exec {H : ℕ} {fL fR : NTree H} {mid : Item}
    {items : List Item} {owned frame : Rows} {s : Store24}
    (inv : SplitInv NPath.top fL fR mid items owned s frame) :
    ∃ t owned' root',
      rootSplitStep.exec s = some t ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      t.reg rRoot = .ptr root' ∧ t.reg reg6 = .nil ∧ t.reg rNull = .nil ∧
      t.reg reg4 = s.reg reg4 ∧
      Tree24Model root' items (splitCredit NPath.top fL fR + 1) owned' ∧
      owned'.keys.card = owned.keys.card + 1 := by
  have hsEq : s = ⟨s.reg, owned ∪ frame⟩ := by cases s; cases inv.hheap; rfl
  have hndPerm := (NPath.ctxAddrs_split_perm NPath.top fL fR mid).nodup_iff.mp inv.hnodup
  simp only [NPath.ctxAddrs, NPath.leftInOrder, NPath.rightInOrder, NPath.leftLevel,
    NPath.rightLevel, NPath.upperLevel, List.map_nil, List.nil_append, List.append_nil] at hndPerm
  have hnilCtx : ((List.range (H + 1)).map (fun d => if d ≤ H then ([] : List ℕ) else [])).flatten = [] := by
    rw [List.flatten_eq_nil_iff]; intro l hl; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl; split_ifs <;> rfl
  rw [hnilCtx, List.nil_append] at hndPerm
  have hnd1 := List.nodup_append.mp hndPerm
  have hnd2 := List.nodup_append.mp hnd1.1
  have hndL : fL.allAddrs.Nodup := hnd2.1
  have hndR : fR.allAddrs.Nodup := hnd1.2.1
  have hfLrootMem : fL.rootAddr ∈ fL.allAddrs :=
    List.mem_append_right _ ((fL.mem_allNodeAddrs_iff fL.rootAddr).mpr ⟨H, le_rfl, by rw [fL.levelAt_self]; simp⟩)
  have hfRrootMem : fR.rootAddr ∈ fR.allAddrs :=
    List.mem_append_right _ ((fR.mem_allNodeAddrs_iff fR.rootAddr).mpr ⟨H, le_rfl, by rw [fR.levelAt_self]; simp⟩)
  have hLneR : ∀ a ∈ fL.allAddrs, a ∉ fR.allAddrs := fun a ha hb => hnd1.2.2 a (by simp [ha]) a hb rfl
  have hLneMid : ∀ a ∈ fL.allAddrs, a ≠ mid.addr := fun a ha eq => hnd2.2.2 a ha mid.addr (by simp) eq
  have hRneMid : ∀ a ∈ fR.allAddrs, a ≠ mid.addr := fun a ha eq => hnd1.2.2 mid.addr (by simp) a ha eq.symm
  obtain ⟨halloc, hnotO, hnotF, hdisj0⟩ := exec_alloc_owned reg9 s.reg owned frame inv.hdisj
  let newA := (owned ∪ frame).keys.sup Nat.succ
  have hnotIn : newA ∉ NPath.top.splitAllAddrs fL fR mid := fun hm =>
    hnotO (Finmap.mem_keys.mp (inv.hkeys ▸ List.mem_toFinset.mpr hm))
  have hnewNeL : ∀ a ∈ fL.allAddrs, a ≠ newA := fun a ha eq =>
    hnotIn ((NPath.ctxAddrs_split_perm NPath.top fL fR mid).mem_iff.mpr (by subst eq; simp [ha]))
  have hnewNeR : ∀ a ∈ fR.allAddrs, a ≠ newA := fun a ha eq =>
    hnotIn ((NPath.ctxAddrs_split_perm NPath.top fL fR mid).mem_iff.mpr (by subst eq; simp [ha]))
  have hnewNeMid : mid.addr ≠ newA := fun eq =>
    hnotIn ((NPath.ctxAddrs_split_perm NPath.top fL fR mid).mem_iff.mpr (by simp [eq]))
  let reg1 := Function.update s.reg reg9 (.ptr newA)
  have hr1_9 : reg1 reg9 = .ptr newA := Function.update_self ..
  have hr1_5 : reg1 reg5 = .ptr fL.rootAddr := by dsimp [reg1]; rw [Function.update_of_ne (by decide)]; exact inv.hregL
  have hr1_6 : reg1 reg6 = .ptr mid.addr := by dsimp [reg1]; rw [Function.update_of_ne (by decide)]; exact inv.hregMid
  have hr1_7 : reg1 reg7 = .ptr fR.rootAddr := by dsimp [reg1]; rw [Function.update_of_ne (by decide)]; exact inv.hregR
  have hr1_Null : reg1 rNull = .nil := by dsimp [reg1]; rw [Function.update_of_ne (by decide)]; exact inv.hregNull
  let r0 : Record := fun _ => .nil
  let r1 := Function.update r0 prevField (.ptr newA)
  let r2 := Function.update r1 nextField .nil
  let r3 := Function.update r2 parentField (.ptr newA)
  let r4 := Function.update r3 child0Field (.ptr fL.rootAddr)
  let r5 := Function.update r4 child1Field (.ptr fR.rootAddr)
  let rootR := Function.update r5 item0Field (.ptr mid.addr)
  let o1 := owned.insert newA rootR
  have hdisj1 : o1.Disjoint frame := rows_disjoint_insert_left inv.hdisj hnotF
  have hlkL : ∃ rowL, owned.lookup fL.rootAddr = some rowL := by
    cases H with
    | zero => obtain ⟨⟨row, hl, _⟩, _⟩ := inv.hfLNodes; exact ⟨row, hl⟩
    | succ _ => obtain ⟨⟨row, hl, _⟩, _, _⟩ := inv.hfLNodes; exact ⟨row, hl⟩
  obtain ⟨rowL, hrowL⟩ := hlkL
  have hlkR : ∃ rowR, owned.lookup fR.rootAddr = some rowR := by
    cases H with
    | zero => obtain ⟨⟨row, hl, _⟩, _⟩ := inv.hfRNodes; exact ⟨row, hl⟩
    | succ _ => obtain ⟨⟨row, hl, _⟩, _, _⟩ := inv.hfRNodes; exact ⟨row, hl⟩
  obtain ⟨rowR, hrowR⟩ := hlkR
  obtain ⟨hMid, rowM, hrowM, hMrest⟩ := inv.hmidNode
  have hrowL1 : o1.lookup fL.rootAddr = some rowL := by
    rw [Finmap.lookup_insert_of_ne _ (hnewNeL _ hfLrootMem)]; exact hrowL
  let o2 := o1.insert fL.rootAddr (Function.update rowL parentField (.ptr newA))
  have hdisj2 : o2.Disjoint frame :=
    rows_disjoint_insert_left hdisj1 (fun hf => inv.hdisj _ (Finmap.mem_of_lookup_eq_some hrowL) hf)
  have hrowR2 : o2.lookup fR.rootAddr = some rowR := by
    rw [Finmap.lookup_insert_of_ne _ (show fR.rootAddr ≠ fL.rootAddr from fun eq => hLneR _ hfLrootMem (eq ▸ hfRrootMem)),
      Finmap.lookup_insert_of_ne _ (hnewNeR _ hfRrootMem)]; exact hrowR
  let o3 := o2.insert fR.rootAddr (Function.update rowR parentField (.ptr newA))
  have hdisj3 : o3.Disjoint frame :=
    rows_disjoint_insert_left hdisj2 (fun hf => inv.hdisj _ (Finmap.mem_of_lookup_eq_some hrowR) hf)
  have hrowM3 : o3.lookup mid.addr = some rowM := by
    rw [Finmap.lookup_insert_of_ne _ (fun eq => hRneMid _ hfRrootMem eq.symm),
      Finmap.lookup_insert_of_ne _ (fun eq => hLneMid _ hfLrootMem eq.symm),
      Finmap.lookup_insert_of_ne _ hnewNeMid]; exact hrowM
  let o4 := o3.insert mid.addr (Function.update rowM parentField (.ptr newA))
  have hdisj4 : o4.Disjoint frame :=
    rows_disjoint_insert_left hdisj3 (fun hf => inv.hdisj _ (Finmap.mem_of_lookup_eq_some hrowM) hf)
  let reg2 := Function.update reg1 rRoot (.ptr newA)
  let reg3 := Function.update reg2 reg6 .nil
  let t : Store24 := ⟨reg3, o4 ∪ frame⟩
  have hexec : rootSplitStep.exec s = some t := by
    rw [hsEq]
    refine Step.exec_seq halloc ?_
    refine Step.exec_seq (by
      simpa [hr1_9, r1, r0, rows_insert_same] using
        exec_write_owned (b := reg9) (f := prevField) (v := reg9) hr1_9 (Finmap.lookup_insert _) hdisj0) ?_
    refine Step.exec_seq (by
      simpa [hr1_Null, r2, rows_insert_same] using
        exec_write_owned (b := reg9) (f := nextField) (v := rNull) hr1_9 (Finmap.lookup_insert _) (rows_disjoint_insert_left inv.hdisj hnotF)) ?_
    refine Step.exec_seq (by
      simpa [hr1_9, r3, rows_insert_same] using
        exec_write_owned (b := reg9) (f := parentField) (v := reg9) hr1_9 (Finmap.lookup_insert _) (rows_disjoint_insert_left inv.hdisj hnotF)) ?_
    refine Step.exec_seq (by
      simpa [hr1_5, r4, rows_insert_same] using
        exec_write_owned (b := reg9) (f := child0Field) (v := reg5) hr1_9 (Finmap.lookup_insert _) (rows_disjoint_insert_left inv.hdisj hnotF)) ?_
    refine Step.exec_seq (by
      simpa [hr1_7, r5, rows_insert_same] using
        exec_write_owned (b := reg9) (f := child1Field) (v := reg7) hr1_9 (Finmap.lookup_insert _) (rows_disjoint_insert_left inv.hdisj hnotF)) ?_
    refine Step.exec_seq (by
      simpa [hr1_6, rootR, o1, rows_insert_same] using
        exec_write_owned (b := reg9) (f := item0Field) (v := reg6) hr1_9 (Finmap.lookup_insert _) (rows_disjoint_insert_left inv.hdisj hnotF)) ?_
    refine Step.exec_seq (by
      simpa [hr1_9, o2] using
        exec_write_owned (b := reg5) (f := parentField) (v := reg9) hr1_5 hrowL1 hdisj1) ?_
    refine Step.exec_seq (by
      simpa [hr1_9, o3] using
        exec_write_owned (b := reg7) (f := parentField) (v := reg9) hr1_7 hrowR2 hdisj2) ?_
    refine Step.exec_seq (by
      simpa [hr1_9, o4] using
        exec_write_owned (b := reg6) (f := parentField) (v := reg9) hr1_6 hrowM3 hdisj3) ?_
    refine Step.exec_seq (by
      simpa [Store.put, hr1_9, reg2] using Step.exec_copy (F := 10) reg9 rRoot ⟨reg1, o4 ∪ frame⟩) ?_
    simpa [Step.seqList, Store.put, reg3, t] using Step.exec_clear (F := 10) reg6 ⟨reg2, o4 ∪ frame⟩
  let newT : NTree (H + 1) := ⟨newA, [mid], [fL, fR], by simp, by simp, by simp⟩
  have hnewInOrder : newT.inOrder = items := by
    rw [← inv.hitems]
    simp [newT, NTree.inOrder, interleave, NPath.splitItems, NPath.leftInOrder, NPath.rightInOrder]
  have hnewPerm : newT.allAddrs.Perm (newA :: NPath.top.splitAllAddrs fL fR mid) := by
    have h1 := newT.allAddrs_branch_perm
    have h2 := (NPath.ctxAddrs_split_perm NPath.top fL fR mid).symm
    refine h1.trans ?_
    refine (List.Perm.cons newA ?_).trans (List.Perm.cons newA h2)
    simp only [newT, List.map_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      NPath.ctxAddrs, NPath.leftInOrder, NPath.rightInOrder, NPath.leftLevel, NPath.rightLevel,
      NPath.upperLevel, List.map_nil, List.nil_append, hnilCtx]
    rw [List.perm_iff_count]; intro x; simp only [List.append_eq, List.count_append]; omega
  have hnewNodup : newT.allAddrs.Nodup :=
    hnewPerm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnotIn, inv.hnodup⟩)
  have hkeys4 : o4.keys = insert newA owned.keys := by
    rw [keys_insert_of_lookup hrowM3, keys_insert_of_lookup hrowR2, keys_insert_of_lookup hrowL1]
    exact keys_insert_eq owned newA rootR
  have hkeysT : o4.keys = newT.allAddrs.toFinset := by
    rw [hkeys4, inv.hkeys]
    ext a
    simp only [Finset.mem_insert, List.mem_toFinset, hnewPerm.mem_iff, List.mem_cons]
  have hcard : o4.keys.card = owned.keys.card + 1 := by
    rw [hkeys4, Finset.card_insert_of_notMem (by rwa [Finmap.mem_keys])]
  have hnodesT : newT.NodesStored o4 newT.rootAddr := by
    have hrootLk : o4.lookup newA = some rootR := by
      rw [Finmap.lookup_insert_of_ne _ hnewNeMid.symm,
        Finmap.lookup_insert_of_ne _ (hnewNeR _ hfRrootMem).symm,
        Finmap.lookup_insert_of_ne _ (hnewNeL _ hfLrootMem).symm]
      exact Finmap.lookup_insert _
    refine ⟨⟨rootR, hrootLk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · change rootR parentField = .ptr newA
      dsimp only [rootR, r5, r4, r3]; eval_upd
    · change rootR child0Field = .ptr fL.rootAddr
      dsimp only [rootR, r5, r4]; eval_upd
    · change rootR child1Field = .ptr fR.rootAddr
      dsimp only [rootR, r5]; eval_upd
    · change rootR child2Field = .nil
      dsimp only [rootR, r5, r4, r3, r2, r1, r0]; eval_upd
    · change rootR child3Field = .nil
      dsimp only [rootR, r5, r4, r3, r2, r1, r0]; eval_upd
    · change rootR item0Field = .ptr mid.addr
      dsimp only [rootR]; eval_upd
    · change rootR item1Field = .nil
      dsimp only [rootR, r5, r4, r3, r2, r1, r0]; eval_upd
    · change rootR item2Field = .nil
      dsimp only [rootR, r5, r4, r3, r2, r1, r0]; eval_upd
    · intro it hit
      have heq : it = mid := by simpa [newT] using hit
      subst it
      have hM3 : ItemStored o3 hMid mid :=
        ItemStored.congr ⟨rowM, hrowM, hMrest⟩
          (agreeStruct_trans (agreeStruct_insert_ne hnewNeMid)
            (agreeStruct_trans (agreeStruct_insert_ne (hLneMid _ hfLrootMem).symm)
              (agreeStruct_insert_ne (hRneMid _ hfRrootMem).symm)))
      exact hM3.reparent hrowM3
    · intro c hc
      have hcc : c = fL ∨ c = fR := by simpa [newT] using hc
      rcases hcc with hcEq | hcEq
      · subst c
        have hL1 : fL.NodesStored o1 fL.rootAddr :=
          inv.hfLNodes.congr (fun a ha => agreeStruct_insert_ne (hnewNeL a ha))
        have hL2 : fL.NodesStored o2 newA := hL1.reparent hndL hrowL1
        exact hL2.congr (fun a ha => agreeStruct_trans
          (agreeStruct_insert_ne (show a ≠ fR.rootAddr from fun eq => hLneR a ha (eq ▸ hfRrootMem)))
          (agreeStruct_insert_ne (hLneMid a ha)))
      · subst c
        have hR2 : fR.NodesStored o2 fR.rootAddr :=
          inv.hfRNodes.congr (fun a ha => agreeStruct_trans
            (agreeStruct_insert_ne (hnewNeR a ha))
            (agreeStruct_insert_ne (show a ≠ fL.rootAddr from fun eq => hLneR _ hfLrootMem (eq ▸ ha))))
        have hR3 : fR.NodesStored o3 newA := hR2.reparent hndR hrowR2
        exact hR3.congr (fun a ha => agreeStruct_insert_ne (hRneMid a ha))
  have hdllStep : ∀ L, newA ∉ L → DLLAt owned L → DLLAt o4 L := by
    intro L hnotL hd
    exact (((hd.congr_insert_fresh hnotL).congr_insert_struct hrowL1 (by decide : 2 ≤ parentField.val)).congr_insert_struct
      hrowR2 (by decide : 2 ≤ parentField.val)).congr_insert_struct hrowM3 (by decide : 2 ≤ parentField.val)
  have hdllI : DLLAt o4 (newT.inOrder.map Item.addr) := by
    rw [hnewInOrder]
    apply hdllStep _ (fun hm => hnotIn (by rw [← inv.hitems] at hm; exact List.mem_append_left _ hm)) inv.hdllI
  have hdllN : ∀ d ≤ H + 1, DLLAt o4 (newT.levelAt d) := by
    intro d hd
    by_cases htop : d = H + 1
    · subst d
      have hlevTop : newT.levelAt (H + 1) = [newA] := by simp [newT, NTree.levelAt]
      rw [hlevTop]
      intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      have hrootLk : o4.lookup newA = some rootR := by
        rw [Finmap.lookup_insert_of_ne _ hnewNeMid.symm,
          Finmap.lookup_insert_of_ne _ (hnewNeR _ hfRrootMem).symm,
          Finmap.lookup_insert_of_ne _ (hnewNeL _ hfLrootMem).symm]
        exact Finmap.lookup_insert _
      refine ⟨rootR, hrootLk, ?_, ?_⟩
      · change rootR prevField = .ptr newA
        dsimp only [rootR, r5, r4, r3, r2, r1]; eval_upd
      · change rootR nextField = .nil
        dsimp only [rootR, r5, r4, r3, r2]; eval_upd
    · have hleH : d ≤ H := by omega
      have hlevEq : newT.levelAt d = NPath.top.splitLevel d fL fR := by
        simp [newT, NTree.levelAt, htop, NPath.splitLevel, hleH, NPath.leftLevel, NPath.rightLevel]
      rw [hlevEq]
      refine hdllStep _ (fun hm => hnotIn ?_) (inv.hdllN d hleH)
      exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), rfl⟩, hm⟩)
  have hcred : splitCredit NPath.top fL fR + 1 = newT.credit := by
    simp [splitCredit, NPath.credit, newT, NTree.credit, degreeCredit]; omega
  refine ⟨t, o4, newA, hexec, rfl, hdisj4, ?_, ?_, ?_, ?_,
    ⟨H + 1, newT, rfl, hnewInOrder, hnewNodup, inv.hsorted, hkeysT, hnodesT, hdllI, hdllN, hcred⟩, hcard⟩
  · simp [t, reg3, reg2, Function.update_of_ne (by decide : rRoot ≠ reg6)]
  · simp [t, reg3]
  · simp [t, reg3, reg2, reg1,
      Function.update_of_ne (by decide : rNull ≠ reg6),
      Function.update_of_ne (by decide : rNull ≠ rRoot),
      Function.update_of_ne (by decide : rNull ≠ reg9), inv.hregNull]
  · simp [t, reg3, reg2, reg1,
      Function.update_of_ne (by decide : reg4 ≠ reg6),
      Function.update_of_ne (by decide : reg4 ≠ rRoot),
      Function.update_of_ne (by decide : reg4 ≠ reg9)]

theorem loadInsertParStep_exec {h H : ℕ} {parAddr : ℕ}
    {lIts rIts : List Item} {lCs rCs : List (NTree h)}
    {hlenL : lCs.length = lIts.length} {hlenR : rCs.length = rIts.length}
    {hlo : 1 ≤ lIts.length + rIts.length} {hhi : lIts.length + rIts.length ≤ 3}
    {outer : NPath (h + 1) H} {fL fR : NTree h} {mid : Item}
    {items : List Item} {owned frame : Rows} {s : Store24}
    (inv : SplitInv (.up parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer) fL fR mid items owned s frame)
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

theorem commitParStep_absorb_exec {h H : ℕ} {parAddr : ℕ}
    {lIts rIts : List Item} {lCs rCs : List (NTree h)}
    {hlenL : lCs.length = lIts.length} {hlenR : rCs.length = rIts.length}
    {hlo : 1 ≤ lIts.length + rIts.length} {hhi : lIts.length + rIts.length ≤ 3}
    {outer : NPath (h + 1) H} {fL fR : NTree h} {mid : Item}
    {items : List Item} {owned frame : Rows} {s0 : Store24} {reg : Fin R → Word}
    (inv : SplitInv (.up parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer) fL fR mid items owned s0 frame)
    (hlt : lIts.length + rIts.length < 3)
    (hrRoot : reg rRoot = .ptr (outer.rootOf parAddr))
    (hrNull : reg rNull = .nil)
    (hrMid : reg reg6 = .ptr mid.addr)
    (hrR : reg reg7 = .ptr fR.rootAddr)
    (hrPar : reg reg8 = .ptr parAddr)
    (hr10 : reg reg10 = optPtr ((lCs ++ [fL, fR] ++ rCs)[0]?.map NTree.rootAddr))
    (hr11 : reg reg11 = optPtr ((lCs ++ [fL, fR] ++ rCs)[1]?.map NTree.rootAddr))
    (hr12 : reg reg12 = optPtr ((lCs ++ [fL, fR] ++ rCs)[2]?.map NTree.rootAddr))
    (hr13 : reg reg13 = optPtr ((lCs ++ [fL, fR] ++ rCs)[3]?.map NTree.rootAddr))
    (hr15 : reg reg15 = optPtr ((lIts ++ [mid] ++ rIts)[0]?.map Item.addr))
    (hr16 : reg reg16 = optPtr ((lIts ++ [mid] ++ rIts)[1]?.map Item.addr))
    (hr17 : reg reg17 = optPtr ((lIts ++ [mid] ++ rIts)[2]?.map Item.addr))
    (hr18 : reg reg18 = optPtr ((lIts ++ [mid] ++ rIts)[3]?.map Item.addr)) :
    ∃ t owned' phi',
      commitParStep.exec ⟨reg, owned ∪ frame⟩ = some t ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      t.reg rRoot = .ptr (outer.rootOf parAddr) ∧ t.reg reg6 = .nil ∧ t.reg rNull = .nil ∧
      t.reg reg4 = reg reg4 ∧
      Tree24Model (outer.rootOf parAddr) items phi' owned' ∧
      phi' ≤ splitCredit (.up parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer) fL fR + 2 ∧
      owned'.keys.card = owned.keys.card := by
  let ctx := NPath.up parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer
  let allCs := lCs ++ [fL, fR] ++ rCs
  let allIts := lIts ++ [mid] ++ rIts
  have h18Nil : reg reg18 = .nil := by
    have hnone : (lIts ++ [mid] ++ rIts)[3]? = none := List.getElem?_eq_none (by simp; omega)
    rw [hnone] at hr18; exact hr18
  obtain ⟨⟨rowP, hlP, hparP, _⟩, hitsP, hlchP, hrchP, houtP⟩ := inv.hctxNodes
  have hlkR : ∃ rowR, owned.lookup fR.rootAddr = some rowR := by
    cases h with
    | zero => obtain ⟨⟨row, hl, _⟩, _⟩ := inv.hfRNodes; exact ⟨row, hl⟩
    | succ _ => obtain ⟨⟨row, hl, _⟩, _, _⟩ := inv.hfRNodes; exact ⟨row, hl⟩
  obtain ⟨rowR, hrowR⟩ := hlkR
  obtain ⟨hMid, rowM, hrowM, hMrest⟩ := inv.hmidNode
  -- Pairwise distinctness from `ctxAddrs_split_perm` + `ctxAddrs_up_perm`
  have hpAll : (ctx.splitAllAddrs fL fR mid).Perm
      (outer.ctxAddrs ++ [parAddr] ++ lIts.map Item.addr ++ rIts.map Item.addr ++
        lCs.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++
        fL.allAddrs ++ [mid.addr] ++ fR.allAddrs) := by
    have hp1 := ctx.ctxAddrs_split_perm fL fR mid
    have hp2 := NPath.ctxAddrs_up_perm parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer
    refine hp1.trans ?_
    have hsub := ((hp2.append_right fL.allAddrs).append_right [mid.addr]).append_right fR.allAddrs
    simpa [List.append_assoc] using hsub
  have hndAll := hpAll.nodup_iff.mp inv.hnodup
  have hfRrootMem : fR.rootAddr ∈ fR.allAddrs :=
    List.mem_append_right _ ((fR.mem_allNodeAddrs_iff fR.rootAddr).mpr ⟨h, le_rfl, by rw [fR.levelAt_self]; simp⟩)
  -- Helper: split `hndAll` cleanly via `List.nodup_append`
  have h1 := List.nodup_append.mp hndAll
  have h2 := List.nodup_append.mp h1.1
  have h3 := List.nodup_append.mp h2.1
  have h4 := List.nodup_append.mp h3.1
  have h5 := List.nodup_append.mp h4.1
  have h6 := List.nodup_append.mp h5.1
  have h7 := List.nodup_append.mp h6.1
  have h8 := List.nodup_append.mp h7.1
  have hndR : fR.allAddrs.Nodup := h1.2.1
  have hparNeR : parAddr ≠ fR.rootAddr := h1.2.2 parAddr (by simp) fR.rootAddr hfRrootMem
  have hparNeMid : parAddr ≠ mid.addr := h2.2.2 parAddr (by simp) mid.addr (by simp)
  have hRneMid : ∀ a ∈ fR.allAddrs, a ≠ mid.addr := fun a ha eq => h1.2.2 mid.addr (by simp) a ha eq.symm
  -- Step 1: `writeNodeFieldsStep` on `parAddr`
  obtain ⟨parR', hwPar, hd1, hk1, _, _, hparP', hc0', hc1', hc2', hc3', hi0', hi1', hi2', hdll1, hag1⟩ :=
    writeNodeFieldsStep_exec reg8 reg10 reg11 reg12 reg13 reg15 reg16 reg17 hrPar hlP inv.hdisj
  let o1 := owned.insert parAddr parR'
  have hrowR1 : o1.lookup fR.rootAddr = some rowR := by
    rw [Finmap.lookup_insert_of_ne _ hparNeR.symm]; exact hrowR
  let o2 := o1.insert fR.rootAddr (Function.update rowR parentField (.ptr parAddr))
  have hd2 : o2.Disjoint frame :=
    rows_disjoint_insert_left hd1 (fun hf => inv.hdisj _ (Finmap.mem_of_lookup_eq_some hrowR) hf)
  have hrowM2 : o2.lookup mid.addr = some rowM := by
    rw [Finmap.lookup_insert_of_ne _ (hRneMid _ hfRrootMem).symm,
      Finmap.lookup_insert_of_ne _ hparNeMid.symm]; exact hrowM
  let o3 := o2.insert mid.addr (Function.update rowM parentField (.ptr parAddr))
  have hd3 : o3.Disjoint frame :=
    rows_disjoint_insert_left hd2 (fun hf => inv.hdisj _ (Finmap.mem_of_lookup_eq_some hrowM) hf)
  let regF := Function.update reg reg6 .nil
  let t : Store24 := ⟨regF, o3 ∪ frame⟩
  have hexec : commitParStep.exec ⟨reg, owned ∪ frame⟩ = some t := by
    apply Step.exec_ifEq_true (by change reg reg18 = reg rNull; rw [h18Nil, hrNull])
    refine Step.exec_seq hwPar ?_
    refine Step.exec_seq (by
      simpa [hrPar, o2] using
        exec_write_owned (b := reg7) (f := parentField) (v := reg8) hrR hrowR1 hd1) ?_
    refine Step.exec_seq (by
      simpa [hrPar, o3] using
        exec_write_owned (b := reg6) (f := parentField) (v := reg8) hrMid hrowM2 hd2) ?_
    simpa [Step.seqList, Store.put, regF, t] using Step.exec_clear (F := 10) reg6 ⟨reg, o3 ∪ frame⟩
  -- Build updated branch `nd : NTree (h + 1)` and plugged tree `newT := outer.plug nd`
  let nd : NTree (h + 1) := ⟨parAddr, allIts, allCs,
    by simp [allIts]; omega, by simp [allIts]; omega, by simp [allCs, allIts]; omega⟩
  let newT := outer.plug nd
  have hnewRoot : newT.rootAddr = outer.rootOf parAddr := outer.plug_rootAddr nd
  have hnewInOrder : newT.inOrder = items := by
    rw [← inv.hitems]
    change (outer.plug nd).inOrder = ctx.splitItems fL fR mid
    rw [outer.plug_inOrder nd]
    have hndIn : nd.inOrder =
        interleavePrefix (lCs.map NTree.inOrder) lIts ++ fL.inOrder ++ [mid] ++ fR.inOrder ++
        interleaveSuffix rIts (rCs.map NTree.inOrder) := by
      change interleave ((lCs ++ [fL, fR] ++ rCs).map NTree.inOrder) (lIts ++ [mid] ++ rIts) = _
      have hCeq : (lCs ++ [fL, fR] ++ rCs).map NTree.inOrder =
          lCs.map NTree.inOrder ++ [fL.inOrder] ++ (fR.inOrder :: rCs.map NTree.inOrder) := by
        simp [List.append_assoc]
      have hIeq : lIts ++ [mid] ++ rIts = lIts ++ (mid :: rIts) := by simp [List.append_assoc]
      rw [hCeq, hIeq]
      have hsp := interleave_split (lCs.map NTree.inOrder) lIts fL.inOrder (mid :: rIts)
        (fR.inOrder :: rCs.map NTree.inOrder) (by simp [hlenL]) (by simp [hlenR])
      rw [hsp]
      simp [interleaveSuffix, List.append_assoc]
    rw [hndIn]
    simp [ctx, NPath.splitItems, NPath.leftInOrder, NPath.rightInOrder, List.append_assoc]
  have hnewLev : ∀ d, newT.levelAt d = ctx.splitLevel d fL fR := by
    intro d
    by_cases hle : d ≤ h
    · rw [outer.plug_levelAt_le nd (by omega)]
      have hne : d ≠ h + 1 := by omega
      have hndL : nd.levelAt d = lCs.flatMap (NTree.levelAt d) ++ fL.levelAt d ++ fR.levelAt d ++ rCs.flatMap (NTree.levelAt d) := by
        simp [nd, allCs, NTree.levelAt, hne, List.flatMap_append, List.append_assoc]
      rw [hndL]
      simp [ctx, NPath.splitLevel, hle, NPath.leftLevel, NPath.rightLevel, List.append_assoc]
    · by_cases heq : d = h + 1
      · subst d
        rw [outer.plug_levelAt_le nd le_rfl, nd.levelAt_self]
        simp [ctx, nd, NTree.rootAddr, NPath.splitLevel, hle, NPath.upperLevel]
      · rw [outer.plug_levelAt_gt nd (by omega)]
        simp [ctx, NPath.splitLevel, hle, NPath.upperLevel, heq]
  have hnewAll : newT.allAddrs = ctx.splitAllAddrs fL fR mid := by
    simp only [NTree.allAddrs, NTree.allItemAddrs, NTree.allNodeAddrs, NTree.nodeLevels,
      NPath.splitAllAddrs, NPath.splitNodeLevels]
    rw [hnewInOrder, inv.hitems]
    congr 2
    apply List.map_congr_left; intro d _; exact hnewLev d
  have hk3 : o3.keys = owned.keys := by
    rw [keys_insert_of_lookup hrowM2, keys_insert_of_lookup hrowR1, hk1]
  have hkeysT : o3.keys = newT.allAddrs.toFinset := by rw [hk3, inv.hkeys, hnewAll]
  have hagOut : ∀ a, a ≠ parAddr → a ≠ fR.rootAddr → a ≠ mid.addr → AgreeStruct owned o3 a := fun a h1 h2 h3 =>
    agreeStruct_trans (hag1 a h1) (agreeStruct_trans (agreeStruct_insert_ne h2) (agreeStruct_insert_ne h3))
  have hnodesT : newT.NodesStored o3 newT.rootAddr := by
    rw [hnewRoot]
    change (outer.plug nd).NodesStored o3 (outer.rootOf nd.rootAddr)
    rw [NPath.NodesStored_plug]
    refine ⟨?_, ?_⟩
    · refine houtP.congr ?_
      intro a ha
      have haM : a ∈ outer.ctxAddrs := (outer.mem_ctxAddrs_iff a).mpr ha
      exact hagOut a
        (fun eq => h8.2.2 a haM parAddr (by simp) eq)
        (fun eq => h1.2.2 a (by simp [haM]) fR.rootAddr hfRrootMem eq)
        (fun eq => h2.2.2 a (by simp [haM]) mid.addr (by simp) eq)
    · refine ⟨⟨parR', ?_, hparP'.trans hparP, hc0'.trans hr10, hc1'.trans hr11, hc2'.trans hr12, hc3'.trans hr13,
        hi0'.trans hr15, hi1'.trans hr16, hi2'.trans hr17⟩, ?_, ?_⟩
      · rw [Finmap.lookup_insert_of_ne _ hparNeMid, Finmap.lookup_insert_of_ne _ hparNeR]
        exact Finmap.lookup_insert _
      · intro it hit
        simp only [nd, allIts, List.mem_append, List.mem_singleton] at hit
        rcases hit with (hl | hEq) | hr
        · have hitM : it.addr ∈ lIts.map Item.addr := List.mem_map.mpr ⟨it, hl, rfl⟩
          exact (hitsP it (List.mem_append_left _ hl)).congr (hagOut it.addr
            (fun eq => h7.2.2 parAddr (by simp) it.addr hitM eq.symm)
            (fun eq => h1.2.2 it.addr (by simp [hitM]) fR.rootAddr hfRrootMem eq)
            (fun eq => h2.2.2 it.addr (by simp [hitM]) mid.addr (by simp) eq))
        · subst it
          have hM2 : ItemStored o2 hMid mid :=
            ItemStored.congr ⟨rowM, hrowM, hMrest⟩
              (agreeStruct_trans (hag1 mid.addr hparNeMid.symm) (agreeStruct_insert_ne (hRneMid _ hfRrootMem).symm))
          exact hM2.reparent hrowM2
        · have hitM : it.addr ∈ rIts.map Item.addr := List.mem_map.mpr ⟨it, hr, rfl⟩
          exact (hitsP it (List.mem_append_right _ hr)).congr (hagOut it.addr
            (fun eq => h6.2.2 parAddr (by simp) it.addr hitM eq.symm)
            (fun eq => h1.2.2 it.addr (by simp [hitM]) fR.rootAddr hfRrootMem eq)
            (fun eq => h2.2.2 it.addr (by simp [hitM]) mid.addr (by simp) eq))
      · intro c hc
        simp only [nd, allCs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with (hl | hEq | hEq) | hr
        · refine (hlchP c hl).congr (fun a ha => ?_)
          have haM : a ∈ lCs.flatMap NTree.allAddrs := List.mem_flatMap.mpr ⟨c, hl, ha⟩
          exact hagOut a
            (fun eq => h5.2.2 parAddr (by simp) a haM eq.symm)
            (fun eq => h1.2.2 a (by simp [haM]) fR.rootAddr hfRrootMem eq)
            (fun eq => h2.2.2 a (by simp [haM]) mid.addr (by simp) eq)
        · subst c
          refine inv.hfLNodes.congr (fun a ha => ?_)
          exact hagOut a
            (fun eq => h3.2.2 parAddr (by simp) a ha eq.symm)
            (fun eq => h1.2.2 a (by simp [ha]) fR.rootAddr hfRrootMem eq)
            (fun eq => h2.2.2 a (by simp [ha]) mid.addr (by simp) eq)
        · subst c
          have hR1 : fR.NodesStored o1 fR.rootAddr :=
            inv.hfRNodes.congr (fun a ha => hag1 a (fun eq => h1.2.2 parAddr (by simp) a ha eq.symm))
          have hR2 : fR.NodesStored o2 parAddr := hR1.reparent hndR hrowR1
          exact hR2.congr (fun a ha => agreeStruct_insert_ne (hRneMid a ha))
        · refine (hrchP c hr).congr (fun a ha => ?_)
          have haM : a ∈ rCs.flatMap NTree.allAddrs := List.mem_flatMap.mpr ⟨c, hr, ha⟩
          exact hagOut a
            (fun eq => h4.2.2 parAddr (by simp) a haM eq.symm)
            (fun eq => h1.2.2 a (by simp [haM]) fR.rootAddr hfRrootMem eq)
            (fun eq => h2.2.2 a (by simp [haM]) mid.addr (by simp) eq)
  have hdll3 : ∀ L, DLLAt owned L → DLLAt o3 L := fun L hd =>
    ((hdll1 L hd).congr_insert_struct hrowR1 (by decide : 2 ≤ parentField.val)).congr_insert_struct
      hrowM2 (by decide : 2 ≤ parentField.val)
  have hcredLe : newT.credit ≤ splitCredit ctx fL fR + 2 := by
    have h1 := outer.plug_credit nd
    have hdeg : degreeCredit (allIts.length + 1) ≤ 2 := by
      simp only [degreeCredit]; split_ifs <;> omega
    have hsum : (allCs.map NTree.credit).sum = (lCs.map NTree.credit).sum + fL.credit + fR.credit + (rCs.map NTree.credit).sum := by
      simp [allCs, List.map_append, List.sum_append]; omega
    change (outer.plug nd).credit ≤ _
    rw [h1]
    change outer.credit + (degreeCredit (allIts.length + 1) + (allCs.map NTree.credit).sum) ≤ _
    rw [hsum]
    simp only [splitCredit, ctx, NPath.credit]
    omega
  refine ⟨t, o3, newT.credit, hexec, rfl, hd3, ?_, ?_, ?_, ?_,
    ⟨H, newT, hnewRoot, hnewInOrder, hnewAll ▸ inv.hnodup, inv.hsorted, hkeysT, hnodesT,
      by rw [hnewInOrder]; exact hdll3 _ inv.hdllI,
      fun d hd => by rw [hnewLev d]; exact hdll3 _ (inv.hdllN d hd), rfl⟩,
    hcredLe, by rw [hk3]⟩
  · dsimp only [t, regF]; eval_upd; exact hrRoot
  · dsimp only [t, regF]; eval_upd
  · dsimp only [t, regF]; eval_upd; exact hrNull
  · dsimp only [t, regF]; eval_upd

theorem commitParStep_split_exec {h H : ℕ} {parAddr : ℕ}
    {lIts rIts : List Item} {lCs rCs : List (NTree h)}
    {hlenL : lCs.length = lIts.length} {hlenR : rCs.length = rIts.length}
    {hlo : 1 ≤ lIts.length + rIts.length} {hhi : lIts.length + rIts.length ≤ 3}
    {outer : NPath (h + 1) H} {fL fR : NTree h} {mid : Item}
    {items : List Item} {owned frame : Rows} {s0 : Store24} {reg : Fin R → Word}
    (inv : SplitInv (.up parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer) fL fR mid items owned s0 frame)
    (heq3 : lIts.length + rIts.length = 3)
    (hrRoot : reg rRoot = .ptr (outer.rootOf parAddr))
    (hrNull : reg rNull = .nil)
    (hrMid : reg reg6 = .ptr mid.addr)
    (hrR : reg reg7 = .ptr fR.rootAddr)
    (hrPar : reg reg8 = .ptr parAddr)
    (hr10 : reg reg10 = optPtr ((lCs ++ [fL, fR] ++ rCs)[0]?.map NTree.rootAddr))
    (hr11 : reg reg11 = optPtr ((lCs ++ [fL, fR] ++ rCs)[1]?.map NTree.rootAddr))
    (hr12 : reg reg12 = optPtr ((lCs ++ [fL, fR] ++ rCs)[2]?.map NTree.rootAddr))
    (hr13 : reg reg13 = optPtr ((lCs ++ [fL, fR] ++ rCs)[3]?.map NTree.rootAddr))
    (hr14 : reg reg14 = optPtr ((lCs ++ [fL, fR] ++ rCs)[4]?.map NTree.rootAddr))
    (hr15 : reg reg15 = optPtr ((lIts ++ [mid] ++ rIts)[0]?.map Item.addr))
    (hr16 : reg reg16 = optPtr ((lIts ++ [mid] ++ rIts)[1]?.map Item.addr))
    (hr17 : reg reg17 = optPtr ((lIts ++ [mid] ++ rIts)[2]?.map Item.addr))
    (hr18 : reg reg18 = optPtr ((lIts ++ [mid] ++ rIts)[3]?.map Item.addr)) :
    ∃ (t : Store24) (owned' : Rows) (pL pR : NTree (h + 1)) (i2 : Item),
      commitParStep.exec ⟨reg, owned ∪ frame⟩ = some t ∧
      t.reg reg4 = reg reg4 ∧
      SplitInv outer pL pR i2 items owned' t frame ∧
      splitCredit outer pL pR + 1 = splitCredit (.up parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer) fL fR ∧
      owned'.keys.card = owned.keys.card + 1 := by
  let ctx := NPath.up parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer
  let allCs := lCs ++ [fL, fR] ++ rCs
  let allIts := lIts ++ [mid] ++ rIts
  have hallItsLen : allIts.length = 4 := by simp [allIts]; omega
  have hallCsLen : allCs.length = 5 := by simp [allCs]; omega
  rcases List.length_eq_four.mp hallItsLen with ⟨i0, i1, i2, i3, hallItsEq⟩
  have hCs5 : ∃ c0 c1 c2 c3 c4, allCs = [c0, c1, c2, c3, c4] := by
    cases hEq : allCs with
    | nil => simp [hEq] at hallCsLen
    | cons c0 rest =>
        have hlen4 : rest.length = 4 := by simp [hEq] at hallCsLen; omega
        rcases List.length_eq_four.mp hlen4 with ⟨c1, c2, c3, c4, rfl⟩
        exact ⟨c0, c1, c2, c3, c4, rfl⟩
  rcases hCs5 with ⟨c0, c1, c2, c3, c4, hallCsEq⟩
  have hr10' : reg reg10 = .ptr c0.rootAddr := by simpa [allCs, hallCsEq, optPtr] using hr10
  have hr11' : reg reg11 = .ptr c1.rootAddr := by simpa [allCs, hallCsEq, optPtr] using hr11
  have hr12' : reg reg12 = .ptr c2.rootAddr := by simpa [allCs, hallCsEq, optPtr] using hr12
  have hr13' : reg reg13 = .ptr c3.rootAddr := by simpa [allCs, hallCsEq, optPtr] using hr13
  have hr14' : reg reg14 = .ptr c4.rootAddr := by simpa [allCs, hallCsEq, optPtr] using hr14
  have hr15' : reg reg15 = .ptr i0.addr := by simpa [allIts, hallItsEq, optPtr] using hr15
  have hr16' : reg reg16 = .ptr i1.addr := by simpa [allIts, hallItsEq, optPtr] using hr16
  have hr17' : reg reg17 = .ptr i2.addr := by simpa [allIts, hallItsEq, optPtr] using hr17
  have hr18' : reg reg18 = .ptr i3.addr := by simpa [allIts, hallItsEq, optPtr] using hr18
  obtain ⟨⟨rowP, hlP, hparP, _⟩, hitsP, hlchP, hrchP, houtP⟩ := inv.hctxNodes
  -- Permutation of `ctx.splitAllAddrs` in terms of `outer.ctxAddrs`, `parAddr`, `i0..i3`, `c0..c4`
  have hpAll : (ctx.splitAllAddrs fL fR mid).Perm
      (outer.ctxAddrs ++ [parAddr] ++ [i0.addr, i1.addr, i2.addr, i3.addr] ++
        (c0.allAddrs ++ c1.allAddrs ++ c2.allAddrs ++ c3.allAddrs ++ c4.allAddrs)) := by
    have hp1 := ctx.ctxAddrs_split_perm fL fR mid
    have hp2 := NPath.ctxAddrs_up_perm parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer
    have hItsP : (lIts.map Item.addr ++ rIts.map Item.addr ++ [mid.addr]).Perm [i0.addr, i1.addr, i2.addr, i3.addr] := by
      have : allIts.map Item.addr = [i0.addr, i1.addr, i2.addr, i3.addr] := by rw [hallItsEq]; rfl
      rw [← this]
      simp only [allIts, List.map_append, List.map_singleton]
      rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
    have hCsP : (lCs.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++ fL.allAddrs ++ fR.allAddrs).Perm
        (c0.allAddrs ++ c1.allAddrs ++ c2.allAddrs ++ c3.allAddrs ++ c4.allAddrs) := by
      have : allCs.flatMap NTree.allAddrs = c0.allAddrs ++ c1.allAddrs ++ c2.allAddrs ++ c3.allAddrs ++ c4.allAddrs := by
        rw [hallCsEq]; simp [List.append_assoc]
      rw [← this]
      simp only [allCs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
    refine hp1.trans ?_
    have hbase := ((hp2.append_right fL.allAddrs).append_right [mid.addr]).append_right fR.allAddrs
    refine hbase.trans ?_
    rw [List.perm_iff_count]; intro x
    have hxI := List.perm_iff_count.mp hItsP x
    have hxC := List.perm_iff_count.mp hCsP x
    simp only [List.count_append] at hxI hxC ⊢; omega
  have hndAll := hpAll.nodup_iff.mp inv.hnodup
  have hndA1 := List.nodup_append.mp hndAll
  have hndA2 := List.nodup_append.mp hndA1.1
  have hndA3 := List.nodup_append.mp hndA2.1
  have hndCs := hndA1.2.1
  have hndIts : [i0.addr, i1.addr, i2.addr, i3.addr].Nodup := hndA2.2.1
  have hndC1 := List.nodup_append.mp hndCs
  have hndC2 := List.nodup_append.mp hndC1.1
  have hndC3 := List.nodup_append.mp hndC2.1
  have hndC4 := List.nodup_append.mp hndC3.1
  have hrootMem : ∀ c : NTree h, c.rootAddr ∈ c.allAddrs := fun c =>
    List.mem_append_right _ ((c.mem_allNodeAddrs_iff c.rootAddr).mpr ⟨h, le_rfl, by rw [c.levelAt_self]; simp⟩)
  -- Step 1: allocate `sibAddr` into `reg9`
  obtain ⟨halloc, hnotO, hnotF, hd0⟩ := exec_alloc_owned reg9 reg owned frame inv.hdisj
  let sibAddr := (owned ∪ frame).keys.sup Nat.succ
  have hnotIn : sibAddr ∉ ctx.splitAllAddrs fL fR mid := fun hm =>
    hnotO (Finmap.mem_keys.mp (inv.hkeys ▸ List.mem_toFinset.mpr hm))
  have hnotAll : sibAddr ∉ outer.ctxAddrs ++ [parAddr] ++ [i0.addr, i1.addr, i2.addr, i3.addr] ++
      (c0.allAddrs ++ c1.allAddrs ++ c2.allAddrs ++ c3.allAddrs ++ c4.allAddrs) :=
    fun hm => hnotIn (hpAll.mem_iff.mpr hm)
  let o0 := owned.insert sibAddr (fun _ => .nil)
  let reg1 := Function.update reg reg9 (.ptr sibAddr)
  -- Step 2: `dllSpliceAfterStep reg8 reg9 reg19` on level `h + 1`
  have hHge : h + 1 ≤ H := outer.height_le
  have hlevH1 : ctx.splitLevel (h + 1) fL fR = outer.leftLevel (h + 1) ++ [parAddr] ++ outer.rightLevel (h + 1) := by
    simp [ctx, NPath.splitLevel, NPath.upperLevel]
  have hdH1 : DLLAt o0 (outer.leftLevel (h + 1) ++ [parAddr] ++ outer.rightLevel (h + 1)) := by
    have hnotL : sibAddr ∉ outer.leftLevel (h + 1) ++ [parAddr] ++ outer.rightLevel (h + 1) := by
      rw [← hlevH1]
      exact fun hm => hnotIn (List.mem_append_right _ (List.mem_flatten.mpr
        ⟨_, List.mem_map.mpr ⟨h + 1, List.mem_range.mpr (by omega), rfl⟩, hm⟩))
    exact (hlevH1 ▸ inv.hdllN (h + 1) hHge).congr_insert_fresh hnotL
  have hndH1 : (outer.leftLevel (h + 1) ++ [parAddr] ++ outer.rightLevel (h + 1)).Nodup := by
    rw [← hlevH1]
    have hndN := (List.nodup_append.mp inv.hnodup).2.1
    exact (List.nodup_flatten.mp hndN).1 _ (List.mem_map.mpr ⟨h + 1, List.mem_range.mpr (by omega), rfl⟩)
  have hsibNotH1 : sibAddr ∉ outer.leftLevel (h + 1) ++ [parAddr] ++ outer.rightLevel (h + 1) := by
    rw [← hlevH1]
    exact fun hm => hnotIn (List.mem_append_right _ (List.mem_flatten.mpr
      ⟨_, List.mem_map.mpr ⟨h + 1, List.mem_range.mpr (by omega), rfl⟩, hm⟩))
  obtain ⟨o1, hdllStep, hd1, hk1, hdllH1', hag01, hlkUnch1⟩ :=
    dllSpliceAfterStep_exec (rT := reg8) (rN := reg9) (rX := reg19) (by decide) (by decide) (by decide)
      ⟨reg1, o0 ∪ frame⟩ o0 frame (outer.leftLevel (h + 1)) (outer.rightLevel (h + 1)) parAddr sibAddr
      rfl hd0
      (by dsimp only [reg1]; eval_upd; exact hrPar)
      (by dsimp only [reg1]; eval_upd)
      (by dsimp only [reg1]; eval_upd; exact hrNull)
      hdH1 hndH1 (Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inl rfl))) hsibNotH1
  let reg2 := Function.update reg1 reg19 (optPtr (outer.rightLevel (h + 1)).head?)
  have hreg2_eq : ∀ r, r ≠ reg9 → r ≠ reg19 → reg2 r = reg r := by
    intro r h9 h19; dsimp only [reg2, reg1]; rw [Function.update_of_ne h19, Function.update_of_ne h9]
  have hr2_9 : reg2 reg9 = .ptr sibAddr := by dsimp only [reg2, reg1]; eval_upd
  have hr2_8 : reg2 reg8 = .ptr parAddr := by rw [hreg2_eq reg8 (by decide) (by decide)]; exact hrPar
  have hr2_7 : reg2 reg7 = .ptr fR.rootAddr := by rw [hreg2_eq reg7 (by decide) (by decide)]; exact hrR
  have hr2_6 : reg2 reg6 = .ptr mid.addr := by rw [hreg2_eq reg6 (by decide) (by decide)]; exact hrMid
  have hr2_Null : reg2 rNull = .nil := by rw [hreg2_eq rNull (by decide) (by decide)]; exact hrNull
  have hr2_10 : reg2 reg10 = .ptr c0.rootAddr := by rw [hreg2_eq reg10 (by decide) (by decide)]; exact hr10'
  have hr2_11 : reg2 reg11 = .ptr c1.rootAddr := by rw [hreg2_eq reg11 (by decide) (by decide)]; exact hr11'
  have hr2_12 : reg2 reg12 = .ptr c2.rootAddr := by rw [hreg2_eq reg12 (by decide) (by decide)]; exact hr12'
  have hr2_13 : reg2 reg13 = .ptr c3.rootAddr := by rw [hreg2_eq reg13 (by decide) (by decide)]; exact hr13'
  have hr2_14 : reg2 reg14 = .ptr c4.rootAddr := by rw [hreg2_eq reg14 (by decide) (by decide)]; exact hr14'
  have hr2_15 : reg2 reg15 = .ptr i0.addr := by rw [hreg2_eq reg15 (by decide) (by decide)]; exact hr15'
  have hr2_16 : reg2 reg16 = .ptr i1.addr := by rw [hreg2_eq reg16 (by decide) (by decide)]; exact hr16'
  have hr2_17 : reg2 reg17 = .ptr i2.addr := by rw [hreg2_eq reg17 (by decide) (by decide)]; exact hr17'
  have hr2_18 : reg2 reg18 = .ptr i3.addr := by rw [hreg2_eq reg18 (by decide) (by decide)]; exact hr18'
  have hagO_o1 : ∀ a, a ≠ sibAddr → AgreeStruct owned o1 a := fun a ha =>
    agreeStruct_trans (agreeStruct_insert_ne ha) (hag01 a)
  have hparNeSib : parAddr ≠ sibAddr := fun eq => hnotAll (by simp [eq])
  -- Lookup `parAddr` in `o1`
  obtain ⟨rowP1, hlP1, hfP1⟩ := hagO_o1 parAddr hparNeSib rowP hlP
  have hparP1 : rowP1 parentField = .ptr (outer.parentOf parAddr) :=
    (hfP1 parentField (by decide)).trans hparP
  -- Step 3: `writeNodeFieldsStep` on `parAddr` (`[c0, c1, c2, nil]`, `[i0, i1, nil]`)
  obtain ⟨parR', hwPar, hd2, hk2, _, _, hparP', hc0P, hc1P, hc2P, hc3P, hi0P, hi1P, hi2P, hdll2, hag12⟩ :=
    writeNodeFieldsStep_exec reg8 reg10 reg11 reg12 rNull reg15 reg16 rNull hr2_8 hlP1 hd1
  let o2 := o1.insert parAddr parR'
  -- Step 4 & 5: reparent `fR` and `mid` to `parAddr`
  have hfRmemAll : fR ∈ allCs := by simp [allCs]
  have hmidMemAll : mid ∈ allIts := by simp [allIts]
  have hmemCs : ∀ c ∈ allCs, ∀ a ∈ c.allAddrs, a ∈ c0.allAddrs ++ c1.allAddrs ++ c2.allAddrs ++ c3.allAddrs ++ c4.allAddrs := by
    intro c hc a ha
    have hm : a ∈ allCs.flatMap NTree.allAddrs := List.mem_flatMap.mpr ⟨c, hc, ha⟩
    rw [hallCsEq] at hm; simpa [List.append_assoc] using hm
  have hmemIts : ∀ it ∈ allIts, it.addr ∈ [i0.addr, i1.addr, i2.addr, i3.addr] := by
    intro it hit
    have hm : it.addr ∈ allIts.map Item.addr := List.mem_map.mpr ⟨it, hit, rfl⟩
    rw [hallItsEq] at hm; simpa using hm
  have hCsNeSib : ∀ a ∈ c0.allAddrs ++ c1.allAddrs ++ c2.allAddrs ++ c3.allAddrs ++ c4.allAddrs, a ≠ sibAddr :=
    fun a ha eq => hnotAll (eq ▸ List.mem_append_right _ ha)
  have hItsNeSib : ∀ a ∈ [i0.addr, i1.addr, i2.addr, i3.addr], a ≠ sibAddr :=
    fun a ha eq => hnotAll (eq ▸ List.mem_append_left _ (List.mem_append_right _ ha))
  have hfRneSib : fR.rootAddr ≠ sibAddr := hCsNeSib _ (hmemCs fR hfRmemAll _ (hrootMem fR))
  have hfRnePar : fR.rootAddr ≠ parAddr := fun eq =>
    hndA1.2.2 parAddr (by simp) fR.rootAddr (hmemCs fR hfRmemAll _ (hrootMem fR)) eq.symm
  have hmidNeSib : mid.addr ≠ sibAddr := hItsNeSib _ (hmemIts mid hmidMemAll)
  have hmidNePar : mid.addr ≠ parAddr := fun eq =>
    hndA2.2.2 parAddr (by simp) mid.addr (hmemIts mid hmidMemAll) eq.symm
  have hmidNeR : mid.addr ≠ fR.rootAddr :=
    hndA1.2.2 mid.addr (List.mem_append_right _ (hmemIts mid hmidMemAll)) fR.rootAddr (hmemCs fR hfRmemAll _ (hrootMem fR))
  have hfR2_st : fR.NodesStored o2 fR.rootAddr :=
    inv.hfRNodes.congr (fun a ha => agreeStruct_trans
      (hagO_o1 a (hCsNeSib a (hmemCs fR hfRmemAll a ha)))
      (hag12 a (fun eq => hndA1.2.2 parAddr (by simp) a (hmemCs fR hfRmemAll a ha) eq.symm)))
  have hlkR2 : ∃ rowR2, o2.lookup fR.rootAddr = some rowR2 := by
    cases h with
    | zero => obtain ⟨⟨row, hl, _⟩, _⟩ := hfR2_st; exact ⟨row, hl⟩
    | succ _ => obtain ⟨⟨row, hl, _⟩, _, _⟩ := hfR2_st; exact ⟨row, hl⟩
  obtain ⟨rowR2, hrowR2⟩ := hlkR2
  let o3 := o2.insert fR.rootAddr (Function.update rowR2 parentField (.ptr parAddr))
  have hd3 : o3.Disjoint frame :=
    rows_disjoint_insert_left hd2 (fun hf => hd2 _ (Finmap.mem_of_lookup_eq_some hrowR2) hf)
  obtain ⟨hMid, hmidSt0⟩ := inv.hmidNode
  have hmid3_st : ItemStored o3 hMid mid :=
    hmidSt0.congr (agreeStruct_trans (hagO_o1 mid.addr hmidNeSib)
      (agreeStruct_trans (hag12 mid.addr hmidNePar) (agreeStruct_insert_ne hmidNeR)))
  have ⟨rowM3, hrowM3, _⟩ := hmid3_st
  let o4 := o3.insert mid.addr (Function.update rowM3 parentField (.ptr parAddr))
  have hd4 : o4.Disjoint frame :=
    rows_disjoint_insert_left hd3 (fun hf => hd3 _ (Finmap.mem_of_lookup_eq_some hrowM3) hf)
  -- Step 6 & 7: initialize `sibAddr`'s `parentField` and fields `3..9`
  obtain ⟨rowS1, hlS1, _⟩ := hag01 sibAddr (fun _ => .nil) (Finmap.lookup_insert _)
  have hlS4 : o4.lookup sibAddr = some rowS1 := by
    rw [Finmap.lookup_insert_of_ne _ hmidNeSib.symm, Finmap.lookup_insert_of_ne _ hfRneSib.symm,
      Finmap.lookup_insert_of_ne _ hparNeSib.symm]; exact hlS1
  let o5 := o4.insert sibAddr (Function.update rowS1 parentField (.ptr sibAddr))
  have hd5 : o5.Disjoint frame := rows_disjoint_insert_left hd4 hnotF
  obtain ⟨sibR', hwSib, hd6, hk6, _, _, hparS', hc0S, hc1S, hc2S, hc3S, hi0S, hi1S, hi2S, hdll6, hag56⟩ :=
    writeNodeFieldsStep_exec reg9 reg13 reg14 rNull rNull reg18 rNull rNull hr2_9 (Finmap.lookup_insert _) hd5
  let o6 := o5.insert sibAddr sibR'
  -- Checkpoint at `o4` (and hence `o6`): ALL 5 children `c0..c4` have `NodesStored o6 parAddr`,
  -- ALL 4 items `i0..i3` have `ItemStored o6 parAddr`!
  have hallItemsO6 : ∀ it ∈ [i0, i1, i2, i3], ItemStored o6 parAddr it := by
    intro it hit
    have hitIn : it ∈ allIts := by rw [hallItsEq]; exact hit
    have hitAddrM : it.addr ∈ [i0.addr, i1.addr, i2.addr, i3.addr] := hmemIts it hitIn
    have hneSib : it.addr ≠ sibAddr := hItsNeSib it.addr hitAddrM
    have hnePar : it.addr ≠ parAddr := fun eq => hndA2.2.2 parAddr (by simp) it.addr hitAddrM eq.symm
    have hneR : it.addr ≠ fR.rootAddr :=
      hndA1.2.2 it.addr (List.mem_append_right _ hitAddrM) fR.rootAddr (hmemCs fR hfRmemAll _ (hrootMem fR))
    have hndItsRaw : (lIts.map Item.addr ++ [mid.addr] ++ rIts.map Item.addr).Nodup := by
      have : lIts.map Item.addr ++ [mid.addr] ++ rIts.map Item.addr = [i0.addr, i1.addr, i2.addr, i3.addr] := by
        have h1 : allIts.map Item.addr = [i0.addr, i1.addr, i2.addr, i3.addr] := by rw [hallItsEq]; rfl
        simpa [allIts, List.map_append] using h1
      rwa [this]
    have hst4 : ItemStored o4 parAddr it := by
      simp only [allIts, List.mem_append, List.mem_singleton] at hitIn
      rcases hitIn with (hl | hEq) | hr
      · have hneMid : it.addr ≠ mid.addr := by
          have ha := List.nodup_append.mp hndItsRaw
          have hb := List.nodup_append.mp ha.1
          exact hb.2.2 it.addr (List.mem_map.mpr ⟨it, hl, rfl⟩) mid.addr (by simp)
        exact (hitsP it (List.mem_append_left _ hl)).congr
          (agreeStruct_trans (hagO_o1 it.addr hneSib)
            (agreeStruct_trans (hag12 it.addr hnePar)
              (agreeStruct_trans (agreeStruct_insert_ne hneR) (agreeStruct_insert_ne hneMid))))
      · subst it
        exact hmid3_st.reparent hrowM3
      · have hneMid : it.addr ≠ mid.addr := by
          have ha := List.nodup_append.mp hndItsRaw
          exact fun eq => ha.2.2 mid.addr (by simp) it.addr (List.mem_map.mpr ⟨it, hr, rfl⟩) eq.symm
        exact (hitsP it (List.mem_append_right _ hr)).congr
          (agreeStruct_trans (hagO_o1 it.addr hneSib)
            (agreeStruct_trans (hag12 it.addr hnePar)
              (agreeStruct_trans (agreeStruct_insert_ne hneR) (agreeStruct_insert_ne hneMid))))
    exact hst4.congr (agreeStruct_trans (agreeStruct_insert_ne hneSib) (hag56 it.addr hneSib))
  have hallCsO6 : ∀ c ∈ [c0, c1, c2, c3, c4], c.NodesStored o6 parAddr := by
    have hndRaw : (outer.ctxAddrs ++ [parAddr] ++ lIts.map Item.addr ++ rIts.map Item.addr ++
        lCs.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs ++ fL.allAddrs ++ [mid.addr] ++ fR.allAddrs).Nodup := by
      have hq1 := ctx.ctxAddrs_split_perm fL fR mid
      have hq2 := NPath.ctxAddrs_up_perm parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer
      exact (hq1.trans (((hq2.append_right fL.allAddrs).append_right [mid.addr]).append_right fR.allAddrs)).nodup_iff.mp inv.hnodup
    have hndSplitR := List.nodup_append.mp hndRaw
    intro c hc
    have hcIn : c ∈ allCs := by rw [hallCsEq]; exact hc
    have hcAddrM : ∀ a ∈ c.allAddrs, a ∈ c0.allAddrs ++ c1.allAddrs ++ c2.allAddrs ++ c3.allAddrs ++ c4.allAddrs :=
      hmemCs c hcIn
    have hst4 : c.NodesStored o4 parAddr := by
      simp only [allCs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcIn
      rcases hcIn with (hl | hEq | hEq) | hr
      · refine (hlchP c hl).congr (fun a ha => ?_)
        have haM := hcAddrM a ha
        have hneR : a ≠ fR.rootAddr :=
          hndSplitR.2.2 a (by simp [List.mem_flatMap.mpr ⟨c, hl, ha⟩]) fR.rootAddr (hrootMem fR)
        exact agreeStruct_trans (hagO_o1 a (hCsNeSib a haM))
          (agreeStruct_trans (hag12 a (fun eq => hndA1.2.2 parAddr (by simp) a haM eq.symm))
            (agreeStruct_trans (agreeStruct_insert_ne hneR)
              (agreeStruct_insert_ne (fun eq =>
                hndA1.2.2 mid.addr (List.mem_append_right _ (hmemIts mid hmidMemAll)) a haM eq.symm))))
      · subst c
        refine inv.hfLNodes.congr (fun a ha => ?_)
        have haM := hcAddrM a ha
        have hneR : a ≠ fR.rootAddr :=
          hndSplitR.2.2 a (by simp [ha]) fR.rootAddr (hrootMem fR)
        exact agreeStruct_trans (hagO_o1 a (hCsNeSib a haM))
          (agreeStruct_trans (hag12 a (fun eq => hndA1.2.2 parAddr (by simp) a haM eq.symm))
            (agreeStruct_trans (agreeStruct_insert_ne hneR)
              (agreeStruct_insert_ne (fun eq =>
                hndA1.2.2 mid.addr (List.mem_append_right _ (hmemIts mid hmidMemAll)) a haM eq.symm))))
      · subst c
        have hR3 : fR.NodesStored o3 parAddr := hfR2_st.reparent hndSplitR.2.1 hrowR2
        exact hR3.congr (fun a ha => agreeStruct_insert_ne (fun eq =>
          hndA1.2.2 mid.addr (List.mem_append_right _ (hmemIts mid hmidMemAll)) a (hcAddrM a ha) eq.symm))
      · refine (hrchP c hr).congr (fun a ha => ?_)
        have haM := hcAddrM a ha
        have hneR : a ≠ fR.rootAddr :=
          hndSplitR.2.2 a (by simp [List.mem_flatMap.mpr ⟨c, hr, ha⟩]) fR.rootAddr (hrootMem fR)
        exact agreeStruct_trans (hagO_o1 a (hCsNeSib a haM))
          (agreeStruct_trans (hag12 a (fun eq => hndA1.2.2 parAddr (by simp) a haM eq.symm))
            (agreeStruct_trans (agreeStruct_insert_ne hneR)
              (agreeStruct_insert_ne (fun eq =>
                hndA1.2.2 mid.addr (List.mem_append_right _ (hmemIts mid hmidMemAll)) a haM eq.symm))))
    refine hst4.congr (fun a ha => ?_)
    have hneSib : a ≠ sibAddr := hCsNeSib a (hcAddrM a ha)
    exact agreeStruct_trans (agreeStruct_insert_ne hneSib) (hag56 a hneSib)
  -- Step 8, 9, 10: reparent `c3`, `c4`, `i3` to `sibAddr`
  have hc3St6 : c3.NodesStored o6 parAddr := hallCsO6 c3 (by simp)
  have hc4St6 : c4.NodesStored o6 parAddr := hallCsO6 c4 (by simp)
  have hi3St6 : ItemStored o6 parAddr i3 := hallItemsO6 i3 (by simp)
  have hlkC3 : ∃ rowC3, o6.lookup c3.rootAddr = some rowC3 := by
    cases h with
    | zero => obtain ⟨⟨row, hl, _⟩, _⟩ := hc3St6; exact ⟨row, hl⟩
    | succ _ => obtain ⟨⟨row, hl, _⟩, _, _⟩ := hc3St6; exact ⟨row, hl⟩
  obtain ⟨rowC3, hrowC3⟩ := hlkC3
  let o7 := o6.insert c3.rootAddr (Function.update rowC3 parentField (.ptr sibAddr))
  have hd7 : o7.Disjoint frame :=
    rows_disjoint_insert_left hd6 (fun hf => hd6 _ (Finmap.mem_of_lookup_eq_some hrowC3) hf)
  have hc4St7 : c4.NodesStored o7 parAddr :=
    hc4St6.congr (fun a ha => agreeStruct_insert_ne (fun eq => hndC1.2.2 c3.rootAddr (by simp [hrootMem c3]) a ha eq.symm))
  have hlkC4 : ∃ rowC4, o7.lookup c4.rootAddr = some rowC4 := by
    cases h with
    | zero => obtain ⟨⟨row, hl, _⟩, _⟩ := hc4St7; exact ⟨row, hl⟩
    | succ _ => obtain ⟨⟨row, hl, _⟩, _, _⟩ := hc4St7; exact ⟨row, hl⟩
  obtain ⟨rowC4, hrowC4⟩ := hlkC4
  let o8 := o7.insert c4.rootAddr (Function.update rowC4 parentField (.ptr sibAddr))
  have hd8 : o8.Disjoint frame :=
    rows_disjoint_insert_left hd7 (fun hf => hd7 _ (Finmap.mem_of_lookup_eq_some hrowC4) hf)
  have hi3St8 : ItemStored o8 parAddr i3 :=
    hi3St6.congr (agreeStruct_trans
      (agreeStruct_insert_ne (fun eq => hndA1.2.2 i3.addr (by simp) c3.rootAddr (by simp [hrootMem c3]) eq))
      (agreeStruct_insert_ne (fun eq => hndA1.2.2 i3.addr (by simp) c4.rootAddr (by simp [hrootMem c4]) eq)))
  have ⟨rowI3, hrowI3, _⟩ := hi3St8
  let o9 := o8.insert i3.addr (Function.update rowI3 parentField (.ptr sibAddr))
  have hd9 : o9.Disjoint frame :=
    rows_disjoint_insert_left hd8 (fun hf => hd8 _ (Finmap.mem_of_lookup_eq_some hrowI3) hf)
  -- Final registers
  let reg3 := Function.update reg2 reg5 (.ptr parAddr)
  let reg4' := Function.update reg3 reg6 (.ptr i2.addr)
  let regF := Function.update reg4' reg7 (.ptr sibAddr)
  let t : Store24 := ⟨regF, o9 ∪ frame⟩
  have hexec : commitParStep.exec ⟨reg, owned ∪ frame⟩ = some t := by
    apply Step.exec_ifEq_false (by change reg reg18 ≠ reg rNull; rw [hr18', hrNull]; simp)
    refine Step.exec_seq halloc ?_
    refine Step.exec_seq hdllStep ?_
    refine Step.exec_seq hwPar ?_
    refine Step.exec_seq (by
      simpa [hr2_8, o3] using
        exec_write_owned (b := reg7) (f := parentField) (v := reg8) hr2_7 hrowR2 hd2) ?_
    refine Step.exec_seq (by
      simpa [hr2_8, o4] using
        exec_write_owned (b := reg6) (f := parentField) (v := reg8) hr2_6 hrowM3 hd3) ?_
    refine Step.exec_seq (by
      simpa [hr2_9, o5] using
        exec_write_owned (b := reg9) (f := parentField) (v := reg9) hr2_9 hlS4 hd4) ?_
    refine Step.exec_seq hwSib ?_
    refine Step.exec_seq (by
      have h := exec_write_owned (b := reg13) (f := parentField) (v := reg9) hr2_13 hrowC3 hd6
      rw [hr2_9] at h; exact h) ?_
    refine Step.exec_seq (by
      simpa [hr2_9, o8] using
        exec_write_owned (b := reg14) (f := parentField) (v := reg9) hr2_14 hrowC4 hd7) ?_
    refine Step.exec_seq (by
      simpa [hr2_9, o9] using
        exec_write_owned (b := reg18) (f := parentField) (v := reg9) hr2_18 hrowI3 hd8) ?_
    refine Step.exec_seq (by
      simpa [Store.put, hr2_8, reg3] using Step.exec_copy (F := 10) reg8 reg5 ⟨reg2, o9 ∪ frame⟩) ?_
    refine Step.exec_seq (by
      have h17 : reg3 reg17 = .ptr i2.addr := by dsimp only [reg3]; eval_upd; exact hr2_17
      simpa [Store.put, h17, reg4'] using Step.exec_copy (F := 10) reg17 reg6 ⟨reg3, o9 ∪ frame⟩) ?_
    have h9' : reg4' reg9 = .ptr sibAddr := by dsimp only [reg4', reg3]; eval_upd; exact hr2_9
    simpa [Step.seqList, Store.put, h9', regF, t] using Step.exec_copy (F := 10) reg9 reg7 ⟨reg4', o9 ∪ frame⟩
  -- Construct `pL`, `pR` and verify `SplitInv outer pL pR i2 items o9 t frame`
  let pL : NTree (h + 1) := ⟨parAddr, [i0, i1], [c0, c1, c2], by simp, by simp, by simp⟩
  let pR : NTree (h + 1) := ⟨sibAddr, [i3], [c3, c4], by simp, by simp, by simp⟩
  have hitemsEq : outer.splitItems pL pR i2 = items := by
    rw [← inv.hitems]
    have hndIn : pL.inOrder ++ [i2] ++ pR.inOrder =
        interleavePrefix (lCs.map NTree.inOrder) lIts ++ fL.inOrder ++ [mid] ++ fR.inOrder ++
        interleaveSuffix rIts (rCs.map NTree.inOrder) := by
      have hLHS : pL.inOrder ++ [i2] ++ pR.inOrder = interleave (allCs.map NTree.inOrder) allIts := by
        rw [hallCsEq, hallItsEq]
        simp [pL, pR, NTree.inOrder, interleave, List.append_assoc]
      rw [hLHS]
      have hCeq : allCs.map NTree.inOrder =
          lCs.map NTree.inOrder ++ [fL.inOrder] ++ (fR.inOrder :: rCs.map NTree.inOrder) := by
        simp [allCs, List.append_assoc]
      have hIeq : allIts = lIts ++ (mid :: rIts) := by simp [allIts, List.append_assoc]
      rw [hCeq, hIeq, interleave_split _ _ _ _ _ (by simp [hlenL]) (by simp [hlenR])]
      simp [interleaveSuffix, List.append_assoc]
    simp only [NPath.splitItems, NPath.leftInOrder, NPath.rightInOrder]
    simpa [List.append_assoc] using congrArg (fun m => outer.leftInOrder ++ m ++ outer.rightInOrder) hndIn
  have hlevEq : ∀ d, outer.splitLevel d pL pR =
      if d = h + 1 then outer.leftLevel (h + 1) ++ [parAddr, sibAddr] ++ outer.rightLevel (h + 1)
      else ctx.splitLevel d fL fR := by
    intro d
    by_cases heq : d = h + 1
    · subst d
      simp [pL, pR, NPath.splitLevel, NTree.levelAt]
    · by_cases hle : d ≤ h
      · have hle1 : d ≤ h + 1 := by omega
        have hCsLev : pL.levelAt d ++ pR.levelAt d = allCs.flatMap (NTree.levelAt d) := by
          rw [hallCsEq]; simp [pL, pR, NTree.levelAt, heq, List.append_assoc]
        simp only [heq, ↓reduceIte, NPath.splitLevel, hle1, hle, ctx, NPath.leftLevel, NPath.rightLevel]
        have h1 : outer.leftLevel d ++ pL.levelAt d ++ pR.levelAt d ++ outer.rightLevel d =
            outer.leftLevel d ++ (pL.levelAt d ++ pR.levelAt d) ++ outer.rightLevel d := by simp [List.append_assoc]
        rw [h1, hCsLev]
        simp [allCs, List.flatMap_append, List.append_assoc]
      · have hnle1 : ¬ d ≤ h + 1 := by omega
        simp [heq, hle, hnle1, ctx, NPath.splitLevel, NPath.upperLevel]
  have hpNew : (outer.splitAllAddrs pL pR i2).Perm (sibAddr :: ctx.splitAllAddrs fL fR mid) := by
    have h1 := outer.ctxAddrs_split_perm pL pR i2
    have h2 := pL.allAddrs_branch_perm
    have h3 := pR.allAddrs_branch_perm
    refine h1.trans ?_
    refine (((h2.append_left outer.ctxAddrs).append_right [i2.addr]).append h3).trans ?_
    refine List.Perm.trans ?_ (List.Perm.cons sibAddr hpAll.symm)
    simp only [pL, pR, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
  have hndNew : (outer.splitAllAddrs pL pR i2).Nodup :=
    hpNew.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnotIn, inv.hnodup⟩)
  have hk9 : o9.keys = insert sibAddr owned.keys := by
    rw [keys_insert_of_lookup hrowI3, keys_insert_of_lookup hrowC4, keys_insert_of_lookup hrowC3,
      hk6, keys_insert_of_lookup hlS4, keys_insert_of_lookup hrowM3, keys_insert_of_lookup hrowR2,
      hk2, hk1]
    exact keys_insert_eq owned sibAddr (fun _ => .nil)
  have hkeysNew : o9.keys = (outer.splitAllAddrs pL pR i2).toFinset := by
    rw [hk9, inv.hkeys]
    ext a
    simp only [Finset.mem_insert, List.mem_toFinset, hpNew.mem_iff, List.mem_cons]; rfl
  have hcard9 : o9.keys.card = owned.keys.card + 1 := by
    rw [hk9, Finset.card_insert_of_notMem (by rwa [Finmap.mem_keys])]
  -- AgreeStruct helpers for `o6 → o9` and `owned → o9`
  have hag69 : ∀ a, a ≠ c3.rootAddr → a ≠ c4.rootAddr → a ≠ i3.addr → AgreeStruct o6 o9 a := fun a h1 h2 h3 =>
    agreeStruct_trans (agreeStruct_insert_ne h1) (agreeStruct_trans (agreeStruct_insert_ne h2) (agreeStruct_insert_ne h3))
  have hagO9 : ∀ a, a ≠ sibAddr → a ≠ parAddr → a ≠ fR.rootAddr → a ≠ mid.addr →
      a ≠ c3.rootAddr → a ≠ c4.rootAddr → a ≠ i3.addr → AgreeStruct owned o9 a := fun a h1 h2 h3 h4 h5 h6 h7 =>
    agreeStruct_trans (hagO_o1 a h1)
      (agreeStruct_trans (hag12 a h2)
        (agreeStruct_trans (agreeStruct_insert_ne h3)
          (agreeStruct_trans (agreeStruct_insert_ne h4)
            (agreeStruct_trans (agreeStruct_insert_ne h1)
              (agreeStruct_trans (hag56 a h1) (hag69 a h5 h6 h7))))))
  -- `outer.NodesStored o9 parAddr`
  have hout9 : outer.NodesStored o9 pL.rootAddr := by
    refine houtP.congr (fun a ha => ?_)
    have haM : a ∈ outer.ctxAddrs := (outer.mem_ctxAddrs_iff a).mpr ha
    have hfRm : fR.rootAddr ∈ c0.allAddrs ++ c1.allAddrs ++ c2.allAddrs ++ c3.allAddrs ++ c4.allAddrs := by
      have hm : fR.rootAddr ∈ allCs.flatMap NTree.allAddrs := List.mem_flatMap.mpr ⟨fR, hfRmemAll, hrootMem fR⟩
      rw [hallCsEq] at hm; simpa [List.append_assoc] using hm
    have hmidm : mid.addr ∈ [i0.addr, i1.addr, i2.addr, i3.addr] := by
      have hm : mid.addr ∈ allIts.map Item.addr := List.mem_map.mpr ⟨mid, hmidMemAll, rfl⟩
      rw [hallItsEq] at hm; simpa using hm
    exact hagO9 a
      (fun eq => hnotAll (by subst eq; simp [haM]))
      (fun eq => hndA3.2.2 a haM parAddr (by simp) eq)
      (fun eq => hndA1.2.2 a (by simp [haM]) fR.rootAddr hfRm eq)
      (fun eq => hndA2.2.2 a (by simp [haM]) mid.addr hmidm eq)
      (fun eq => hndA1.2.2 a (by simp [haM]) c3.rootAddr (by simp [hrootMem c3]) eq)
      (fun eq => hndA1.2.2 a (by simp [haM]) c4.rootAddr (by simp [hrootMem c4]) eq)
      (fun eq => hndA2.2.2 a (by simp [haM]) i3.addr (by simp) eq)
  -- `pL.NodesStored o9 (outer.parentOf pL.rootAddr)`
  have hpL9 : pL.NodesStored o9 (outer.parentOf pL.rootAddr) := by
    have hparLk9 : o9.lookup parAddr = some parR' := by
      rw [Finmap.lookup_insert_of_ne _ (fun eq => hndA2.2.2 parAddr (by simp) i3.addr (by simp) eq),
        Finmap.lookup_insert_of_ne _ (fun eq => hndA1.2.2 parAddr (by simp) c4.rootAddr (by simp [hrootMem c4]) eq),
        Finmap.lookup_insert_of_ne _ (fun eq => hndA1.2.2 parAddr (by simp) c3.rootAddr (by simp [hrootMem c3]) eq),
        Finmap.lookup_insert_of_ne _ hparNeSib, Finmap.lookup_insert_of_ne _ hparNeSib,
        Finmap.lookup_insert_of_ne _ hmidNePar.symm, Finmap.lookup_insert_of_ne _ hfRnePar.symm]
      exact Finmap.lookup_insert _
    refine ⟨⟨parR', hparLk9, hparP'.trans hparP1,
      by simpa [pL, optPtr] using hc0P.trans hr2_10,
      by simpa [pL, optPtr] using hc1P.trans hr2_11,
      by simpa [pL, optPtr] using hc2P.trans hr2_12,
      by simpa [pL, optPtr] using hc3P.trans hr2_Null,
      by simpa [pL, optPtr] using hi0P.trans hr2_15,
      by simpa [pL, optPtr] using hi1P.trans hr2_16,
      by simpa [pL, optPtr] using hi2P.trans hr2_Null⟩, ?_, ?_⟩
    · intro it hit
      have hit' : it = i0 ∨ it = i1 := by simpa [pL] using hit
      have hneI3 : it.addr ≠ i3.addr := by
        have hI0 := List.nodup_cons.mp hndIts
        have hI1 := List.nodup_cons.mp hI0.2
        rcases hit' with rfl | rfl
        · exact fun eq => hI0.1 (by simp [eq])
        · exact fun eq => hI1.1 (by simp [eq])
      have hitMem : it.addr ∈ [i0.addr, i1.addr, i2.addr, i3.addr] := by rcases hit' with rfl | rfl <;> simp
      exact (hallItemsO6 it (by rcases hit' with rfl | rfl <;> simp)).congr (hag69 it.addr
        (fun eq => hndA1.2.2 it.addr (by simp [hitMem]) c3.rootAddr (by simp [hrootMem c3]) eq)
        (fun eq => hndA1.2.2 it.addr (by simp [hitMem]) c4.rootAddr (by simp [hrootMem c4]) eq)
        hneI3)
    · intro c hc
      have hc' : c = c0 ∨ c = c1 ∨ c = c2 := by simpa [pL] using hc
      refine (hallCsO6 c (by rcases hc' with rfl | rfl | rfl <;> simp)).congr (fun a ha => ?_)
      have haLeft : a ∈ c0.allAddrs ++ c1.allAddrs ++ c2.allAddrs := by rcases hc' with rfl | rfl | rfl <;> simp [ha]
      exact hag69 a
        (fun eq => hndC2.2.2 a haLeft c3.rootAddr (hrootMem c3) eq)
        (fun eq => hndC1.2.2 a (List.mem_append_left _ haLeft) c4.rootAddr (hrootMem c4) eq)
        (fun eq => hndA1.2.2 i3.addr (by simp) a (List.mem_append_left _ (List.mem_append_left _ haLeft)) eq.symm)
  -- `pR.NodesStored o9 pR.rootAddr`
  have hpR9 : pR.NodesStored o9 pR.rootAddr := by
    have hsibLk9 : o9.lookup sibAddr = some sibR' := by
      rw [Finmap.lookup_insert_of_ne _ (hItsNeSib i3.addr (by simp)).symm,
        Finmap.lookup_insert_of_ne _ (hCsNeSib c4.rootAddr (by simp [hrootMem c4])).symm,
        Finmap.lookup_insert_of_ne _ (hCsNeSib c3.rootAddr (by simp [hrootMem c3])).symm]
      exact Finmap.lookup_insert _
    refine ⟨⟨sibR', hsibLk9,
      by rw [hparS']; change Function.update rowS1 parentField (.ptr sibAddr) parentField = .ptr sibAddr; exact Function.update_self ..,
      by simpa [pR, optPtr] using hc0S.trans hr2_13,
      by simpa [pR, optPtr] using hc1S.trans hr2_14,
      by simpa [pR, optPtr] using hc2S.trans hr2_Null,
      by simpa [pR, optPtr] using hc3S.trans hr2_Null,
      by simpa [pR, optPtr] using hi0S.trans hr2_18,
      by simpa [pR, optPtr] using hi1S.trans hr2_Null,
      by simpa [pR, optPtr] using hi2S.trans hr2_Null⟩, ?_, ?_⟩
    · intro it hit
      have heq : it = i3 := by simpa [pR] using hit
      subst it
      exact hi3St8.reparent hrowI3
    · intro c hc
      have hc' : c = c3 ∨ c = c4 := by simpa [pR] using hc
      rcases hc' with hEq | hEq
      · subst c
        have hc3St7 : c3.NodesStored o7 sibAddr := hc3St6.reparent hndC2.2.1 hrowC3
        exact hc3St7.congr (fun a ha => agreeStruct_trans
          (agreeStruct_insert_ne (fun eq => hndC1.2.2 a (by simp [ha]) c4.rootAddr (hrootMem c4) eq))
          (agreeStruct_insert_ne (fun eq => hndA1.2.2 i3.addr (by simp) a (by simp [ha]) eq.symm)))
      · subst c
        have hc4St8 : c4.NodesStored o8 sibAddr := hc4St7.reparent hndC1.2.1 hrowC4
        exact hc4St8.congr (fun a ha => agreeStruct_insert_ne (fun eq => hndA1.2.2 i3.addr (by simp) a (by simp [ha]) eq.symm))
  -- `∃ hMid, ItemStored o9 hMid i2`
  have hi2St9 : ∃ hMid', ItemStored o9 hMid' i2 := by
    have hI0 := List.nodup_cons.mp hndIts
    have hI1 := List.nodup_cons.mp hI0.2
    have hI2 := List.nodup_cons.mp hI1.2
    refine ⟨parAddr, (hallItemsO6 i2 (by simp)).congr (hag69 i2.addr
      (fun eq => hndA1.2.2 i2.addr (by simp) c3.rootAddr (by simp [hrootMem c3]) eq)
      (fun eq => hndA1.2.2 i2.addr (by simp) c4.rootAddr (by simp [hrootMem c4]) eq)
      (fun eq => hI2.1 (by simp [eq])))⟩
  -- `DLLAt o9` for item level and all node levels `0..H`
  have hdll19 : ∀ L, DLLAt o1 L → DLLAt o9 L := fun L hd =>
    (((((((hdll2 L hd).congr_insert_struct hrowR2 (by decide : 2 ≤ parentField.val)).congr_insert_struct
      hrowM3 (by decide : 2 ≤ parentField.val)).congr_insert_struct
      hlS4 (by decide : 2 ≤ parentField.val)) |> hdll6 L).congr_insert_struct
      hrowC3 (by decide : 2 ≤ parentField.val)).congr_insert_struct
      hrowC4 (by decide : 2 ≤ parentField.val)).congr_insert_struct
      hrowI3 (by decide : 2 ≤ parentField.val)
  have hdllO1_of_disj : ∀ L, (∀ a ∈ L, a ≠ parAddr ∧ a ≠ sibAddr ∧ a ∉ outer.rightLevel (h + 1)) →
      DLLAt owned L → DLLAt o1 L := by
    intro L hdisjL hd
    refine hd.congr (fun a ha rx hrx => ?_)
    obtain ⟨hneP, hneS, hnotR⟩ := hdisjL a ha
    refine ⟨rx, ?_, rfl, rfl⟩
    rw [hlkUnch1 a hneP hneS (fun s0 ss heq => fun eq => hnotR (by rw [heq]; simp [eq])),
      Finmap.lookup_insert_of_ne _ hneS]
    exact hrx
  have hdllI9 : DLLAt o9 (items.map Item.addr) := by
    apply hdll19
    apply hdllO1_of_disj _ _ inv.hdllI
    intro a ha
    have haI : a ∈ (ctx.splitItems fL fR mid).map Item.addr := inv.hitems.symm ▸ ha
    have hndSp := List.nodup_append.mp inv.hnodup
    have hnotNode : a ∉ (ctx.splitNodeLevels fL fR).flatten := fun hm => hndSp.2.2 a haI a hm rfl
    have hH1In : ∀ x ∈ outer.leftLevel (h + 1) ++ [parAddr] ++ outer.rightLevel (h + 1), x ∈ (ctx.splitNodeLevels fL fR).flatten := by
      intro x hx; rw [← hlevH1] at hx
      exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨h + 1, List.mem_range.mpr (by omega), rfl⟩, hx⟩
    exact ⟨fun eq => hnotNode (hH1In parAddr (by simp) |> (eq ▸ ·)),
      fun eq => hnotIn (eq ▸ List.mem_append_left _ haI),
      fun hm => hnotNode (hH1In a (by simp [hm]))⟩
  have hdllN9 : ∀ d ≤ H, DLLAt o9 (outer.splitLevel d pL pR) := by
    intro d hd
    rw [hlevEq d]
    by_cases heq : d = h + 1
    · simp only [heq, ↓reduceIte]; exact hdll19 _ hdllH1'
    · simp only [heq, ↓reduceIte]
      apply hdll19
      apply hdllO1_of_disj _ _ (inv.hdllN d hd)
      intro a ha
      have hndN := (List.nodup_append.mp inv.hnodup).2.1
      have hpw : ((List.range (H + 1)).map (fun k => ctx.splitLevel k fL fR)).Pairwise List.Disjoint :=
        (List.nodup_flatten.mp hndN).2
      rw [List.pairwise_map] at hpw
      have hr := List.pairwise_iff_getElem.mp hpw
      have hnotH1 : a ∉ ctx.splitLevel (h + 1) fL fR := by
        intro ha2
        by_cases hlt : d < h + 1
        · have hg := hr d (h + 1) (by simpa using (show d < H + 1 by omega)) (by simpa using (show h + 1 < H + 1 by omega)) hlt
          simp only [List.getElem_range] at hg; exact hg ha ha2
        · have hg := hr (h + 1) d (by simpa using (show h + 1 < H + 1 by omega)) (by simpa using (show d < H + 1 by omega)) (by omega)
          simp only [List.getElem_range] at hg; exact hg ha2 ha
      rw [hlevH1] at hnotH1
      exact ⟨fun eq => hnotH1 (by simp [eq]),
        fun eq => hnotIn (eq ▸ List.mem_append_right _ (List.mem_flatten.mpr
          ⟨_, List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), rfl⟩, ha⟩)),
        fun hm => hnotH1 (by simp [hm])⟩
  have hcred : splitCredit outer pL pR + 1 = splitCredit ctx fL fR := by
    have hsum : (allCs.map NTree.credit).sum = (lCs.map NTree.credit).sum + fL.credit + fR.credit + (rCs.map NTree.credit).sum := by
      simp [allCs, List.map_append, List.sum_append]; omega
    have hsum2 : c0.credit + c1.credit + c2.credit + c3.credit + c4.credit = (allCs.map NTree.credit).sum := by
      rw [hallCsEq]; simp; omega
    have hdeg4 : degreeCredit (lIts.length + rIts.length + 1) = 2 := by rw [heq3]; rfl
    simp only [splitCredit, ctx, pL, pR, NPath.credit, NTree.credit, hdeg4,
      List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hd3 : degreeCredit (0 + 1 + 1 + 1) = 0 := rfl
    have hd2 : degreeCredit (0 + 1 + 1) = 1 := rfl
    rw [hd3, hd2]; omega
  refine ⟨t, o9, pL, pR, i2, hexec, ?_, ⟨rfl, hd9, ?_, ?_, ?_, ?_, ?_, hitemsEq, hndNew, inv.hsorted,
    hkeysNew, hout9, hpL9, hpR9, hi2St9, hdllI9, hdllN9⟩, hcred, hcard9⟩
  · dsimp only [t, regF, reg4', reg3]; eval_upd; exact hreg2_eq reg4 (by decide) (by decide)
  · dsimp only [t, regF, reg4', reg3]; eval_upd; rw [hreg2_eq rRoot (by decide) (by decide)]; exact hrRoot
  · dsimp only [t, regF, reg4', reg3]; eval_upd; exact hr2_Null
  · dsimp only [t, regF, reg4', reg3]; eval_upd; rfl
  · dsimp only [t, regF, reg4', reg3]; eval_upd
  · dsimp only [t, regF, reg4', reg3]; eval_upd; rfl

/-- Constant per-iteration potential multiplier for upward splits (`splitStep.cost + 2`). -/
def K_split : ℕ := splitStep.cost + 2

/-- Upward carry-split loop runs in true `O(1)` amortized work (`K_split` credit drop per split),
allocates at most `H - h + 1` nodes, preserves `reg4` (`rNewItem`), and yields a full `Tree24Model`. -/
theorem splitLoopRoutine_runs :
    ∀ {h H : ℕ} (ctx : NPath h H) (fL fR : NTree h) (mid : Item)
      (items : List Item) (owned frame : Rows) (s : Store24),
    SplitInv ctx fL fR mid items owned s frame →
    ∃ t owned' root' phi' work,
      splitLoopRoutine.Runs s t work (t.size + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      t.reg rRoot = .ptr root' ∧ t.reg reg6 = .nil ∧ t.reg rNull = .nil ∧
      t.reg reg4 = s.reg reg4 ∧
      Tree24Model root' items phi' owned' ∧
      work + K_split * phi' ≤ K_split * splitCredit ctx fL fR + (3 * K_split + 1) ∧
      owned'.keys.card ≤ owned.keys.card + (H - h + 1) ∧
      owned.keys.card ≤ owned'.keys.card := by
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
      have inv1 : SplitInv NPath.top fL fR mid items owned ⟨reg1, owned ∪ frame⟩ frame :=
        { inv with
          hheap := rfl
          hregRoot := by dsimp only [reg1]; eval_upd; exact inv.hregRoot
          hregNull := by dsimp only [reg1]; eval_upd; exact inv.hregNull
          hregL := by dsimp only [reg1]; eval_upd; exact inv.hregL
          hregMid := by dsimp only [reg1]; eval_upd; exact inv.hregMid
          hregR := by dsimp only [reg1]; eval_upd; exact inv.hregR }
      obtain ⟨t, owned', root', hrootExec, hheap', hdisj', hrRoot', hr6', hrNull', hr4', hmod', hcard'⟩ :=
        rootSplitStep_exec inv1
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
        hloop.mono le_rfl (by omega), hheap', hdisj', hrRoot', hr6', hrNull', ?_, hmod', ?_, by omega, by omega⟩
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
      have inv1 : SplitInv ctx fL fR mid items owned ⟨reg1, owned ∪ frame⟩ frame :=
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
        loadInsertParStep_exec inv1 (by dsimp only [reg1]; eval_upd)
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
          commitParStep_absorb_exec inv1 hlt3 hr2Root' hr2Null hr2_6' hr2_7' hr2_8'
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
          hr4'.trans hr2_4', hmod', ?_, by omega, by omega⟩
        have hmul : K_split * phi' ≤ K_split * splitCredit ctx fL fR + 2 * K_split := by
          have := Nat.mul_le_mul_left K_split hcred'
          rw [Nat.mul_add] at this
          dsimp only [ctx] at this ⊢; omega
        change K_split + 1 + K_split * phi' ≤ K_split * splitCredit ctx fL fR + (3 * K_split + 1)
        omega
      · have heq3 : lIts.length + rIts.length = 3 := by omega
        obtain ⟨u, owned1, pL, pR, i2, hcomExec, hu4, invU, hcredDrop, hcard1⟩ :=
          commitParStep_split_exec inv1 heq3 hr2Root' hr2Null hr2_6' hr2_7' hr2_8'
            hr2_10 hr2_11 hr2_12 hr2_13 hr2_14 hr2_15 hr2_16 hr2_17 hr2_18
        have hstepExec : splitStep.exec s = some u :=
          Step.exec_seq hread (Step.exec_ifEq_false hne85 (Step.exec_seq hloadExec hcomExec))
        have hstepRun := (splitStep.sound rGuard hstepExec).1
        rw [hallocs] at hstepRun
        obtain ⟨t, owned', root', phi', workRest, hrestRun, hheap', hdisj', hrRoot', hr6', hrNull', hr4',
          hmod', hworkRest, hcardLe', hcardGe'⟩ := ih pL pR i2 items owned1 frame u invU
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
          hr4'.trans (hu4.trans hr2_4'), hmod', ?_, by omega, by omega⟩
        have hmul : K_split * splitCredit outer pL pR + K_split = K_split * splitCredit ctx fL fR := by
          dsimp only [ctx]; rw [← hcredDrop, Nat.mul_add, Nat.mul_one]
        change K_split + workRest + K_split * phi' ≤ K_split * splitCredit ctx fL fR + (3 * K_split + 1)
        omega

/-! #### Shared Bottom-Node Commit & Split (`commitBottomStep`, `bottomCommitAndSplitRoutine`) -/

/-- State right after allocating & DLL-splicing `newIt` and loading the target bottom node's
updated 2..4 item pointers into `reg15..reg18`. Shared by `insertAfter` and `insertBefore`. -/
structure BottomInsertReady {H : ℕ} (ctx : NPath 0 H) (leaf : NTree 0)
    (lIts rIts : List Item) (newIt : Item) (items' : List Item)
    (owned : Rows) (s : Store24) (frame : Rows) : Prop where
  hheap : s.heap = owned ∪ frame
  hdisj : owned.Disjoint frame
  hregRoot : s.reg rRoot = .ptr (ctx.rootOf leaf.addr)
  hregNull : s.reg rNull = .nil
  hregNew : s.reg reg4 = .ptr newIt.addr
  hregLeaf : s.reg reg5 = .ptr leaf.addr
  hreg15 : s.reg reg15 = optPtr ((lIts ++ [newIt] ++ rIts)[0]?.map Item.addr)
  hreg16 : s.reg reg16 = optPtr ((lIts ++ [newIt] ++ rIts)[1]?.map Item.addr)
  hreg17 : s.reg reg17 = optPtr ((lIts ++ [newIt] ++ rIts)[2]?.map Item.addr)
  hreg18 : s.reg reg18 = optPtr ((lIts ++ [newIt] ++ rIts)[3]?.map Item.addr)
  hleafIts : leaf.items = lIts ++ rIts
  hitems' : ctx.leftInOrder ++ (lIts ++ [newIt] ++ rIts) ++ ctx.rightInOrder = items'
  hnewNotIn : newIt.addr ∉ (ctx.plug leaf).allAddrs
  hnodupOld : (ctx.plug leaf).allAddrs.Nodup
  hsorted : List.Pairwise (· < ·) (items'.map Item.key)
  hkeys : owned.keys = insert newIt.addr (ctx.plug leaf).allAddrs.toFinset
  holdNodes : (ctx.plug leaf).NodesStored owned (ctx.rootOf leaf.addr)
  hnewRow : ∃ rowNew, owned.lookup newIt.addr = some rowNew ∧
    rowNew child0Field = .nil ∧ rowNew child1Field = .nil ∧
    rowNew child2Field = .nil ∧ rowNew child3Field = .nil ∧
    rowNew lowField = .scalar newIt.key ∧ rowNew highField = .scalar newIt.key ∧
    rowNew payloadField = newIt.payload
  hdllI : DLLAt owned (items'.map Item.addr)
  hdllN : ∀ d ≤ H, DLLAt owned ((ctx.plug leaf).levelAt d)

/-- Commits the 2..4 items `reg15..reg18` into bottom node `reg5`, splitting into
`(reg5, reg7)` and setting `reg6 := promoted item` if 4 items overflow. -/
def commitBottomStep : Step R 10 :=
  .ifEq reg18 rNull
    (Step.seqList [
      writeNodeFieldsStep reg5 rNull rNull rNull rNull reg15 reg16 reg17,
      .write reg4 parentField reg5,
      .clear reg6
    ])
    (Step.seqList [
      .alloc reg7,
      dllSpliceAfterStep reg5 reg7 reg19,
      writeNodeFieldsStep reg5 rNull rNull rNull rNull reg15 reg16 rNull,
      .write reg4 parentField reg5,
      .write reg7 parentField reg7,
      writeNodeFieldsStep reg7 rNull rNull rNull rNull reg18 rNull rNull,
      .write reg18 parentField reg7,
      .copy reg17 reg6
    ])

/-- Shared tail of `insertAfterRoutine` and `insertBeforeRoutine`. -/
def bottomCommitAndSplitRoutine : Prog24 :=
  Routine.seq rGuard (commitBottomStep.toRoutine rGuard)
    (Routine.seq rGuard splitLoopRoutine ((Step.copy reg4 rItem).toRoutine rGuard))

theorem bottomCommitAndSplitRoutine_runs {H : ℕ} {ctx : NPath 0 H} {leaf : NTree 0}
    {lIts rIts : List Item} {newIt : Item} {items' : List Item}
    {owned frame : Rows} {s : Store24}
    (hdy : BottomInsertReady ctx leaf lIts rIts newIt items' owned s frame) :
    ∃ t owned' root' phi' work,
      bottomCommitAndSplitRoutine.Runs s t work (t.size + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      t.reg rRoot = .ptr root' ∧ t.reg rItem = .ptr newIt.addr ∧
      Tree24Model root' items' phi' owned' ∧
      work + K_split * phi' ≤ K_split * (ctx.plug leaf).credit + (commitBottomStep.cost + 3 * K_split + 6) ∧
      owned'.keys.card ≤ owned.keys.card + (H + 2) ∧
      owned.keys.card ≤ owned'.keys.card := by
  have hsEq : s = ⟨s.reg, owned ∪ frame⟩ := by cases s; cases hdy.hheap; rfl
  let allIts := lIts ++ [newIt] ++ rIts
  have hallLenLo : 2 ≤ allIts.length := by
    have := leaf.hlo; rw [hdy.hleafIts, List.length_append] at this; simp [allIts]; omega
  have hallLenHi : allIts.length ≤ 4 := by
    have := leaf.hhi; rw [hdy.hleafIts, List.length_append] at this; simp [allIts]; omega
  have hplugNodes := (NPath.NodesStored_plug owned ctx leaf).mp hdy.holdNodes
  obtain ⟨hctxNodes, ⟨⟨rowL, hlL, hparL, _⟩, hitsL⟩⟩ := hplugNodes
  obtain ⟨rowN, hlN, hc0N, hc1N, hc2N, hc3N, hloN, hhiN, hpayN⟩ := hdy.hnewRow
  have hpOld := ctx.ctxAddrs_plug_perm leaf
  have hpLeaf := leaf.allAddrs_leaf_perm
  have hndOldFull : (ctx.ctxAddrs ++ leaf.addr :: leaf.items.map Item.addr).Nodup :=
    (hpOld.trans (hpLeaf.append_left ctx.ctxAddrs)).nodup_iff.mp hdy.hnodupOld
  have hndO1 := List.nodup_append.mp hndOldFull
  have hndO2 := List.nodup_cons.mp hndO1.2.1
  have hnewNeLeaf : newIt.addr ≠ leaf.addr := fun eq =>
    hdy.hnewNotIn (hpOld.mem_iff.mpr (List.mem_append_right _ (hpLeaf.mem_iff.mpr (by simp [eq]))))
  have hnewNotCtx : newIt.addr ∉ ctx.ctxAddrs := fun hm =>
    hdy.hnewNotIn (hpOld.mem_iff.mpr (List.mem_append_left _ hm))
  have hnewNotLeafI : newIt.addr ∉ leaf.items.map Item.addr := fun hm =>
    hdy.hnewNotIn (hpOld.mem_iff.mpr (List.mem_append_right _ (hpLeaf.mem_iff.mpr (by simp [hm]))))
  have hcomAllocs : commitBottomStep.allocs = 1 := rfl
  have hcopyAllocs : (Step.copy (R := R) (F := 10) reg4 rItem).allocs = 0 := rfl
  have hcopyCost : (Step.copy (R := R) (F := 10) reg4 rItem).cost = 1 := rfl
  by_cases hlt4 : allIts.length < 4
  · -- Case 1: bottom node absorbs `newIt` without splitting!
    have h18Nil : s.reg reg18 = .nil := by
      have hnone : (lIts ++ [newIt] ++ rIts)[3]? = none :=
        List.getElem?_eq_none (by simp [allIts] at hlt4; simp; omega)
      have h18 := hdy.hreg18; rw [hnone] at h18; exact h18
    obtain ⟨leafR', hwLeaf, hd1, hk1, _, _, hparL', hc0', hc1', hc2', hc3', hi0', hi1', hi2', hdll1, hag1⟩ :=
      writeNodeFieldsStep_exec reg5 rNull rNull rNull rNull reg15 reg16 reg17 hdy.hregLeaf hlL hdy.hdisj
    let o1 := owned.insert leaf.addr leafR'
    have hlN1 : o1.lookup newIt.addr = some rowN := by
      rw [Finmap.lookup_insert_of_ne _ hnewNeLeaf]; exact hlN
    let o2 := o1.insert newIt.addr (Function.update rowN parentField (.ptr leaf.addr))
    have hd2 : o2.Disjoint frame :=
      rows_disjoint_insert_left hd1 (fun hf => hdy.hdisj _ (Finmap.mem_of_lookup_eq_some hlN) hf)
    let regU := Function.update s.reg reg6 .nil
    let u : Store24 := ⟨regU, o2 ∪ frame⟩
    have hcomExec : commitBottomStep.exec s = some u := by
      rw [hsEq]
      apply Step.exec_ifEq_true (by change s.reg reg18 = s.reg rNull; rw [h18Nil, hdy.hregNull])
      refine Step.exec_seq hwLeaf ?_
      refine Step.exec_seq (by
        have h := exec_write_owned (b := reg4) (f := parentField) (v := reg5) hdy.hregNew hlN1 hd1
        rw [hdy.hregLeaf] at h; exact h) ?_
      simpa [Step.seqList, Store.put, regU, u] using Step.exec_clear (F := 10) reg6 ⟨s.reg, o2 ∪ frame⟩
    have hcomRun := (commitBottomStep.sound rGuard hcomExec).1
    rw [hcomAllocs] at hcomRun
    have hloopRun : splitLoopRoutine.Runs u u 1 u.size :=
      whileNeq_done (by dsimp only [u, regU]; eval_upd; exact hdy.hregNull.symm)
    let t : Store24 := u.put rItem (u.reg reg4)
    have hcopyRun := ((Step.copy (R := R) (F := 10) reg4 rItem).sound rGuard (Step.exec_copy reg4 rItem u)).1
    rw [hcopyAllocs, hcopyCost] at hcopyRun
    have hfullRun := Routine.seq_runs rGuard hcomRun (Routine.seq_runs rGuard hloopRun hcopyRun)
    -- Build updated bottom node `leaf'` and tree `newT := ctx.plug leaf'`
    let leaf' : NTree 0 := ⟨leaf.addr, allIts, by omega, by omega⟩
    let newT := ctx.plug leaf'
    have hnewRoot : newT.rootAddr = ctx.rootOf leaf.addr := ctx.plug_rootAddr leaf'
    have hnewInOrder : newT.inOrder = items' := by
      rw [← hdy.hitems', ctx.plug_inOrder leaf']; rfl
    have hnewLev : ∀ d, newT.levelAt d = (ctx.plug leaf).levelAt d := by
      intro d
      by_cases hd0 : d = 0
      · subst d; rw [ctx.plug_levelAt_le leaf' le_rfl, ctx.plug_levelAt_le leaf le_rfl]; rfl
      · rw [ctx.plug_levelAt_gt leaf' (by omega), ctx.plug_levelAt_gt leaf (by omega)]
    have hpNew : newT.allAddrs.Perm (newIt.addr :: (ctx.plug leaf).allAddrs) := by
      have h1 := ctx.ctxAddrs_plug_perm leaf'
      have h2 := leaf'.allAddrs_leaf_perm
      refine (h1.trans (h2.append_left ctx.ctxAddrs)).trans ?_
      refine List.Perm.trans ?_ (List.Perm.cons newIt.addr (hpOld.trans (hpLeaf.append_left ctx.ctxAddrs)).symm)
      have hI : leaf'.items.map Item.addr = lIts.map Item.addr ++ [newIt.addr] ++ rIts.map Item.addr := by
        simp [leaf', allIts]
      have hIold : leaf.items.map Item.addr = lIts.map Item.addr ++ rIts.map Item.addr := by
        rw [hdy.hleafIts, List.map_append]
      rw [hI, hIold]
      have haddr : leaf'.addr = leaf.addr := rfl
      rw [haddr, List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
    have hndNew : newT.allAddrs.Nodup :=
      hpNew.nodup_iff.mpr (List.nodup_cons.mpr ⟨hdy.hnewNotIn, hdy.hnodupOld⟩)
    have hk2 : o2.keys = owned.keys := by rw [keys_insert_of_lookup hlN1, hk1]
    have hkeysT : o2.keys = newT.allAddrs.toFinset := by
      rw [hk2, hdy.hkeys]; ext a
      simp only [Finset.mem_insert, List.mem_toFinset, hpNew.mem_iff, List.mem_cons]
    have hnodesT : newT.NodesStored o2 newT.rootAddr := by
      rw [hnewRoot]
      change (ctx.plug leaf').NodesStored o2 (ctx.rootOf leaf'.rootAddr)
      rw [NPath.NodesStored_plug]
      refine ⟨hctxNodes.congr (fun a ha => ?_), ?_⟩
      · have haM : a ∈ ctx.ctxAddrs := (ctx.mem_ctxAddrs_iff a).mpr ha
        exact agreeStruct_trans (hag1 a (fun eq => hndO1.2.2 a haM leaf.addr (by simp) eq))
          (agreeStruct_insert_ne (fun eq => hnewNotCtx (eq ▸ haM)))
      · refine ⟨⟨leafR', by rw [Finmap.lookup_insert_of_ne _ hnewNeLeaf.symm]; exact Finmap.lookup_insert _,
          hparL'.trans hparL,
          hc0'.trans hdy.hregNull, hc1'.trans hdy.hregNull, hc2'.trans hdy.hregNull, hc3'.trans hdy.hregNull,
          hi0'.trans hdy.hreg15, hi1'.trans hdy.hreg16, hi2'.trans hdy.hreg17⟩, ?_⟩
        intro it hit
        simp only [leaf', allIts, List.mem_append, List.mem_singleton] at hit
        rcases hit with (hl | hEq) | hr
        · have hitM : it ∈ leaf.items := by rw [hdy.hleafIts]; exact List.mem_append_left _ hl
          exact (hitsL it hitM).congr (agreeStruct_trans
            (hag1 it.addr (fun eq => hndO2.1 (List.mem_map.mpr ⟨it, hitM, eq⟩)))
            (agreeStruct_insert_ne (fun eq => hnewNotLeafI (List.mem_map.mpr ⟨it, hitM, eq⟩))))
        · subst it
          refine ⟨Function.update rowN parentField (.ptr leaf.addr), Finmap.lookup_insert _,
            Function.update_self ..,
            by simpa [Function.update_of_ne (by decide : child0Field ≠ parentField)] using hc0N,
            by simpa [Function.update_of_ne (by decide : child1Field ≠ parentField)] using hc1N,
            by simpa [Function.update_of_ne (by decide : child2Field ≠ parentField)] using hc2N,
            by simpa [Function.update_of_ne (by decide : child3Field ≠ parentField)] using hc3N,
            by simpa [Function.update_of_ne (by decide : lowField ≠ parentField)] using hloN,
            by simpa [Function.update_of_ne (by decide : highField ≠ parentField)] using hhiN,
            by simpa [Function.update_of_ne (by decide : payloadField ≠ parentField)] using hpayN⟩
        · have hitM : it ∈ leaf.items := by rw [hdy.hleafIts]; exact List.mem_append_right _ hr
          exact (hitsL it hitM).congr (agreeStruct_trans
            (hag1 it.addr (fun eq => hndO2.1 (List.mem_map.mpr ⟨it, hitM, eq⟩)))
            (agreeStruct_insert_ne (fun eq => hnewNotLeafI (List.mem_map.mpr ⟨it, hitM, eq⟩))))
    have hdll2 : ∀ L, DLLAt owned L → DLLAt o2 L := fun L hd =>
      (hdll1 L hd).congr_insert_struct hlN1 (by decide : 2 ≤ parentField.val)
    have hcredLe : newT.credit ≤ (ctx.plug leaf).credit + 2 := by
      rw [ctx.plug_credit leaf', ctx.plug_credit leaf]
      have hd : degreeCredit (leaf'.items.length + 1) ≤ 2 := by simp only [degreeCredit]; split_ifs <;> omega
      change ctx.credit + degreeCredit (leaf'.items.length + 1) ≤ ctx.credit + leaf.credit + 2
      omega
    have hcard2 : o2.keys.card = owned.keys.card := by rw [hk2]
    have hsSz : s.size = owned.keys.card + frame.keys.card := by
      simp only [Store.size, hdy.hheap, rows_union_card hdy.hdisj]
    have huSz : u.size = o2.keys.card + frame.keys.card := by
      simp only [Store.size, u, rows_union_card hd2]
    have htSz : t.size = u.size := rfl
    refine ⟨t, o2, ctx.rootOf leaf.addr, newT.credit, commitBottomStep.cost + (1 + 1 + 1) + 1,
      hfullRun.mono (by omega) (by omega), rfl, hd2, ?_, ?_,
      ⟨H, newT, hnewRoot, hnewInOrder, hndNew, hdy.hsorted, hkeysT, hnodesT,
        by rw [hnewInOrder]; exact hdll2 _ hdy.hdllI,
        fun d hd => by rw [hnewLev d]; exact hdll2 _ (hdy.hdllN d hd), rfl⟩,
      ?_, by omega, by omega⟩
    · dsimp only [t, Store.put, u, regU]; eval_upd; exact hdy.hregRoot
    · dsimp only [t, Store.put, u, regU]; eval_upd; exact hdy.hregNew
    · have hmul : K_split * newT.credit ≤ K_split * (ctx.plug leaf).credit + 2 * K_split := by
        have := Nat.mul_le_mul_left K_split hcredLe
        rw [Nat.mul_add] at this; omega
      omega
  · -- Case 2: bottom node overflows (4 items) → split into `leaf' (2 items) + sib (1 item)` & run `splitLoopRoutine`!
    have hallLen4 : allIts.length = 4 := by omega
    rcases List.length_eq_four.mp hallLen4 with ⟨i0, i1, i2, i3, hallEq⟩
    have hr15' : s.reg reg15 = .ptr i0.addr := by simpa [allIts, hallEq, optPtr] using hdy.hreg15
    have hr16' : s.reg reg16 = .ptr i1.addr := by simpa [allIts, hallEq, optPtr] using hdy.hreg16
    have hr17' : s.reg reg17 = .ptr i2.addr := by simpa [allIts, hallEq, optPtr] using hdy.hreg17
    have hr18' : s.reg reg18 = .ptr i3.addr := by simpa [allIts, hallEq, optPtr] using hdy.hreg18
    -- Permutation of `newIt.addr :: (ctx.plug leaf).allAddrs` with `[i0,i1,i2,i3]`
    have hpNewAll : (newIt.addr :: (ctx.plug leaf).allAddrs).Perm
        (ctx.ctxAddrs ++ [leaf.addr] ++ [i0.addr, i1.addr, i2.addr, i3.addr]) := by
      refine (List.Perm.cons newIt.addr (hpOld.trans (hpLeaf.append_left ctx.ctxAddrs))).trans ?_
      have hI : [i0.addr, i1.addr, i2.addr, i3.addr] = lIts.map Item.addr ++ [newIt.addr] ++ rIts.map Item.addr := by
        have : allIts.map Item.addr = [i0.addr, i1.addr, i2.addr, i3.addr] := by rw [hallEq]; rfl
        simpa [allIts] using this.symm
      have hIold : leaf.items.map Item.addr = lIts.map Item.addr ++ rIts.map Item.addr := by
        rw [hdy.hleafIts, List.map_append]
      rw [hI, hIold]
      rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
    have hndAll : (ctx.ctxAddrs ++ [leaf.addr] ++ [i0.addr, i1.addr, i2.addr, i3.addr]).Nodup :=
      hpNewAll.nodup_iff.mp (List.nodup_cons.mpr ⟨hdy.hnewNotIn, hdy.hnodupOld⟩)
    have hndA1 := List.nodup_append.mp hndAll
    have hndA2 := List.nodup_append.mp hndA1.1
    have hndIts : [i0.addr, i1.addr, i2.addr, i3.addr].Nodup := hndA1.2.1
    have hmemIts : ∀ it ∈ allIts, it.addr ∈ [i0.addr, i1.addr, i2.addr, i3.addr] := fun it hit => by
      have hm : it.addr ∈ allIts.map Item.addr := List.mem_map.mpr ⟨it, hit, rfl⟩
      rw [hallEq] at hm; simpa using hm
    -- Step 1: allocate fresh `sibAddr` into `reg7`
    obtain ⟨halloc, hnotO, hnotF, hd0⟩ := exec_alloc_owned reg7 s.reg owned frame hdy.hdisj
    let sibAddr := (owned ∪ frame).keys.sup Nat.succ
    have hnotNewAll : sibAddr ∉ newIt.addr :: (ctx.plug leaf).allAddrs := fun hm =>
      hnotO (Finmap.mem_keys.mp (hdy.hkeys ▸ by simpa using hm))
    have hnotAll : sibAddr ∉ ctx.ctxAddrs ++ [leaf.addr] ++ [i0.addr, i1.addr, i2.addr, i3.addr] :=
      fun hm => hnotNewAll (hpNewAll.mem_iff.mpr hm)
    have hItsNeSib : ∀ a ∈ [i0.addr, i1.addr, i2.addr, i3.addr], a ≠ sibAddr :=
      fun a ha eq => hnotAll (eq ▸ List.mem_append_right _ ha)
    have hleafNeSib : leaf.addr ≠ sibAddr := fun eq => hnotAll (by simp [eq])
    let o0 := owned.insert sibAddr (fun _ => .nil)
    let reg1 := Function.update s.reg reg7 (.ptr sibAddr)
    -- Step 2: `dllSpliceAfterStep reg5 reg7 reg19` on level 0
    have hlev0 : (ctx.plug leaf).levelAt 0 = ctx.leftLevel 0 ++ [leaf.addr] ++ ctx.rightLevel 0 := by
      rw [ctx.plug_levelAt_le leaf le_rfl]; rfl
    have hnotL0 : sibAddr ∉ ctx.leftLevel 0 ++ [leaf.addr] ++ ctx.rightLevel 0 := by
      rw [← hlev0]
      exact fun hm => hnotNewAll (List.mem_cons_of_mem _ (List.mem_append_right _ (((ctx.plug leaf).mem_allNodeAddrs_iff sibAddr).mpr
        ⟨0, Nat.zero_le H, hm⟩)))
    have hndL0 : (ctx.leftLevel 0 ++ [leaf.addr] ++ ctx.rightLevel 0).Nodup := by
      rw [← hlev0]
      have hndN := (List.nodup_append.mp hdy.hnodupOld).2.1
      exact (List.nodup_flatten.mp hndN).1 _ (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩)
    obtain ⟨o1, hdllStep, hd1, hk1, hdllL0', hag01, hlkUnch1⟩ :=
      dllSpliceAfterStep_exec (rT := reg5) (rN := reg7) (rX := reg19) (by decide) (by decide) (by decide)
        ⟨reg1, o0 ∪ frame⟩ o0 frame (ctx.leftLevel 0) (ctx.rightLevel 0) leaf.addr sibAddr
        rfl hd0
        (by dsimp only [reg1]; eval_upd; exact hdy.hregLeaf)
        (by dsimp only [reg1]; eval_upd)
        (by dsimp only [reg1]; eval_upd; exact hdy.hregNull)
        ((hlev0 ▸ hdy.hdllN 0 (Nat.zero_le H)).congr_insert_fresh hnotL0)
        hndL0 (Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inl rfl))) hnotL0
    let reg2 := Function.update reg1 reg19 (optPtr (ctx.rightLevel 0).head?)
    have hreg2_eq : ∀ r, r ≠ reg7 → r ≠ reg19 → reg2 r = s.reg r := by
      intro r h7 h19; dsimp only [reg2, reg1]; rw [Function.update_of_ne h19, Function.update_of_ne h7]
    have hr2_7 : reg2 reg7 = .ptr sibAddr := by dsimp only [reg2, reg1]; eval_upd
    have hr2_5 : reg2 reg5 = .ptr leaf.addr := by rw [hreg2_eq reg5 (by decide) (by decide)]; exact hdy.hregLeaf
    have hr2_4 : reg2 reg4 = .ptr newIt.addr := by rw [hreg2_eq reg4 (by decide) (by decide)]; exact hdy.hregNew
    have hr2_Null : reg2 rNull = .nil := by rw [hreg2_eq rNull (by decide) (by decide)]; exact hdy.hregNull
    have hr2_15 : reg2 reg15 = .ptr i0.addr := by rw [hreg2_eq reg15 (by decide) (by decide)]; exact hr15'
    have hr2_16 : reg2 reg16 = .ptr i1.addr := by rw [hreg2_eq reg16 (by decide) (by decide)]; exact hr16'
    have hr2_17 : reg2 reg17 = .ptr i2.addr := by rw [hreg2_eq reg17 (by decide) (by decide)]; exact hr17'
    have hr2_18 : reg2 reg18 = .ptr i3.addr := by rw [hreg2_eq reg18 (by decide) (by decide)]; exact hr18'
    have hagO_o1 : ∀ a, a ≠ sibAddr → AgreeStruct owned o1 a := fun a ha =>
      agreeStruct_trans (agreeStruct_insert_ne ha) (hag01 a)
    -- Step 3: `writeNodeFieldsStep` on `leaf.addr` (`[i0, i1, nil]`)
    obtain ⟨rowL1, hlL1, hfL1⟩ := hagO_o1 leaf.addr hleafNeSib rowL hlL
    have hparL1 : rowL1 parentField = .ptr (ctx.parentOf leaf.addr) := (hfL1 parentField (by decide)).trans hparL
    obtain ⟨leafR', hwLeaf, hd2, hk2, _, _, hparL', hc0L, hc1L, hc2L, hc3L, hi0L, hi1L, hi2L, hdll2, hag12⟩ :=
      writeNodeFieldsStep_exec reg5 rNull rNull rNull rNull reg15 reg16 rNull hr2_5 hlL1 hd1
    let o2 := o1.insert leaf.addr leafR'
    -- Step 4: reparent `newIt` to `leaf.addr`
    have hnewNeSib : newIt.addr ≠ sibAddr := hItsNeSib newIt.addr (hmemIts newIt (by simp [allIts]))
    obtain ⟨rowN2, hlN2, hfN2⟩ := (agreeStruct_trans (hagO_o1 newIt.addr hnewNeSib) (hag12 newIt.addr hnewNeLeaf)) rowN hlN
    let o3 := o2.insert newIt.addr (Function.update rowN2 parentField (.ptr leaf.addr))
    have hd3 : o3.Disjoint frame :=
      rows_disjoint_insert_left hd2 (fun hf => hd2 _ (Finmap.mem_of_lookup_eq_some hlN2) hf)
    -- Step 5 & 6: initialize `sibAddr` (`parent = sibAddr`, `items = [i3, nil, nil]`, `children = nil`)
    obtain ⟨rowS1, hlS1, _⟩ := hag01 sibAddr (fun _ => .nil) (Finmap.lookup_insert _)
    have hlS3 : o3.lookup sibAddr = some rowS1 := by
      rw [Finmap.lookup_insert_of_ne _ hnewNeSib.symm, Finmap.lookup_insert_of_ne _ hleafNeSib.symm]; exact hlS1
    let o4 := o3.insert sibAddr (Function.update rowS1 parentField (.ptr sibAddr))
    have hd4 : o4.Disjoint frame := rows_disjoint_insert_left hd3 hnotF
    obtain ⟨sibR', hwSib, hd5, hk5, _, _, hparS', hc0S, hc1S, hc2S, hc3S, hi0S, hi1S, hi2S, hdll5, hag45⟩ :=
      writeNodeFieldsStep_exec reg7 rNull rNull rNull rNull reg18 rNull rNull hr2_7 (Finmap.lookup_insert _) hd4
    let o5 := o4.insert sibAddr sibR'
    -- Checkpoint at `o5`: ALL 4 items `[i0, i1, i2, i3]` have `ItemStored o5 leaf.addr`!
    have hallItemsO5 : ∀ it ∈ [i0, i1, i2, i3], ItemStored o5 leaf.addr it := by
      intro it hit
      have hitIn : it ∈ allIts := by rw [hallEq]; exact hit
      have hitAddrM : it.addr ∈ [i0.addr, i1.addr, i2.addr, i3.addr] := hmemIts it hitIn
      have hneSib : it.addr ≠ sibAddr := hItsNeSib it.addr hitAddrM
      have hneLeaf : it.addr ≠ leaf.addr := fun eq => hndA1.2.2 leaf.addr (by simp) it.addr hitAddrM eq.symm
      have hst3 : ItemStored o3 leaf.addr it := by
        simp only [allIts, List.mem_append, List.mem_singleton] at hitIn
        rcases hitIn with (hl | hEq) | hr
        · have hitM : it ∈ leaf.items := by rw [hdy.hleafIts]; exact List.mem_append_left _ hl
          have hneNew : it.addr ≠ newIt.addr := fun eq => hnewNotLeafI (List.mem_map.mpr ⟨it, hitM, eq⟩)
          exact (hitsL it hitM).congr (agreeStruct_trans (hagO_o1 it.addr hneSib)
            (agreeStruct_trans (hag12 it.addr hneLeaf) (agreeStruct_insert_ne hneNew)))
        · subst it
          refine ⟨Function.update rowN2 parentField (.ptr leaf.addr), Finmap.lookup_insert _,
            Function.update_self ..,
            by simpa [Function.update_of_ne (by decide : child0Field ≠ parentField)] using (hfN2 child0Field (by decide)).trans hc0N,
            by simpa [Function.update_of_ne (by decide : child1Field ≠ parentField)] using (hfN2 child1Field (by decide)).trans hc1N,
            by simpa [Function.update_of_ne (by decide : child2Field ≠ parentField)] using (hfN2 child2Field (by decide)).trans hc2N,
            by simpa [Function.update_of_ne (by decide : child3Field ≠ parentField)] using (hfN2 child3Field (by decide)).trans hc3N,
            by simpa [Function.update_of_ne (by decide : lowField ≠ parentField)] using (hfN2 lowField (by decide)).trans hloN,
            by simpa [Function.update_of_ne (by decide : highField ≠ parentField)] using (hfN2 highField (by decide)).trans hhiN,
            by simpa [Function.update_of_ne (by decide : payloadField ≠ parentField)] using (hfN2 payloadField (by decide)).trans hpayN⟩
        · have hitM : it ∈ leaf.items := by rw [hdy.hleafIts]; exact List.mem_append_right _ hr
          have hneNew : it.addr ≠ newIt.addr := fun eq => hnewNotLeafI (List.mem_map.mpr ⟨it, hitM, eq⟩)
          exact (hitsL it hitM).congr (agreeStruct_trans (hagO_o1 it.addr hneSib)
            (agreeStruct_trans (hag12 it.addr hneLeaf) (agreeStruct_insert_ne hneNew)))
      exact hst3.congr (agreeStruct_trans (agreeStruct_insert_ne hneSib) (hag45 it.addr hneSib))
    -- Step 7: reparent `i3` to `sibAddr`
    have hi3St5 : ItemStored o5 leaf.addr i3 := hallItemsO5 i3 (by simp)
    have ⟨rowI3, hrowI3, _⟩ := hi3St5
    let o6 := o5.insert i3.addr (Function.update rowI3 parentField (.ptr sibAddr))
    have hd6 : o6.Disjoint frame :=
      rows_disjoint_insert_left hd5 (fun hf => hd5 _ (Finmap.mem_of_lookup_eq_some hrowI3) hf)
    let regU := Function.update reg2 reg6 (.ptr i2.addr)
    let u : Store24 := ⟨regU, o6 ∪ frame⟩
    have hcomExec : commitBottomStep.exec s = some u := by
      rw [hsEq]
      apply Step.exec_ifEq_false (by change s.reg reg18 ≠ s.reg rNull; rw [hr18', hdy.hregNull]; simp)
      refine Step.exec_seq halloc ?_
      refine Step.exec_seq hdllStep ?_
      refine Step.exec_seq hwLeaf ?_
      refine Step.exec_seq (by
        have h := exec_write_owned (b := reg4) (f := parentField) (v := reg5) hr2_4 hlN2 hd2
        rw [hr2_5] at h; exact h) ?_
      refine Step.exec_seq (by
        have h := exec_write_owned (b := reg7) (f := parentField) (v := reg7) hr2_7 hlS3 hd3
        rw [hr2_7] at h; exact h) ?_
      refine Step.exec_seq hwSib ?_
      refine Step.exec_seq (by
        have h := exec_write_owned (b := reg18) (f := parentField) (v := reg7) hr2_18 hrowI3 hd5
        rw [hr2_7] at h; exact h) ?_
      simpa [Step.seqList, Store.put, hr2_17, regU, u] using Step.exec_copy (F := 10) reg17 reg6 ⟨reg2, o6 ∪ frame⟩
    have hcomRun := (commitBottomStep.sound rGuard hcomExec).1
    rw [hcomAllocs] at hcomRun
    -- Build `leaf'`, `sib` and `SplitInv ctx leaf' sib i2 items' o6 u frame`!
    let leaf' : NTree 0 := ⟨leaf.addr, [i0, i1], by simp, by simp⟩
    let sib : NTree 0 := ⟨sibAddr, [i3], by simp, by simp⟩
    have hitemsU : ctx.splitItems leaf' sib i2 = items' := by
      rw [← hdy.hitems']
      simp only [NPath.splitItems, leaf', sib, NTree.inOrder]
      change ctx.leftInOrder ++ [i0, i1] ++ [i2] ++ [i3] ++ ctx.rightInOrder =
        ctx.leftInOrder ++ allIts ++ ctx.rightInOrder
      rw [hallEq]; simp [List.append_assoc]
    have hpSplit : (ctx.splitAllAddrs leaf' sib i2).Perm (sibAddr :: newIt.addr :: (ctx.plug leaf).allAddrs) := by
      have h1 := ctx.ctxAddrs_split_perm leaf' sib i2
      have h2 := leaf'.allAddrs_leaf_perm
      have h3 := sib.allAddrs_leaf_perm
      refine h1.trans ?_
      refine (((h2.append_left ctx.ctxAddrs).append_right [i2.addr]).append h3).trans ?_
      refine List.Perm.trans ?_ (List.Perm.cons sibAddr hpNewAll.symm)
      simp only [leaf', sib, List.map_cons, List.map_nil]
      rw [List.perm_iff_count]; intro x; simp only [List.count_append, List.count_cons, List.count_nil]; omega
    have hndU : (ctx.splitAllAddrs leaf' sib i2).Nodup :=
      hpSplit.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnotNewAll, List.nodup_cons.mpr ⟨hdy.hnewNotIn, hdy.hnodupOld⟩⟩)
    have hk6 : o6.keys = insert sibAddr owned.keys := by
      rw [keys_insert_of_lookup hrowI3, hk5, keys_insert_of_lookup hlS3, keys_insert_of_lookup hlN2, hk2, hk1]
      exact keys_insert_eq owned sibAddr (fun _ => .nil)
    have hkeysU : o6.keys = (ctx.splitAllAddrs leaf' sib i2).toFinset := by
      rw [hk6, hdy.hkeys]; ext a
      simp only [Finset.mem_insert, List.mem_toFinset, hpSplit.mem_iff, List.mem_cons]
    have hcard6 : o6.keys.card = owned.keys.card + 1 := by
      rw [hk6, Finset.card_insert_of_notMem (by rwa [Finmap.mem_keys])]
    have hctxU : ctx.NodesStored o6 leaf'.rootAddr := by
      refine hctxNodes.congr (fun a ha => ?_)
      have haM : a ∈ ctx.ctxAddrs := (ctx.mem_ctxAddrs_iff a).mpr ha
      have hneSib : a ≠ sibAddr := fun eq => hnotAll (eq ▸ List.mem_append_left _ (List.mem_append_left _ haM))
      have hneLeaf : a ≠ leaf.addr := fun eq => hndA2.2.2 a haM leaf.addr (by simp) eq
      have hneNew : a ≠ newIt.addr := fun eq => hnewNotCtx (eq ▸ haM)
      have hneI3 : a ≠ i3.addr := fun eq => hndA1.2.2 a (List.mem_append_left _ haM) i3.addr (by simp) eq
      exact agreeStruct_trans (hagO_o1 a hneSib)
        (agreeStruct_trans (hag12 a hneLeaf)
          (agreeStruct_trans (agreeStruct_insert_ne hneNew)
            (agreeStruct_trans (agreeStruct_insert_ne hneSib)
              (agreeStruct_trans (hag45 a hneSib) (agreeStruct_insert_ne hneI3)))))
    have hleafU : leaf'.NodesStored o6 (ctx.parentOf leaf'.rootAddr) := by
      have hlkL6 : o6.lookup leaf.addr = some leafR' := by
        rw [Finmap.lookup_insert_of_ne _ (fun eq => hndA1.2.2 leaf.addr (by simp) i3.addr (by simp) eq),
          Finmap.lookup_insert_of_ne _ hleafNeSib, Finmap.lookup_insert_of_ne _ hleafNeSib,
          Finmap.lookup_insert_of_ne _ hnewNeLeaf.symm]
        exact Finmap.lookup_insert _
      refine ⟨⟨leafR', hlkL6, hparL'.trans hparL1,
        hc0L.trans hr2_Null, hc1L.trans hr2_Null, hc2L.trans hr2_Null, hc3L.trans hr2_Null,
        by simpa [leaf', optPtr] using hi0L.trans hr2_15,
        by simpa [leaf', optPtr] using hi1L.trans hr2_16,
        by simpa [leaf', optPtr] using hi2L.trans hr2_Null⟩, ?_⟩
      intro it hit
      have hit' : it = i0 ∨ it = i1 := by simpa [leaf'] using hit
      have hI0 := List.nodup_cons.mp hndIts
      have hI1 := List.nodup_cons.mp hI0.2
      have hneI3 : it.addr ≠ i3.addr := by
        rcases hit' with rfl | rfl
        · exact fun eq => hI0.1 (by simp [eq])
        · exact fun eq => hI1.1 (by simp [eq])
      exact (hallItemsO5 it (by rcases hit' with rfl | rfl <;> simp)).congr (agreeStruct_insert_ne hneI3)
    have hsibU : sib.NodesStored o6 sib.rootAddr := by
      have hlkS6 : o6.lookup sibAddr = some sibR' := by
        rw [Finmap.lookup_insert_of_ne _ (hItsNeSib i3.addr (by simp)).symm]
        exact Finmap.lookup_insert _
      refine ⟨⟨sibR', hlkS6,
        by rw [hparS']; change Function.update rowS1 parentField (.ptr sibAddr) parentField = .ptr sibAddr; exact Function.update_self ..,
        hc0S.trans hr2_Null, hc1S.trans hr2_Null, hc2S.trans hr2_Null, hc3S.trans hr2_Null,
        by simpa [sib, optPtr] using hi0S.trans hr2_18,
        by simpa [sib, optPtr] using hi1S.trans hr2_Null,
        by simpa [sib, optPtr] using hi2S.trans hr2_Null⟩, ?_⟩
      intro it hit
      have heq : it = i3 := by simpa [sib] using hit
      subst it
      exact hi3St5.reparent hrowI3
    have hi2U : ∃ hMid, ItemStored o6 hMid i2 := by
      have hI0 := List.nodup_cons.mp hndIts
      have hI1 := List.nodup_cons.mp hI0.2
      have hI2 := List.nodup_cons.mp hI1.2
      exact ⟨leaf.addr, (hallItemsO5 i2 (by simp)).congr (agreeStruct_insert_ne (fun eq => hI2.1 (by simp [eq])))⟩
    have hdll16 : ∀ L, DLLAt o1 L → DLLAt o6 L := fun L hd =>
      (((((hdll2 L hd).congr_insert_struct hlN2 (by decide : 2 ≤ parentField.val)).congr_insert_struct
        hlS3 (by decide : 2 ≤ parentField.val)) |> hdll5 L).congr_insert_struct
        hrowI3 (by decide : 2 ≤ parentField.val))
    have hdllO1_disj : ∀ L, (∀ a ∈ L, a ≠ leaf.addr ∧ a ≠ sibAddr ∧ a ∉ ctx.rightLevel 0) →
        DLLAt owned L → DLLAt o1 L := by
      intro L hdisjL hd
      refine hd.congr (fun a ha rx hrx => ?_)
      obtain ⟨hneL, hneS, hnotR⟩ := hdisjL a ha
      refine ⟨rx, ?_, rfl, rfl⟩
      rw [hlkUnch1 a hneL hneS (fun s0 ss heq => fun eq => hnotR (by rw [heq]; simp [eq])),
        Finmap.lookup_insert_of_ne _ hneS]
      exact hrx
    have hdllIU : DLLAt o6 (items'.map Item.addr) := by
      apply hdll16
      apply hdllO1_disj _ _ hdy.hdllI
      intro a ha
      have haIn : a ∈ ctx.ctxAddrs ∨ a ∈ [i0.addr, i1.addr, i2.addr, i3.addr] := by
        have hmem : a ∈ (ctx.splitItems leaf' sib i2).map Item.addr := hitemsU.symm ▸ ha
        have hmemA : a ∈ ctx.splitAllAddrs leaf' sib i2 := List.mem_append_left _ hmem
        have hm2 := hpSplit.mem_iff.mp hmemA
        have hneS : a ≠ sibAddr := by
          have ha2 : a ∈ (ctx.leftInOrder ++ allIts ++ ctx.rightInOrder).map Item.addr := hdy.hitems' ▸ ha
          simp only [List.map_append, List.mem_append] at ha2
          rcases ha2 with (hL | hM) | hR
          · exact fun eq => hnotAll (eq ▸ List.mem_append_left _ (List.mem_append_left _
              ((ctx.mem_ctxAddrs_iff a).mpr (.inl hL))))
          · rw [hallEq] at hM; exact hItsNeSib a (by simpa using hM)
          · exact fun eq => hnotAll (eq ▸ List.mem_append_left _ (List.mem_append_left _
              ((ctx.mem_ctxAddrs_iff a).mpr (.inr (.inl hR)))))
        have hm3 : a ∈ newIt.addr :: (ctx.plug leaf).allAddrs := by
          rcases List.mem_cons.mp hm2 with eq | hrest
          · exact (hneS eq).elim
          · exact hrest
        have hm4 := hpNewAll.mem_iff.mp hm3
        rcases List.mem_append.mp hm4 with hCL | hI
        · rcases List.mem_append.mp hCL with hC | hL
          · exact .inl hC
          · have hL' : a = leaf.addr := by simpa using hL
            exfalso
            have ha2 : a ∈ (ctx.leftInOrder ++ allIts ++ ctx.rightInOrder).map Item.addr := hdy.hitems' ▸ ha
            simp only [List.map_append, List.mem_append] at ha2
            rcases ha2 with (hLi | hM) | hRi
            · exact hndA2.2.2 a ((ctx.mem_ctxAddrs_iff a).mpr (.inl hLi)) leaf.addr (by simp) hL'
            · rw [hallEq] at hM; exact hndA1.2.2 leaf.addr (by simp) a (by simpa using hM) hL'.symm
            · exact hndA2.2.2 a ((ctx.mem_ctxAddrs_iff a).mpr (.inr (.inl hRi))) leaf.addr (by simp) hL'
        · exact .inr hI
      have hndOldSp := List.nodup_append.mp hdy.hnodupOld
      have hnotRight0 : a ∉ ctx.rightLevel 0 := by
        intro hr0
        have haN : a ∈ (ctx.plug leaf).allNodeAddrs :=
          ((ctx.plug leaf).mem_allNodeAddrs_iff a).mpr ⟨0, Nat.zero_le H, by rw [hlev0]; simp [hr0]⟩
        have ha2 : a ∈ (ctx.leftInOrder ++ allIts ++ ctx.rightInOrder).map Item.addr := hdy.hitems' ▸ ha
        simp only [List.map_append, List.mem_append] at ha2
        rcases ha2 with (hLi | hM) | hRi
        · exact hndOldSp.2.2 a (by simp [NTree.allItemAddrs, ctx.plug_inOrder, hLi]) a haN rfl
        · rcases List.mem_map.mp hM with ⟨it, hit, rfl⟩
          simp only [allIts, List.mem_append, List.mem_singleton] at hit
          rcases hit with (hl | hEq) | hr
          · exact hndOldSp.2.2 it.addr (by simp [NTree.allItemAddrs, ctx.plug_inOrder, NTree.inOrder, hdy.hleafIts]; exact .inr (.inl ⟨it, hl, rfl⟩)) it.addr haN rfl
          · subst it; exact hdy.hnewNotIn (List.mem_append_right _ haN)
          · exact hndOldSp.2.2 it.addr (by simp [NTree.allItemAddrs, ctx.plug_inOrder, NTree.inOrder, hdy.hleafIts]; exact .inr (.inr (.inl ⟨it, hr, rfl⟩))) it.addr haN rfl
        · exact hndOldSp.2.2 a (by simp [NTree.allItemAddrs, ctx.plug_inOrder, hRi]) a haN rfl
      refine ⟨?_, ?_, hnotRight0⟩
      · rcases haIn with hC | hI
        · exact fun eq => hndA2.2.2 a hC leaf.addr (by simp) eq
        · exact fun eq => hndA1.2.2 leaf.addr (by simp) a hI eq.symm
      · rcases haIn with hC | hI
        · exact fun eq => hnotAll (eq ▸ List.mem_append_left _ (List.mem_append_left _ hC))
        · exact hItsNeSib a hI
    have hdllNU : ∀ d ≤ H, DLLAt o6 (ctx.splitLevel d leaf' sib) := by
      intro d hd
      by_cases hd0 : d = 0
      · subst d
        have hlevEq : ctx.splitLevel 0 leaf' sib = ctx.leftLevel 0 ++ [leaf.addr, sibAddr] ++ ctx.rightLevel 0 := by
          simp [NPath.splitLevel, leaf', sib, NTree.levelAt, List.append_assoc]
        rw [hlevEq]; exact hdll16 _ hdllL0'
      · have hlevEq : ctx.splitLevel d leaf' sib = (ctx.plug leaf).levelAt d := by
          rw [ctx.plug_levelAt_gt leaf (by omega)]
          simp [NPath.splitLevel, hd0]
        rw [hlevEq]
        apply hdll16
        apply hdllO1_disj _ _ (hdy.hdllN d hd)
        intro a ha
        have hndN := (List.nodup_append.mp hdy.hnodupOld).2.1
        have hpw : ((List.range (H + 1)).map (fun k => (ctx.plug leaf).levelAt k)).Pairwise List.Disjoint :=
          (List.nodup_flatten.mp hndN).2
        rw [List.pairwise_map] at hpw
        have hr := List.pairwise_iff_getElem.mp hpw
        have hg := hr 0 d (by simp) (by simpa using (show d < H + 1 by omega)) (by omega)
        simp only [List.getElem_range] at hg
        have hnot0 : a ∉ (ctx.plug leaf).levelAt 0 := fun ha0 => hg ha0 ha
        rw [hlev0] at hnot0
        exact ⟨fun eq => hnot0 (by simp [eq]),
          fun eq => hnotNewAll (List.mem_cons_of_mem _ (eq ▸ List.mem_append_right _ (((ctx.plug leaf).mem_allNodeAddrs_iff a).mpr ⟨d, hd, ha⟩))),
          fun hm => hnot0 (by simp [hm])⟩
    have invU : SplitInv ctx leaf' sib i2 items' o6 u frame :=
      ⟨rfl, hd6,
        by dsimp only [u, regU]; eval_upd; rw [hreg2_eq rRoot (by decide) (by decide)]; exact hdy.hregRoot,
        by dsimp only [u, regU]; eval_upd; exact hr2_Null,
        by dsimp only [u, regU]; eval_upd; exact hr2_5,
        by dsimp only [u, regU]; eval_upd,
        by dsimp only [u, regU]; eval_upd; exact hr2_7,
        hitemsU, hndU, hdy.hsorted, hkeysU, hctxU, hleafU, hsibU, hi2U, hdllIU, hdllNU⟩
    -- Run `splitLoopRoutine` from `u`!
    obtain ⟨v, owned', root', phi', workLoop, hloopRun, hheap', hdisj', hrRoot', _, _, hr4',
      hmod', hworkLoop, hcardLe', hcardGe'⟩ := splitLoopRoutine_runs ctx leaf' sib i2 items' o6 frame u invU
    -- Final copy `rItem := reg4`
    let t : Store24 := v.put rItem (v.reg reg4)
    have hcopyRun := ((Step.copy (R := R) (F := 10) reg4 rItem).sound rGuard (Step.exec_copy reg4 rItem v)).1
    rw [hcopyAllocs, hcopyCost] at hcopyRun
    have hfullRun := Routine.seq_runs rGuard hcomRun (Routine.seq_runs rGuard hloopRun hcopyRun)
    have hcredDrop : splitCredit ctx leaf' sib + 1 = (ctx.plug leaf).credit := by
      have hleafLen3 : leaf.items.length = 3 := by
        rw [hdy.hleafIts, List.length_append]; simp [allIts] at hallLen4; omega
      have hdeg4 : degreeCredit (leaf.items.length + 1) = 2 := by rw [hleafLen3]; rfl
      rw [ctx.plug_credit leaf]
      change ctx.credit + degreeCredit (2 + 1) + degreeCredit (1 + 1) + 1 = ctx.credit + degreeCredit (leaf.items.length + 1)
      rw [hdeg4]; rfl
    have hsSz : s.size = owned.keys.card + frame.keys.card := by
      simp only [Store.size, hdy.hheap, rows_union_card hdy.hdisj]
    have hvSz : v.size = owned'.keys.card + frame.keys.card := by
      simp only [Store.size, hheap', rows_union_card hdisj']
    have htSz : t.size = v.size := rfl
    refine ⟨t, owned', root', phi', commitBottomStep.cost + (workLoop + 1 + 1) + 1,
      hfullRun.mono (by omega) (by omega), hheap', hdisj', ?_, ?_, hmod', ?_, by omega, by omega⟩
    · dsimp only [t, Store.put]; eval_upd; exact hrRoot'
    · dsimp only [t, Store.put]; eval_upd; rw [hr4']; dsimp only [u, regU]; eval_upd; exact hr2_4
    · have hmul : K_split * splitCredit ctx leaf' sib + K_split = K_split * (ctx.plug leaf).credit := by
        rw [← hcredDrop, Nat.mul_add, Nat.mul_one]
      omega

/-! #### `insertAfterRoutine` and `insertBeforeRoutine` (`O(1)` Amortized) -/


/-- Allocates and initializes the new item in `reg4`, splices it after `rItem` in the item DLL,
locates the target bottom node `reg5`, and loads its 2..4 updated item pointers into `reg15..reg18`. -/
def insertAfterPreStep : Step R 10 :=
  Step.seqList [
    .clear rNull,
    .alloc reg4,
    .write reg4 lowField rKey,
    .write reg4 highField rKey,
    .write reg4 payloadField rPay,
    dllSpliceAfterStep rItem reg4 reg8,
    .read rItem parentField reg5,
    .read reg5 child0Field reg19,
    .ifEq reg19 rNull
      (Step.seqList [
        .read reg5 item0Field reg15,
        .read reg5 item1Field reg16,
        .read reg5 item2Field reg17,
        .ifEq rItem reg15
          (Step.seqList [.copy reg17 reg18, .copy reg16 reg17, .copy reg4 reg16])
          (.ifEq rItem reg16
            (Step.seqList [.copy reg17 reg18, .copy reg4 reg17])
            (.copy reg4 reg18))])
      (Step.seqList [
        .read reg8 parentField reg5,
        .read reg5 item0Field reg15,
        .read reg5 item1Field reg16,
        .read reg5 item2Field reg17,
        .copy reg17 reg18,
        .copy reg16 reg17,
        .copy reg15 reg16,
        .copy reg4 reg15])
  ]

/-- Symmetric pre-step for `insertBeforeRoutine`. -/
def insertBeforePreStep : Step R 10 :=
  Step.seqList [
    .clear rNull,
    .alloc reg4,
    .write reg4 lowField rKey,
    .write reg4 highField rKey,
    .write reg4 payloadField rPay,
    dllSpliceBeforeStep rItem reg4 reg8,
    .read rItem parentField reg5,
    .read reg5 child0Field reg19,
    .ifEq reg19 rNull
      (Step.seqList [
        .read reg5 item0Field reg15,
        .read reg5 item1Field reg16,
        .read reg5 item2Field reg17,
        .ifEq rItem reg15
          (Step.seqList [.copy reg17 reg18, .copy reg16 reg17, .copy reg15 reg16, .copy reg4 reg15])
          (.ifEq rItem reg16
            (Step.seqList [.copy reg17 reg18, .copy reg16 reg17, .copy reg4 reg16])
            (Step.seqList [.copy reg17 reg18, .copy reg4 reg17]))])
      (Step.seqList [
        .read reg8 parentField reg5,
        .read reg5 item0Field reg15,
        .read reg5 item1Field reg16,
        .read reg5 item2Field reg17,
        .ifEq reg16 rNull
          (Step.seqList [.copy reg4 reg16, .clear reg18])
          (.ifEq reg17 rNull
            (Step.seqList [.copy reg4 reg17, .clear reg18])
            (.copy reg4 reg18))])
  ]

/-- Inserts a new `(key, payload)` item immediately after `rItem` in true `O(1)` amortized work. -/
def insertAfterRoutine : Prog24 :=
  Routine.seq rGuard (insertAfterPreStep.toRoutine rGuard) bottomCommitAndSplitRoutine

/-- Inserts a new `(key, payload)` item immediately before `rItem` in true `O(1)` amortized work. -/
def insertBeforeRoutine : Prog24 :=
  Routine.seq rGuard (insertBeforePreStep.toRoutine rGuard) bottomCommitAndSplitRoutine

def C_pot_ins : ℕ := K_split
def C_ins_after : ℕ := insertAfterPreStep.cost + commitBottomStep.cost + 3 * K_split + 7
def C_ins_before : ℕ := insertBeforePreStep.cost + commitBottomStep.cost + 3 * K_split + 7


/-- Helper: allocates `reg4`, writes `low/high/payload`, and returns updated heap & fresh address. -/
private theorem allocInitItem_exec (s : Store24) (owned frame : Rows) (k : ℝ) (pay : Word)
    (hheap : s.heap = owned ∪ frame) (hdisj : owned.Disjoint frame)
    (hk : s.reg rKey = .scalar k) (hp : s.reg rPay = pay) :
    let newA := (owned ∪ frame).keys.sup Nat.succ
    let reg1 := Function.update (Function.update s.reg rNull .nil) reg4 (.ptr newA)
    let rowNew : Record := Function.update (Function.update (Function.update (fun _ => .nil)
      lowField (.scalar k)) highField (.scalar k)) payloadField pay
    let o1 := owned.insert newA rowNew
    (Step.seqList [.clear rNull, .alloc reg4,
      .write reg4 lowField rKey, .write reg4 highField rKey, .write reg4 payloadField rPay]).exec s =
      some ⟨reg1, o1 ∪ frame⟩ ∧
    newA ∉ owned ∧ newA ∉ frame ∧ o1.Disjoint frame ∧
    o1.keys = insert newA owned.keys ∧
    rowNew child0Field = .nil ∧ rowNew child1Field = .nil ∧
    rowNew child2Field = .nil ∧ rowNew child3Field = .nil ∧
    rowNew lowField = .scalar k ∧ rowNew highField = .scalar k ∧ rowNew payloadField = pay := by
  intro newA reg1 rowNew o1
  have hsEq : s = ⟨s.reg, owned ∪ frame⟩ := by cases s; cases hheap; rfl
  let reg0 := Function.update s.reg rNull .nil
  obtain ⟨halloc, hnotO, hnotF, hd0⟩ := exec_alloc_owned reg4 reg0 owned frame hdisj
  have hr1_4 : reg1 reg4 = .ptr newA := by dsimp only [reg1]; eval_upd
  have hr1_K : reg1 rKey = .scalar k := by dsimp only [reg1]; eval_upd; exact hk
  have hr1_P : reg1 rPay = pay := by dsimp only [reg1]; eval_upd; exact hp
  let rA := Function.update (fun _ : Fields => Word.nil) lowField (.scalar k)
  let rB := Function.update rA highField (.scalar k)
  have hd : ∀ r, (owned.insert newA r).Disjoint frame := fun _ => rows_disjoint_insert_left hdisj hnotF
  refine ⟨?_, hnotO, hnotF, hd rowNew, keys_insert_eq owned newA rowNew, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsEq]
    refine Step.exec_seq (Step.exec_clear rNull _) ?_
    refine Step.exec_seq halloc ?_
    refine Step.exec_seq (by
      simpa [hr1_K, rA, rows_insert_same] using
        exec_write_owned (b := reg4) (f := lowField) (v := rKey) hr1_4 (Finmap.lookup_insert _) hd0) ?_
    refine Step.exec_seq (by
      simpa [hr1_K, rB, rows_insert_same] using
        exec_write_owned (b := reg4) (f := highField) (v := rKey) hr1_4 (Finmap.lookup_insert _) (hd rA)) ?_
    simpa [Step.seqList, hr1_P, rowNew, o1, rows_insert_same] using
      exec_write_owned (b := reg4) (f := payloadField) (v := rPay) hr1_4 (Finmap.lookup_insert _) (hd rB)
  · dsimp only [rowNew]; eval_upd
  · dsimp only [rowNew]; eval_upd
  · dsimp only [rowNew]; eval_upd
  · dsimp only [rowNew]; eval_upd
  · dsimp only [rowNew]; eval_upd
  · dsimp only [rowNew]; eval_upd
  · dsimp only [rowNew]; eval_upd

/-- Framed `O(1)` amortized theorem for `insertAfterRoutine`. -/
theorem insertAfterRoutine_runs (s : Store24) (owned frame : Rows)
    (root : ℕ) (preI sufI : List Item) (tgt : Item) (phi : ℕ) (k : ℝ) (pay : Word)
    (hheap : s.heap = owned ∪ frame) (hdisj : owned.Disjoint frame)
    (hregRoot : s.reg rRoot = .ptr root) (hregItem : s.reg rItem = .ptr tgt.addr)
    (hregKey : s.reg rKey = .scalar k) (hregPay : s.reg rPay = pay)
    (hmod : Tree24Model root (preI ++ [tgt] ++ sufI) phi owned)
    (hlt : tgt.key < k)
    (hnext : ∀ s0, sufI.head? = some s0 → k < s0.key) :
    ∃ t owned' root' newA phi' work,
      insertAfterRoutine.Runs s t work (t.size + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      t.reg rRoot = .ptr root' ∧ t.reg rItem = .ptr newA ∧
      newA ∉ owned ∧
      Tree24Model root' (preI ++ [tgt, ⟨newA, k, pay⟩] ++ sufI) phi' owned' ∧
      work + C_pot_ins * phi' ≤ C_pot_ins * phi + C_ins_after ∧
      t.size ≤ frame.keys.card + 2 * (preI.length + sufI.length + 2) := by
  obtain ⟨H, tree, hrootEq, hinOrder, hndTree, hsortedOld, hkeysOld, hnodesOld, hdllIOld, hdllNOld, hphiEq⟩ := hmod
  -- Phase 1: allocate & initialize `newA`, splice after `tgt.addr` in item DLL
  obtain ⟨halloc5, hnotO, hnotF, hd1, hk1, hc0N, hc1N, hc2N, hc3N, hloN, hhiN, hpayN⟩ :=
    allocInitItem_exec s owned frame k pay hheap hdisj hregKey hregPay
  let newA := (owned ∪ frame).keys.sup Nat.succ
  let newIt : Item := ⟨newA, k, pay⟩
  let items' := preI ++ [tgt, newIt] ++ sufI
  let reg1 := Function.update (Function.update s.reg rNull .nil) reg4 (.ptr newA)
  let rowNew : Record := Function.update (Function.update (Function.update (fun _ => .nil)
    lowField (.scalar k)) highField (.scalar k)) payloadField pay
  let o1 := owned.insert newA rowNew
  have hnewNotIn : newA ∉ tree.allAddrs := fun hm =>
    hnotO (Finmap.mem_keys.mp (hkeysOld ▸ List.mem_toFinset.mpr hm))
  have hdllI_o1 : DLLAt o1 (preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr) := by
    have hmap : tree.inOrder.map Item.addr = preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr := by
      rw [hinOrder]; simp
    have hnotI : newA ∉ preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr := fun hm =>
      hnewNotIn (List.mem_append_left _ (by rw [NTree.allItemAddrs, hmap]; exact hm))
    exact (hmap ▸ hdllIOld).congr_insert_fresh hnotI
  have hndI : (preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr).Nodup := by
    have hmap : tree.inOrder.map Item.addr = preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr := by
      rw [hinOrder]; simp
    rw [← hmap]; exact (List.nodup_append.mp hndTree).1
  have hnewNotI : newA ∉ preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr := fun hm =>
    hnewNotIn (List.mem_append_left _ (by rw [NTree.allItemAddrs, hinOrder]; simpa using hm))
  obtain ⟨o2, hdllSplice, hd2, hk2, hdllI', hag12, hlkUnch2⟩ :=
    dllSpliceAfterStep_exec (rT := rItem) (rN := reg4) (rX := reg8) (by decide) (by decide) (by decide)
      ⟨reg1, o1 ∪ frame⟩ o1 frame (preI.map Item.addr) (sufI.map Item.addr) tgt.addr newA
      rfl hd1
      (by dsimp only [reg1]; eval_upd; exact hregItem)
      (by dsimp only [reg1]; eval_upd)
      (by dsimp only [reg1]; eval_upd)
      hdllI_o1 hndI (Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inl rfl))) hnewNotI
  let reg2 := Function.update reg1 reg8 (optPtr (sufI.map Item.addr).head?)
  have hreg2_base : ∀ r, r ≠ rNull → r ≠ reg4 → r ≠ reg8 → reg2 r = s.reg r := by
    intro r hN h4 h8; dsimp only [reg2, reg1]; rw [Function.update_of_ne h8, Function.update_of_ne h4, Function.update_of_ne hN]
  have hagO_o2 : ∀ a, a ≠ newA → AgreeStruct owned o2 a := fun a ha =>
    agreeStruct_trans (agreeStruct_insert_ne ha) (hag12 a)
  have hnodesO2 : tree.NodesStored o2 tree.rootAddr :=
    hnodesOld.congr (fun a ha => hagO_o2 a (fun eq => hnewNotIn (eq ▸ ha)))
  have hdllNO2 : ∀ d ≤ H, DLLAt o2 (tree.levelAt d) := by
    intro d hd
    refine (hdllNOld d hd).congr (fun a ha rx hrx => ?_)
    have haN : a ∈ tree.allNodeAddrs := (tree.mem_allNodeAddrs_iff a).mpr ⟨d, hd, ha⟩
    have hndSp := List.nodup_append.mp hndTree
    have hnotI : a ∉ tree.allItemAddrs := fun hm => hndSp.2.2 a hm a haN rfl
    have hneNew : a ≠ newA := fun eq => hnewNotIn (eq ▸ List.mem_append_right _ haN)
    have hneTgt : a ≠ tgt.addr := fun eq => hnotI (by rw [NTree.allItemAddrs, hinOrder, eq]; simp)
    refine ⟨rx, ?_, rfl, rfl⟩
    rw [hlkUnch2 a hneTgt hneNew (fun s0 ss heq => fun eq => hnotI (by
      rw [NTree.allItemAddrs, hinOrder]; simp only [List.map_append, List.mem_append]
      right; rw [heq, eq]; simp)),
      Finmap.lookup_insert_of_ne _ hneNew]
    exact hrx
  have hnewRowO2 : ∃ rowN2, o2.lookup newA = some rowN2 ∧
      rowN2 child0Field = .nil ∧ rowN2 child1Field = .nil ∧
      rowN2 child2Field = .nil ∧ rowN2 child3Field = .nil ∧
      rowN2 lowField = .scalar k ∧ rowN2 highField = .scalar k ∧ rowN2 payloadField = pay := by
    obtain ⟨rowN2, hlN2, hfN2⟩ := hag12 newA rowNew (Finmap.lookup_insert _)
    exact ⟨rowN2, hlN2,
      (hfN2 child0Field (by decide)).trans hc0N,
      (hfN2 child1Field (by decide)).trans hc1N,
      (hfN2 child2Field (by decide)).trans hc2N,
      (hfN2 child3Field (by decide)).trans hc3N,
      (hfN2 lowField (by decide)).trans hloN,
      (hfN2 highField (by decide)).trans hhiN,
      (hfN2 payloadField (by decide)).trans hpayN⟩
  have hsorted' : List.Pairwise (· < ·) (items'.map Item.key) :=
    pairwise_insertAfter hsortedOld hlt hnext
  have hdllI'_eq : DLLAt o2 (items'.map Item.addr) := by
    simpa [items', newIt, List.map_append] using hdllI'
  have hkeysO2 : o2.keys = insert newA tree.allAddrs.toFinset := by rw [hk2, hk1, hkeysOld]
  have hpreSeq : ∀ (tail : Step R 10) (u : Store24),
      tail.exec ⟨reg2, o2 ∪ frame⟩ = some u →
      (Step.seqList [.clear rNull, .alloc reg4,
        .write reg4 lowField rKey, .write reg4 highField rKey, .write reg4 payloadField rPay,
        dllSpliceAfterStep rItem reg4 reg8, tail]).exec s = some u := by
    intro tail u htail
    have ha := halloc5
    simp only [Step.seqList, Step.exec, Option.bind_eq_some_iff] at ha ⊢
    rcases ha with ⟨s1, h1, s2, h2, s3, h3, s4, h4, h5⟩
    exact ⟨s1, h1, s2, h2, s3, h3, s4, h4, ⟨reg1, o1 ∪ frame⟩, h5, ⟨reg2, o2 ∪ frame⟩, hdllSplice, htail⟩
  -- Phase 2: locate `tgt` in `tree` to produce `BottomInsertReady`!
  have htgtMem : tgt ∈ tree.inOrder := by rw [hinOrder]; simp
  have hready : ∃ (ctx0 : NPath 0 H) (leaf : NTree 0) (lIts rIts : List Item) (u : Store24),
      insertAfterPreStep.exec s = some u ∧
      ctx0.plug leaf = tree ∧
      BottomInsertReady ctx0 leaf lIts rIts newIt items' o2 u frame := by
    match tree.locateItem tgt htgtMem with
    | .bottom ctx leaf lIts rIts hplug hleaf =>
        have hndPlug : (ctx.plug leaf).allAddrs.Nodup := hplug.symm ▸ hndTree
        have hnodesPlug : (ctx.plug leaf).NodesStored o2 (ctx.rootOf leaf.addr) := by
          have : (ctx.plug leaf).rootAddr = ctx.rootOf leaf.addr := ctx.plug_rootAddr leaf
          rw [← this, hplug]; exact hnodesO2
        obtain ⟨_, ⟨⟨rowL, hlL, _, hc0L, _, _, _, hi0L, hi1L, hi2L⟩, hitsL⟩⟩ :=
          (NPath.NodesStored_plug o2 ctx leaf).mp hnodesPlug
        obtain ⟨rowT, hlT, hparT, _⟩ := hitsL tgt (by rw [hleaf]; simp)
        -- Execute `.read rItem parentField reg5; .read reg5 child0Field reg19; ifEq reg19 rNull (true) ...`
        let reg3 := Function.update reg2 reg5 (.ptr leaf.addr)
        let reg4' := Function.update reg3 reg19 .nil
        have hr2_I : reg2 rItem = .ptr tgt.addr := by rw [hreg2_base rItem (by decide) (by decide) (by decide)]; exact hregItem
        have hstP : (Step.read rItem parentField reg5).exec ⟨reg2, o2 ∪ frame⟩ = some ⟨reg3, o2 ∪ frame⟩ := by
          have h := Step.exec_read rItem parentField reg5 (s := ⟨reg2, o2 ∪ frame⟩) hr2_I (lookup_union_owned hlT)
          rw [Store.put, hparT] at h; exact h
        have hstC0 : (Step.read reg5 child0Field reg19).exec ⟨reg3, o2 ∪ frame⟩ = some ⟨reg4', o2 ∪ frame⟩ := by
          have h := Step.exec_read reg5 child0Field reg19 (s := ⟨reg3, o2 ∪ frame⟩)
            (by dsimp only [reg3]; eval_upd) (lookup_union_owned hlL)
          rw [Store.put, hc0L] at h; exact h
        let rA1 := Function.update reg4' reg15 (optPtr (leaf.items[0]?.map Item.addr))
        let rA2 := Function.update rA1 reg16 (optPtr (leaf.items[1]?.map Item.addr))
        let rA := Function.update rA2 reg17 (optPtr (leaf.items[2]?.map Item.addr))
        have hread3 : (Step.seqList [.read reg5 item0Field reg15, .read reg5 item1Field reg16, .read reg5 item2Field reg17]).exec
            ⟨reg4', o2 ∪ frame⟩ = some ⟨rA, o2 ∪ frame⟩ :=
          readLeafItems_exec (by dsimp only [reg4', reg3]; eval_upd) hlL hi0L hi1L hi2L
        have hrA_base : ∀ r, r ≠ reg15 → r ≠ reg16 → r ≠ reg17 → r ≠ reg19 → r ≠ reg5 → rA r = reg2 r := by
          intro r h15 h16 h17 h19 h5
          dsimp only [rA, rA2, rA1, reg4', reg3]
          rw [Function.update_of_ne h17, Function.update_of_ne h16, Function.update_of_ne h15,
            Function.update_of_ne h19, Function.update_of_ne h5]
        have hrA_I : rA rItem = .ptr tgt.addr := by rw [hrA_base rItem (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hr2_I
        have hrA_4 : rA reg4 = .ptr newA := by rw [hrA_base reg4 (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only [reg2, reg1]; eval_upd
        have hrA_5 : rA reg5 = .ptr leaf.addr := by dsimp only [rA, rA2, rA1, reg4', reg3]; eval_upd
        have hrA_Null : rA rNull = .nil := by rw [hrA_base rNull (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only [reg2, reg1]; eval_upd
        have hrA_Root : rA rRoot = .ptr (ctx.rootOf leaf.addr) := by
          rw [hrA_base rRoot (by decide) (by decide) (by decide) (by decide) (by decide),
            hreg2_base rRoot (by decide) (by decide) (by decide), hregRoot, ← hrootEq, ← hplug, ctx.plug_rootAddr leaf]; rfl
        have hrA15 : rA reg15 = optPtr (leaf.items[0]?.map Item.addr) := by dsimp only [rA, rA2, rA1]; eval_upd
        have hrA16 : rA reg16 = optPtr (leaf.items[1]?.map Item.addr) := by dsimp only [rA, rA2, rA1]; eval_upd
        have hrA17 : rA reg17 = optPtr (leaf.items[2]?.map Item.addr) := by dsimp only [rA, rA2, rA1]; eval_upd
        have hitemsPlug : ctx.leftInOrder ++ ((lIts ++ [tgt]) ++ [newIt] ++ rIts) ++ ctx.rightInOrder = items' := by
          have htreeIn : (ctx.leftInOrder ++ lIts) ++ [tgt] ++ (rIts ++ ctx.rightInOrder) = preI ++ [tgt] ++ sufI := by
            rw [← hinOrder, ← hplug, ctx.plug_inOrder leaf, show leaf.inOrder = leaf.items from rfl, hleaf]
            simp [List.append_assoc]
          have hndIn : ((ctx.leftInOrder ++ lIts) ++ [tgt] ++ (rIts ++ ctx.rightInOrder)).Nodup := by
            have h1 : (tree.inOrder.map Item.addr).Nodup := (List.nodup_append.mp hndTree).1
            have h2 : tree.inOrder.Nodup := List.Nodup.of_map Item.addr h1
            rw [hinOrder, ← htreeIn] at h2; exact h2
          obtain ⟨hpreEq, hsufEq⟩ := nodup_append_mid_inj hndIn htreeIn
          simp [items', ← hpreEq, ← hsufEq, List.append_assoc]
        have hndLeafI : (leaf.items.map Item.addr).Nodup := by
          have hp := (ctx.ctxAddrs_plug_perm leaf).trans (leaf.allAddrs_leaf_perm.append_left ctx.ctxAddrs)
          exact (List.nodup_cons.mp (List.nodup_append.mp (hp.nodup_iff.mp hndPlug)).2.1).2
        have hfinish : ∀ regF,
            (Step.ifEq rItem reg15
              (Step.seqList [.copy reg17 reg18, .copy reg16 reg17, .copy reg4 reg16])
              (.ifEq rItem reg16
                (Step.seqList [.copy reg17 reg18, .copy reg4 reg17])
                (.copy reg4 reg18))).exec ⟨rA, o2 ∪ frame⟩ = some ⟨regF, o2 ∪ frame⟩ →
            regF rRoot = rA rRoot → regF rNull = rA rNull → regF reg4 = rA reg4 → regF reg5 = rA reg5 →
            regF reg15 = optPtr (((lIts ++ [tgt]) ++ [newIt] ++ rIts)[0]?.map Item.addr) →
            regF reg16 = optPtr (((lIts ++ [tgt]) ++ [newIt] ++ rIts)[1]?.map Item.addr) →
            regF reg17 = optPtr (((lIts ++ [tgt]) ++ [newIt] ++ rIts)[2]?.map Item.addr) →
            regF reg18 = optPtr (((lIts ++ [tgt]) ++ [newIt] ++ rIts)[3]?.map Item.addr) →
            ∃ (ctx0 : NPath 0 H) (leaf0 : NTree 0) (l0 r0 : List Item) (u : Store24),
              insertAfterPreStep.exec s = some u ∧ ctx0.plug leaf0 = tree ∧
              BottomInsertReady ctx0 leaf0 l0 r0 newIt items' o2 u frame := by
          intro regF hbr hFR hFN hF4 hF5 hF15 hF16 hF17 hF18
          refine ⟨ctx, leaf, lIts ++ [tgt], rIts, ⟨regF, o2 ∪ frame⟩, ?_, hplug, ?_⟩
          · apply hpreSeq
            refine Step.exec_seq hstP (Step.exec_seq hstC0 ?_)
            apply Step.exec_ifEq_true (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd)
            have hr := hread3
            simp only [Step.seqList, Step.exec, Option.bind_eq_some_iff] at hr ⊢
            rcases hr with ⟨u1, hu1, u2, hu2, hu3⟩
            exact ⟨u1, hu1, u2, hu2, ⟨rA, o2 ∪ frame⟩, hu3, hbr⟩
          · refine ⟨rfl, hd2, hFR.trans hrA_Root, hFN.trans hrA_Null, hF4.trans hrA_4, hF5.trans hrA_5,
              hF15, hF16, hF17, hF18, by simpa [List.append_assoc] using hleaf, hitemsPlug,
              hplug.symm ▸ hnewNotIn, hndPlug, hsorted', hplug.symm ▸ hkeysO2, hnodesPlug,
              hnewRowO2, hdllI'_eq, fun d hd => hplug.symm ▸ hdllNO2 d hd⟩
        cases lIts with
        | nil =>
            have hEq0 : rA rItem = rA reg15 := by rw [hrA_I, hrA15, hleaf]; simp [optPtr]
            let regF := Function.update (Function.update (Function.update rA reg18 (rA reg17)) reg17 (rA reg16)) reg16 (rA reg4)
            apply hfinish regF (Step.exec_ifEq_true hEq0 (by
              simp [Step.seqList, Step.exec, Store.put, regF,
                Function.update_of_ne (by decide : reg16 ≠ reg18),
                Function.update_of_ne (by decide : reg4 ≠ reg17), Function.update_of_ne (by decide : reg4 ≠ reg18)]))
            · dsimp only [regF]; eval_upd
            · dsimp only [regF]; eval_upd
            · dsimp only [regF]; eval_upd
            · dsimp only [regF]; eval_upd
            · dsimp only [regF]; eval_upd; rw [hrA15, hleaf]; simp [optPtr]
            · dsimp only [regF]; eval_upd; rw [hrA_4]; simp [optPtr, newIt]
            · dsimp only [regF]; eval_upd; rw [hrA16, hleaf]; simp
            · dsimp only [regF]; eval_upd; rw [hrA17, hleaf]; simp
        | cons x0 l1 =>
            have hne0 : rA rItem ≠ rA reg15 := by
              rw [hrA_I, hrA15, hleaf]; simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, optPtr]
              have hnd0 : (x0.addr :: (l1 ++ [tgt] ++ rIts).map Item.addr).Nodup := by
                rw [hleaf] at hndLeafI; simpa only [List.cons_append, List.map_cons] using hndLeafI
              exact fun eq => (List.nodup_cons.mp hnd0).1 (by rw [← Word.ptr.inj eq]; simp)
            cases l1 with
            | nil =>
                have hEq1 : rA rItem = rA reg16 := by rw [hrA_I, hrA16, hleaf]; simp [optPtr]
                let regF := Function.update (Function.update rA reg18 (rA reg17)) reg17 (rA reg4)
                apply hfinish regF (Step.exec_ifEq_false hne0 (Step.exec_ifEq_true hEq1 (by
                  simp [Step.seqList, Step.exec, Store.put, regF, Function.update_of_ne (by decide : reg4 ≠ reg18)])))
                · dsimp only [regF]; eval_upd
                · dsimp only [regF]; eval_upd
                · dsimp only [regF]; eval_upd
                · dsimp only [regF]; eval_upd
                · dsimp only [regF]; eval_upd; rw [hrA15, hleaf]; simp [optPtr]
                · dsimp only [regF]; eval_upd; rw [hrA16, hleaf]; simp [optPtr]
                · dsimp only [regF]; eval_upd; rw [hrA_4]; simp [optPtr, newIt]
                · dsimp only [regF]; eval_upd; rw [hrA17, hleaf]; simp
            | cons x1 l2 =>
                cases l2 with
                | cons _ _ => have := leaf.hhi; rw [hleaf] at this; simp at this; omega
                | nil =>
                    cases rIts with
                    | cons _ _ => have := leaf.hhi; rw [hleaf] at this; simp at this; omega
                    | nil =>
                        have hne1 : rA rItem ≠ rA reg16 := by
                          rw [hrA_I, hrA16, hleaf]; simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, optPtr]
                          have hnd0 : (x0.addr :: x1.addr :: [tgt.addr]).Nodup := by
                            rw [hleaf] at hndLeafI; simpa only [List.cons_append, List.nil_append, List.append_nil, List.map_cons, List.map_nil] using hndLeafI
                          have h2 := List.nodup_cons.mp (List.nodup_cons.mp hnd0).2
                          exact fun eq => h2.1 (by rw [← Word.ptr.inj eq]; simp)
                        let regF := Function.update rA reg18 (rA reg4)
                        apply hfinish regF (Step.exec_ifEq_false hne0 (Step.exec_ifEq_false hne1 (by
                          simp [Step.exec, Store.put, regF])))
                        · dsimp only [regF]; eval_upd
                        · dsimp only [regF]; eval_upd
                        · dsimp only [regF]; eval_upd
                        · dsimp only [regF]; eval_upd
                        · dsimp only [regF]; eval_upd; rw [hrA15, hleaf]; simp [optPtr]
                        · dsimp only [regF]; eval_upd; rw [hrA16, hleaf]; simp [optPtr]
                        · dsimp only [regF]; eval_upd; rw [hrA17, hleaf]; simp [optPtr]
                        · dsimp only [regF]; eval_upd; rw [hrA_4]; simp [optPtr, newIt]
    | .internal (d := d) ctx nd lIts rIts lCs cL cR rCs hplug hits hcs hl hr =>
        -- `tgt` is in internal node `nd`: target bottom node is leftmost bottom node of `cR`!
        let rL := cR.locateLeftmost
        let pL : NPath 0 d := rL.val.1
        let leaf : NTree 0 := rL.val.2
        have hpLPlug : pL.plug leaf = cR := rL.property.1
        have hpLLeft : pL.leftInOrder = [] := rL.property.2.1
        let ndStep : NPath d (d + 1) :=
          .up nd.addr (lIts ++ [tgt]) rIts (lCs ++ [cL]) rCs
            (by simp [hl]) hr
            (by have := nd.hlo; rw [hits] at this; simp at this ⊢; omega)
            (by have := nd.hhi; rw [hits] at this; simp at this ⊢; omega) .top
        have hndPlug : ndStep.plug cR = nd := by
          have hI : (lIts ++ [tgt]) ++ rIts = nd.items := by rw [hits]
          have hC : (lCs ++ [cL]) ++ [cR] ++ rCs = nd.children := by rw [hcs]; simp [List.append_assoc]
          change (⟨nd.addr, (lIts ++ [tgt]) ++ rIts, (lCs ++ [cL]) ++ [cR] ++ rCs, _, _, _⟩ : BranchNode _) = nd
          cases nd; simp only [BranchNode.mk.injEq] at hI hC ⊢; exact ⟨trivial, hI, hC⟩
        let fullCtx : NPath 0 H := pL.comp (ndStep.comp ctx)
        have hfullPlug : fullCtx.plug leaf = tree := by
          rw [NPath.comp_plug, NPath.comp_plug, hpLPlug, hndPlug, hplug]
        have hfullLeft : fullCtx.leftInOrder =
            ctx.leftInOrder ++ interleavePrefix (lCs.map NTree.inOrder) lIts ++ cL.inOrder ++ [tgt] := by
          simp only [fullCtx, NPath.comp_leftInOrder, hpLLeft, List.append_nil]
          simp only [ndStep, NPath.leftInOrder, List.nil_append, List.map_append, List.map_singleton]
          rw [interleavePrefix_append_one _ _ _ _ (by simp [hl])]
          simp [List.append_assoc]
        have htreeIn : (ctx.leftInOrder ++ interleavePrefix (lCs.map NTree.inOrder) lIts ++ cL.inOrder) ++
            [tgt] ++ (leaf.items ++ fullCtx.rightInOrder) = preI ++ [tgt] ++ sufI := by
          rw [← hinOrder, ← hfullPlug, fullCtx.plug_inOrder leaf, hfullLeft]
          simp [NTree.inOrder, List.append_assoc]
        have hndIn : ((ctx.leftInOrder ++ interleavePrefix (lCs.map NTree.inOrder) lIts ++ cL.inOrder) ++
            [tgt] ++ (leaf.items ++ fullCtx.rightInOrder)).Nodup := by
          have h2 : tree.inOrder.Nodup := List.Nodup.of_map Item.addr (List.nodup_append.mp hndTree).1
          rw [hinOrder, ← htreeIn] at h2; exact h2
        obtain ⟨hpreEq, hsufEq⟩ := nodup_append_mid_inj hndIn htreeIn
        have hitemsPlug : fullCtx.leftInOrder ++ ([] ++ [newIt] ++ leaf.items) ++ fullCtx.rightInOrder = items' := by
          rw [hfullLeft]; simp [items', ← hpreEq, ← hsufEq, List.append_assoc]
        -- Extract `firstIt = leaf.items[0]`, proving `sufI.head? = some firstIt`!
        cases hlf : leaf.items with
        | nil => exact absurd leaf.hlo (by simp [hlf])
        | cons firstIt rest =>
            have hsufHead : (sufI.map Item.addr).head? = some firstIt.addr := by
              rw [← hsufEq, hlf]; simp
            -- Extract `tgt.parent = nd.addr`, `nd.child0 ≠ nil`, `firstIt.parent = leaf.addr`
            have hnodesNd : (ctx.plug nd).NodesStored o2 (ctx.rootOf nd.rootAddr) := by
              have : (ctx.plug nd).rootAddr = ctx.rootOf nd.rootAddr := ctx.plug_rootAddr nd
              rw [← this, hplug]; exact hnodesO2
            obtain ⟨_, ⟨⟨rowNd, hlNd, _, hc0Nd, _⟩, hitsNd, _⟩⟩ := (NPath.NodesStored_plug o2 ctx nd).mp hnodesNd
            obtain ⟨rowT, hlT, hparT, _⟩ := hitsNd tgt (by rw [hits]; simp)
            have hc0NdNe : rowNd child0Field ≠ .nil := by
              have hneC : nd.children ≠ [] := by rw [hcs]; simp
              cases hch0 : nd.children with
              | nil => exact (hneC hch0).elim
              | cons ch0 _ => rw [hc0Nd, hch0]; simp [optPtr]
            have hnodesLeaf : (fullCtx.plug leaf).NodesStored o2 (fullCtx.rootOf leaf.addr) := by
              have : (fullCtx.plug leaf).rootAddr = fullCtx.rootOf leaf.addr := fullCtx.plug_rootAddr leaf
              rw [← this, hfullPlug]; exact hnodesO2
            obtain ⟨_, ⟨⟨rowL, hlL, _, _, _, _, _, hi0L, hi1L, hi2L⟩, hitsL⟩⟩ :=
              (NPath.NodesStored_plug o2 fullCtx leaf).mp hnodesLeaf
            obtain ⟨rowF, hlF, hparF, _⟩ := hitsL firstIt (by rw [hlf]; simp)
            -- Execute the `else` branch!
            let reg3 := Function.update reg2 reg5 (.ptr nd.addr)
            let reg4' := Function.update reg3 reg19 (rowNd child0Field)
            let reg5' := Function.update reg4' reg5 (.ptr leaf.addr)
            let rA1 := Function.update reg5' reg15 (optPtr (leaf.items[0]?.map Item.addr))
            let rA2 := Function.update rA1 reg16 (optPtr (leaf.items[1]?.map Item.addr))
            let rA := Function.update rA2 reg17 (optPtr (leaf.items[2]?.map Item.addr))
            let regF := Function.update (Function.update (Function.update (Function.update rA
              reg18 (rA reg17)) reg17 (rA reg16)) reg16 (rA reg15)) reg15 (rA reg4)
            have hr2_I : reg2 rItem = .ptr tgt.addr := by rw [hreg2_base rItem (by decide) (by decide) (by decide)]; exact hregItem
            have hr2_8 : reg2 reg8 = .ptr firstIt.addr := by dsimp only [reg2]; eval_upd; rw [hsufHead]; rfl
            have hstP : (Step.read rItem parentField reg5).exec ⟨reg2, o2 ∪ frame⟩ = some ⟨reg3, o2 ∪ frame⟩ := by
              have h := Step.exec_read rItem parentField reg5 (s := ⟨reg2, o2 ∪ frame⟩) hr2_I (lookup_union_owned hlT)
              rw [Store.put, hparT] at h; exact h
            have hstC0 : (Step.read reg5 child0Field reg19).exec ⟨reg3, o2 ∪ frame⟩ = some ⟨reg4', o2 ∪ frame⟩ := by
              have h := Step.exec_read reg5 child0Field reg19 (s := ⟨reg3, o2 ∪ frame⟩)
                (by dsimp only [reg3]; eval_upd) (lookup_union_owned hlNd)
              rw [Store.put] at h; exact h
            have hstL : (Step.read reg8 parentField reg5).exec ⟨reg4', o2 ∪ frame⟩ = some ⟨reg5', o2 ∪ frame⟩ := by
              have h := Step.exec_read reg8 parentField reg5 (s := ⟨reg4', o2 ∪ frame⟩)
                (by dsimp only [reg4', reg3]; eval_upd; exact hr2_8) (lookup_union_owned hlF)
              rw [Store.put, hparF] at h; exact h
            have hread3 : (Step.seqList [.read reg5 item0Field reg15, .read reg5 item1Field reg16, .read reg5 item2Field reg17]).exec
                ⟨reg5', o2 ∪ frame⟩ = some ⟨rA, o2 ∪ frame⟩ :=
              readLeafItems_exec (by dsimp only [reg5']; eval_upd) hlL hi0L hi1L hi2L
            have hbrExec : (Step.ifEq reg19 rNull
                (Step.seqList [
                  .read reg5 item0Field reg15, .read reg5 item1Field reg16, .read reg5 item2Field reg17,
                  .ifEq rItem reg15
                    (Step.seqList [.copy reg17 reg18, .copy reg16 reg17, .copy reg4 reg16])
                    (.ifEq rItem reg16 (Step.seqList [.copy reg17 reg18, .copy reg4 reg17]) (.copy reg4 reg18))])
                (Step.seqList [
                  .read reg8 parentField reg5,
                  .read reg5 item0Field reg15, .read reg5 item1Field reg16, .read reg5 item2Field reg17,
                  .copy reg17 reg18, .copy reg16 reg17, .copy reg15 reg16, .copy reg4 reg15])).exec ⟨reg4', o2 ∪ frame⟩ =
                some ⟨regF, o2 ∪ frame⟩ := by
              apply Step.exec_ifEq_false (by
                change reg4' reg19 ≠ reg4' rNull
                have hN : reg4' rNull = .nil := by dsimp only [reg4', reg3, reg2, reg1]; eval_upd
                have h19 : reg4' reg19 = rowNd child0Field := by dsimp only [reg4']; eval_upd
                rw [hN, h19]; exact hc0NdNe)
              refine Step.exec_seq hstL ?_
              have hr := hread3
              simp only [Step.seqList, Step.exec, Option.bind_eq_some_iff] at hr ⊢
              rcases hr with ⟨u1, hu1, u2, hu2, hu3⟩
              refine ⟨u1, hu1, u2, hu2, ⟨rA, o2 ∪ frame⟩, hu3, ?_⟩
              simp [Store.put, regF,
                Function.update_of_ne (by decide : reg16 ≠ reg18),
                Function.update_of_ne (by decide : reg15 ≠ reg17), Function.update_of_ne (by decide : reg15 ≠ reg18),
                Function.update_of_ne (by decide : reg4 ≠ reg16), Function.update_of_ne (by decide : reg4 ≠ reg17), Function.update_of_ne (by decide : reg4 ≠ reg18)]
            have hrA_4 : rA reg4 = .ptr newA := by dsimp only [rA, rA2, rA1, reg5', reg4', reg3, reg2, reg1]; eval_upd
            have hrA15 : rA reg15 = optPtr (leaf.items[0]?.map Item.addr) := by dsimp only [rA, rA2, rA1]; eval_upd
            have hrA16 : rA reg16 = optPtr (leaf.items[1]?.map Item.addr) := by dsimp only [rA, rA2, rA1]; eval_upd
            have hrA17 : rA reg17 = optPtr (leaf.items[2]?.map Item.addr) := by dsimp only [rA, rA2, rA1]; eval_upd
            refine ⟨fullCtx, leaf, [], leaf.items, ⟨regF, o2 ∪ frame⟩,
              hpreSeq _ _ (Step.exec_seq hstP (Step.exec_seq hstC0 hbrExec)), hfullPlug,
              ⟨rfl, hd2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp, hitemsPlug,
                hfullPlug.symm ▸ hnewNotIn, hfullPlug.symm ▸ hndTree, hsorted', hfullPlug.symm ▸ hkeysO2,
                hnodesLeaf, hnewRowO2, hdllI'_eq, fun d hd => hfullPlug.symm ▸ hdllNO2 d hd⟩⟩
            · dsimp only [regF, rA, rA2, rA1, reg5', reg4', reg3]; eval_upd
              rw [hreg2_base rRoot (by decide) (by decide) (by decide), hregRoot, ← hrootEq, ← hfullPlug, fullCtx.plug_rootAddr leaf]; rfl
            · dsimp only [regF, rA, rA2, rA1, reg5', reg4', reg3, reg2, reg1]; eval_upd
            · dsimp only [regF]; eval_upd; exact hrA_4
            · dsimp only [regF, rA, rA2, rA1, reg5']; eval_upd
            · dsimp only [regF]; eval_upd; rw [hrA_4]; simp [optPtr, newIt]
            · dsimp only [regF]; eval_upd; exact hrA15
            · dsimp only [regF]; eval_upd; exact hrA16
            · dsimp only [regF]; eval_upd; exact hrA17
  -- Phase 3: run `bottomCommitAndSplitRoutine` from `u`!
  obtain ⟨ctx0, leaf, lIts, rIts, u, hpreExec, hplug, hdy⟩ := hready
  have hpreRun := (insertAfterPreStep.sound rGuard hpreExec).1
  have hpreAllocs : insertAfterPreStep.allocs = 1 := rfl
  rw [hpreAllocs] at hpreRun
  obtain ⟨t, owned', root', phi', workTail, htailRun, hheap', hdisj', hrRoot', hrItem', hmod', hworkTail, _, hcardGe⟩ :=
    bottomCommitAndSplitRoutine_runs hdy
  have hfullRun := Routine.seq_runs rGuard hpreRun htailRun
  have hcard1 : o2.keys.card = owned.keys.card + 1 := by
    rw [hk2, hk1, Finset.card_insert_of_notMem (by rwa [Finmap.mem_keys])]
  have hsSz : s.size = owned.keys.card + frame.keys.card := by
    simp only [Store.size, hheap, rows_union_card hdisj]
  have htSz : t.size = owned'.keys.card + frame.keys.card := by
    simp only [Store.size, hheap', rows_union_card hdisj']
  have hszBound : t.size ≤ frame.keys.card + 2 * (preI.length + sufI.length + 2) := by
    have hle := hmod'.card_le
    simp only [items', List.length_append, List.length_cons, List.length_nil] at hle
    omega
  refine ⟨t, owned', root', newA, phi', insertAfterPreStep.cost + 1 + workTail,
    hfullRun.mono le_rfl (by omega), hheap', hdisj', hrRoot', hrItem', hnotO, hmod', ?_, hszBound⟩
  rw [hplug, ← hphiEq] at hworkTail
  simp only [C_pot_ins, C_ins_after]
  omega

/-- Framed `O(1)` amortized theorem for `insertBeforeRoutine`. -/
theorem insertBeforeRoutine_runs (s : Store24) (owned frame : Rows)
    (root : ℕ) (preI sufI : List Item) (tgt : Item) (phi : ℕ) (k : ℝ) (pay : Word)
    (hheap : s.heap = owned ∪ frame) (hdisj : owned.Disjoint frame)
    (hregRoot : s.reg rRoot = .ptr root) (hregItem : s.reg rItem = .ptr tgt.addr)
    (hregKey : s.reg rKey = .scalar k) (hregPay : s.reg rPay = pay)
    (hmod : Tree24Model root (preI ++ [tgt] ++ sufI) phi owned)
    (hprev : ∀ p, preI.getLast? = some p → p.key < k)
    (hlt : k < tgt.key) :
    ∃ t owned' root' newA phi' work,
      insertBeforeRoutine.Runs s t work (t.size + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      t.reg rRoot = .ptr root' ∧ t.reg rItem = .ptr newA ∧
      newA ∉ owned ∧
      Tree24Model root' (preI ++ [⟨newA, k, pay⟩, tgt] ++ sufI) phi' owned' ∧
      work + C_pot_ins * phi' ≤ C_pot_ins * phi + C_ins_before ∧
      t.size ≤ frame.keys.card + 2 * (preI.length + sufI.length + 2) := by
  obtain ⟨H, tree, hrootEq, hinOrder, hndTree, hsortedOld, hkeysOld, hnodesOld, hdllIOld, hdllNOld, hphiEq⟩ := hmod
  -- Phase 1: allocate & initialize `newA`, splice before `tgt.addr` in item DLL
  obtain ⟨halloc5, hnotO, hnotF, hd1, hk1, hc0N, hc1N, hc2N, hc3N, hloN, hhiN, hpayN⟩ :=
    allocInitItem_exec s owned frame k pay hheap hdisj hregKey hregPay
  let newA := (owned ∪ frame).keys.sup Nat.succ
  let newIt : Item := ⟨newA, k, pay⟩
  let items' := preI ++ [newIt, tgt] ++ sufI
  let reg1 := Function.update (Function.update s.reg rNull .nil) reg4 (.ptr newA)
  let rowNew : Record := Function.update (Function.update (Function.update (fun _ => .nil)
    lowField (.scalar k)) highField (.scalar k)) payloadField pay
  let o1 := owned.insert newA rowNew
  have hnewNotIn : newA ∉ tree.allAddrs := fun hm =>
    hnotO (Finmap.mem_keys.mp (hkeysOld ▸ List.mem_toFinset.mpr hm))
  have hdllI_o1 : DLLAt o1 (preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr) := by
    have hmap : tree.inOrder.map Item.addr = preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr := by
      rw [hinOrder]; simp
    have hnotI : newA ∉ preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr := fun hm =>
      hnewNotIn (List.mem_append_left _ (by rw [NTree.allItemAddrs, hmap]; exact hm))
    exact (hmap ▸ hdllIOld).congr_insert_fresh hnotI
  have hndI : (preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr).Nodup := by
    have hmap : tree.inOrder.map Item.addr = preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr := by
      rw [hinOrder]; simp
    rw [← hmap]; exact (List.nodup_append.mp hndTree).1
  have hnewNotI : newA ∉ preI.map Item.addr ++ [tgt.addr] ++ sufI.map Item.addr := fun hm =>
    hnewNotIn (List.mem_append_left _ (by rw [NTree.allItemAddrs, hinOrder]; simpa using hm))
  obtain ⟨o2, hdllSplice, hd2, hk2, hdllI', hag12, hlkUnch2⟩ :=
    dllSpliceBeforeStep_exec (rT := rItem) (rN := reg4) (rP := reg8) (by decide) (by decide)
      ⟨reg1, o1 ∪ frame⟩ o1 frame (preI.map Item.addr) (sufI.map Item.addr) tgt.addr newA
      rfl hd1
      (by dsimp only [reg1]; eval_upd; exact hregItem)
      (by dsimp only [reg1]; eval_upd)
      hdllI_o1 hndI (Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inl rfl))) hnewNotI
  let reg2 := Function.update reg1 reg8 (optPtr (if preI.map Item.addr = [] then some tgt.addr else (preI.map Item.addr).getLast?))
  have hreg2_base : ∀ r, r ≠ rNull → r ≠ reg4 → r ≠ reg8 → reg2 r = s.reg r := by
    intro r hN h4 h8; dsimp only [reg2, reg1]; rw [Function.update_of_ne h8, Function.update_of_ne h4, Function.update_of_ne hN]
  have hagO_o2 : ∀ a, a ≠ newA → AgreeStruct owned o2 a := fun a ha =>
    agreeStruct_trans (agreeStruct_insert_ne ha) (hag12 a)
  have hnodesO2 : tree.NodesStored o2 tree.rootAddr :=
    hnodesOld.congr (fun a ha => hagO_o2 a (fun eq => hnewNotIn (eq ▸ ha)))
  have hdllNO2 : ∀ d ≤ H, DLLAt o2 (tree.levelAt d) := by
    intro d hd
    refine (hdllNOld d hd).congr (fun a ha rx hrx => ?_)
    have haN : a ∈ tree.allNodeAddrs := (tree.mem_allNodeAddrs_iff a).mpr ⟨d, hd, ha⟩
    have hndSp := List.nodup_append.mp hndTree
    have hnotI : a ∉ tree.allItemAddrs := fun hm => hndSp.2.2 a hm a haN rfl
    have hneNew : a ≠ newA := fun eq => hnewNotIn (eq ▸ List.mem_append_right _ haN)
    have hneTgt : a ≠ tgt.addr := fun eq => hnotI (by rw [NTree.allItemAddrs, hinOrder, eq]; simp)
    refine ⟨rx, ?_, rfl, rfl⟩
    rw [hlkUnch2 a hneTgt hneNew (fun p ps heq => fun eq => hnotI (by
      rw [NTree.allItemAddrs, hinOrder]; simp only [List.map_append, List.mem_append]
      left; left; rw [heq, eq]; simp)),
      Finmap.lookup_insert_of_ne _ hneNew]
    exact hrx
  have hnewRowO2 : ∃ rowN2, o2.lookup newA = some rowN2 ∧
      rowN2 child0Field = .nil ∧ rowN2 child1Field = .nil ∧
      rowN2 child2Field = .nil ∧ rowN2 child3Field = .nil ∧
      rowN2 lowField = .scalar k ∧ rowN2 highField = .scalar k ∧ rowN2 payloadField = pay := by
    obtain ⟨rowN2, hlN2, hfN2⟩ := hag12 newA rowNew (Finmap.lookup_insert _)
    exact ⟨rowN2, hlN2,
      (hfN2 child0Field (by decide)).trans hc0N,
      (hfN2 child1Field (by decide)).trans hc1N,
      (hfN2 child2Field (by decide)).trans hc2N,
      (hfN2 child3Field (by decide)).trans hc3N,
      (hfN2 lowField (by decide)).trans hloN,
      (hfN2 highField (by decide)).trans hhiN,
      (hfN2 payloadField (by decide)).trans hpayN⟩
  have hsorted' : List.Pairwise (· < ·) (items'.map Item.key) :=
    pairwise_insertBefore hsortedOld hprev hlt
  have hdllI'_eq : DLLAt o2 (items'.map Item.addr) := by
    simpa [items', newIt, List.map_append] using hdllI'
  have hkeysO2 : o2.keys = insert newA tree.allAddrs.toFinset := by rw [hk2, hk1, hkeysOld]
  have hpreSeq : ∀ (tail : Step R 10) (u : Store24),
      tail.exec ⟨reg2, o2 ∪ frame⟩ = some u →
      (Step.seqList [.clear rNull, .alloc reg4,
        .write reg4 lowField rKey, .write reg4 highField rKey, .write reg4 payloadField rPay,
        dllSpliceBeforeStep rItem reg4 reg8, tail]).exec s = some u := by
    intro tail u htail
    have ha := halloc5
    simp only [Step.seqList, Step.exec, Option.bind_eq_some_iff] at ha ⊢
    rcases ha with ⟨s1, h1, s2, h2, s3, h3, s4, h4, h5⟩
    exact ⟨s1, h1, s2, h2, s3, h3, s4, h4, ⟨reg1, o1 ∪ frame⟩, h5, ⟨reg2, o2 ∪ frame⟩, hdllSplice, htail⟩
  -- Phase 2: locate `tgt` in `tree` to produce `BottomInsertReady`!
  have htgtMem : tgt ∈ tree.inOrder := by rw [hinOrder]; simp
  have hready : ∃ (ctx0 : NPath 0 H) (leaf : NTree 0) (lIts rIts : List Item) (u : Store24),
      insertBeforePreStep.exec s = some u ∧
      ctx0.plug leaf = tree ∧
      BottomInsertReady ctx0 leaf lIts rIts newIt items' o2 u frame := by
    match tree.locateItem tgt htgtMem with
    | .bottom ctx leaf lIts rIts hplug hleaf =>
        have hndPlug : (ctx.plug leaf).allAddrs.Nodup := hplug.symm ▸ hndTree
        have hnodesPlug : (ctx.plug leaf).NodesStored o2 (ctx.rootOf leaf.addr) := by
          have : (ctx.plug leaf).rootAddr = ctx.rootOf leaf.addr := ctx.plug_rootAddr leaf
          rw [← this, hplug]; exact hnodesO2
        obtain ⟨_, ⟨⟨rowL, hlL, _, hc0L, _, _, _, hi0L, hi1L, hi2L⟩, hitsL⟩⟩ :=
          (NPath.NodesStored_plug o2 ctx leaf).mp hnodesPlug
        obtain ⟨rowT, hlT, hparT, _⟩ := hitsL tgt (by rw [hleaf]; simp)
        let reg3 := Function.update reg2 reg5 (.ptr leaf.addr)
        let reg4' := Function.update reg3 reg19 .nil
        have hr2_I : reg2 rItem = .ptr tgt.addr := by rw [hreg2_base rItem (by decide) (by decide) (by decide)]; exact hregItem
        have hstP : (Step.read rItem parentField reg5).exec ⟨reg2, o2 ∪ frame⟩ = some ⟨reg3, o2 ∪ frame⟩ := by
          have h := Step.exec_read rItem parentField reg5 (s := ⟨reg2, o2 ∪ frame⟩) hr2_I (lookup_union_owned hlT)
          rw [Store.put, hparT] at h; exact h
        have hstC0 : (Step.read reg5 child0Field reg19).exec ⟨reg3, o2 ∪ frame⟩ = some ⟨reg4', o2 ∪ frame⟩ := by
          have h := Step.exec_read reg5 child0Field reg19 (s := ⟨reg3, o2 ∪ frame⟩)
            (by dsimp only [reg3]; eval_upd) (lookup_union_owned hlL)
          rw [Store.put, hc0L] at h; exact h
        let rA1 := Function.update reg4' reg15 (optPtr (leaf.items[0]?.map Item.addr))
        let rA2 := Function.update rA1 reg16 (optPtr (leaf.items[1]?.map Item.addr))
        let rA := Function.update rA2 reg17 (optPtr (leaf.items[2]?.map Item.addr))
        have hread3 : (Step.seqList [.read reg5 item0Field reg15, .read reg5 item1Field reg16, .read reg5 item2Field reg17]).exec
            ⟨reg4', o2 ∪ frame⟩ = some ⟨rA, o2 ∪ frame⟩ :=
          readLeafItems_exec (by dsimp only [reg4', reg3]; eval_upd) hlL hi0L hi1L hi2L
        have hrA_base : ∀ r, r ≠ reg15 → r ≠ reg16 → r ≠ reg17 → r ≠ reg19 → r ≠ reg5 → rA r = reg2 r := by
          intro r h15 h16 h17 h19 h5
          dsimp only [rA, rA2, rA1, reg4', reg3]
          rw [Function.update_of_ne h17, Function.update_of_ne h16, Function.update_of_ne h15,
            Function.update_of_ne h19, Function.update_of_ne h5]
        have hrA_I : rA rItem = .ptr tgt.addr := by rw [hrA_base rItem (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hr2_I
        have hrA_4 : rA reg4 = .ptr newA := by rw [hrA_base reg4 (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only [reg2, reg1]; eval_upd
        have hrA_5 : rA reg5 = .ptr leaf.addr := by dsimp only [rA, rA2, rA1, reg4', reg3]; eval_upd
        have hrA_Null : rA rNull = .nil := by rw [hrA_base rNull (by decide) (by decide) (by decide) (by decide) (by decide)]; dsimp only [reg2, reg1]; eval_upd
        have hrA_Root : rA rRoot = .ptr (ctx.rootOf leaf.addr) := by
          rw [hrA_base rRoot (by decide) (by decide) (by decide) (by decide) (by decide),
            hreg2_base rRoot (by decide) (by decide) (by decide), hregRoot, ← hrootEq, ← hplug, ctx.plug_rootAddr leaf]; rfl
        have hrA15 : rA reg15 = optPtr (leaf.items[0]?.map Item.addr) := by dsimp only [rA, rA2, rA1]; eval_upd
        have hrA16 : rA reg16 = optPtr (leaf.items[1]?.map Item.addr) := by dsimp only [rA, rA2, rA1]; eval_upd
        have hrA17 : rA reg17 = optPtr (leaf.items[2]?.map Item.addr) := by dsimp only [rA, rA2, rA1]; eval_upd
        have hitemsPlug : ctx.leftInOrder ++ (lIts ++ [newIt] ++ (tgt :: rIts)) ++ ctx.rightInOrder = items' := by
          have htreeIn : (ctx.leftInOrder ++ lIts) ++ [tgt] ++ (rIts ++ ctx.rightInOrder) = preI ++ [tgt] ++ sufI := by
            rw [← hinOrder, ← hplug, ctx.plug_inOrder leaf, show leaf.inOrder = leaf.items from rfl, hleaf]
            simp [List.append_assoc]
          have hndIn : ((ctx.leftInOrder ++ lIts) ++ [tgt] ++ (rIts ++ ctx.rightInOrder)).Nodup := by
            have h2 : tree.inOrder.Nodup := List.Nodup.of_map Item.addr (List.nodup_append.mp hndTree).1
            rw [hinOrder, ← htreeIn] at h2; exact h2
          obtain ⟨hpreEq, hsufEq⟩ := nodup_append_mid_inj hndIn htreeIn
          simp [items', ← hpreEq, ← hsufEq, List.append_assoc]
        have hndLeafI : (leaf.items.map Item.addr).Nodup := by
          have hp := (ctx.ctxAddrs_plug_perm leaf).trans (leaf.allAddrs_leaf_perm.append_left ctx.ctxAddrs)
          exact (List.nodup_cons.mp (List.nodup_append.mp (hp.nodup_iff.mp hndPlug)).2.1).2
        have hfinish : ∀ regF,
            (Step.ifEq rItem reg15
              (Step.seqList [.copy reg17 reg18, .copy reg16 reg17, .copy reg15 reg16, .copy reg4 reg15])
              (.ifEq rItem reg16
                (Step.seqList [.copy reg17 reg18, .copy reg16 reg17, .copy reg4 reg16])
                (Step.seqList [.copy reg17 reg18, .copy reg4 reg17]))).exec ⟨rA, o2 ∪ frame⟩ = some ⟨regF, o2 ∪ frame⟩ →
            regF rRoot = rA rRoot → regF rNull = rA rNull → regF reg4 = rA reg4 → regF reg5 = rA reg5 →
            regF reg15 = optPtr ((lIts ++ [newIt] ++ (tgt :: rIts))[0]?.map Item.addr) →
            regF reg16 = optPtr ((lIts ++ [newIt] ++ (tgt :: rIts))[1]?.map Item.addr) →
            regF reg17 = optPtr ((lIts ++ [newIt] ++ (tgt :: rIts))[2]?.map Item.addr) →
            regF reg18 = optPtr ((lIts ++ [newIt] ++ (tgt :: rIts))[3]?.map Item.addr) →
            ∃ (ctx0 : NPath 0 H) (leaf0 : NTree 0) (l0 r0 : List Item) (u : Store24),
              insertBeforePreStep.exec s = some u ∧ ctx0.plug leaf0 = tree ∧
              BottomInsertReady ctx0 leaf0 l0 r0 newIt items' o2 u frame := by
          intro regF hbr hFR hFN hF4 hF5 hF15 hF16 hF17 hF18
          refine ⟨ctx, leaf, lIts, tgt :: rIts, ⟨regF, o2 ∪ frame⟩, ?_, hplug, ?_⟩
          · apply hpreSeq
            refine Step.exec_seq hstP (Step.exec_seq hstC0 ?_)
            apply Step.exec_ifEq_true (by dsimp only [reg4', reg3, reg2, reg1]; eval_upd)
            have hr := hread3
            simp only [Step.seqList, Step.exec, Option.bind_eq_some_iff] at hr ⊢
            rcases hr with ⟨u1, hu1, u2, hu2, hu3⟩
            exact ⟨u1, hu1, u2, hu2, ⟨rA, o2 ∪ frame⟩, hu3, hbr⟩
          · refine ⟨rfl, hd2, hFR.trans hrA_Root, hFN.trans hrA_Null, hF4.trans hrA_4, hF5.trans hrA_5,
              hF15, hF16, hF17, hF18, by simpa [List.append_assoc] using hleaf, hitemsPlug,
              hplug.symm ▸ hnewNotIn, hndPlug, hsorted', hplug.symm ▸ hkeysO2, hnodesPlug,
              hnewRowO2, hdllI'_eq, fun d hd => hplug.symm ▸ hdllNO2 d hd⟩
        cases lIts with
        | nil =>
            have hEq0 : rA rItem = rA reg15 := by rw [hrA_I, hrA15, hleaf]; simp [optPtr]
            let regF := Function.update (Function.update (Function.update (Function.update rA
              reg18 (rA reg17)) reg17 (rA reg16)) reg16 (rA reg15)) reg15 (rA reg4)
            apply hfinish regF (Step.exec_ifEq_true hEq0 (by
              simp [Step.seqList, Step.exec, Store.put, regF,
                Function.update_of_ne (by decide : reg16 ≠ reg18),
                Function.update_of_ne (by decide : reg15 ≠ reg17), Function.update_of_ne (by decide : reg15 ≠ reg18),
                Function.update_of_ne (by decide : reg4 ≠ reg16), Function.update_of_ne (by decide : reg4 ≠ reg17), Function.update_of_ne (by decide : reg4 ≠ reg18)]))
            · dsimp only [regF]; eval_upd
            · dsimp only [regF]; eval_upd
            · dsimp only [regF]; eval_upd
            · dsimp only [regF]; eval_upd
            · dsimp only [regF]; eval_upd; rw [hrA_4]; simp [optPtr, newIt]
            · dsimp only [regF]; eval_upd; rw [hrA15, hleaf]; simp [optPtr]
            · dsimp only [regF]; eval_upd; rw [hrA16, hleaf]; simp
            · dsimp only [regF]; eval_upd; rw [hrA17, hleaf]; simp
        | cons x0 l1 =>
            have hne0 : rA rItem ≠ rA reg15 := by
              rw [hrA_I, hrA15, hleaf]; simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, optPtr]
              have hnd0 : (x0.addr :: (l1 ++ [tgt] ++ rIts).map Item.addr).Nodup := by
                rw [hleaf] at hndLeafI; simpa only [List.cons_append, List.map_cons] using hndLeafI
              exact fun eq => (List.nodup_cons.mp hnd0).1 (by rw [← Word.ptr.inj eq]; simp)
            cases l1 with
            | nil =>
                have hEq1 : rA rItem = rA reg16 := by rw [hrA_I, hrA16, hleaf]; simp [optPtr]
                let regF := Function.update (Function.update (Function.update rA
                  reg18 (rA reg17)) reg17 (rA reg16)) reg16 (rA reg4)
                apply hfinish regF (Step.exec_ifEq_false hne0 (Step.exec_ifEq_true hEq1 (by
                  simp [Step.seqList, Step.exec, Store.put, regF,
                    Function.update_of_ne (by decide : reg16 ≠ reg18),
                    Function.update_of_ne (by decide : reg4 ≠ reg17), Function.update_of_ne (by decide : reg4 ≠ reg18)])))
                · dsimp only [regF]; eval_upd
                · dsimp only [regF]; eval_upd
                · dsimp only [regF]; eval_upd
                · dsimp only [regF]; eval_upd
                · dsimp only [regF]; eval_upd; rw [hrA15, hleaf]; simp [optPtr]
                · dsimp only [regF]; eval_upd; rw [hrA_4]; simp [optPtr, newIt]
                · dsimp only [regF]; eval_upd; rw [hrA16, hleaf]; simp [optPtr]
                · dsimp only [regF]; eval_upd; rw [hrA17, hleaf]; simp
            | cons x1 l2 =>
                cases l2 with
                | cons _ _ => have := leaf.hhi; rw [hleaf] at this; simp at this; omega
                | nil =>
                    cases rIts with
                    | cons _ _ => have := leaf.hhi; rw [hleaf] at this; simp at this; omega
                    | nil =>
                        have hne1 : rA rItem ≠ rA reg16 := by
                          rw [hrA_I, hrA16, hleaf]; simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, optPtr]
                          have hnd0 : (x0.addr :: x1.addr :: [tgt.addr]).Nodup := by
                            rw [hleaf] at hndLeafI; simpa only [List.cons_append, List.nil_append, List.append_nil, List.map_cons, List.map_nil] using hndLeafI
                          have h2 := List.nodup_cons.mp (List.nodup_cons.mp hnd0).2
                          exact fun eq => h2.1 (by rw [← Word.ptr.inj eq]; simp)
                        let regF := Function.update (Function.update rA reg18 (rA reg17)) reg17 (rA reg4)
                        apply hfinish regF (Step.exec_ifEq_false hne0 (Step.exec_ifEq_false hne1 (by
                          simp [Step.seqList, Step.exec, Store.put, regF,
                            Function.update_of_ne (by decide : reg4 ≠ reg18)])))
                        · dsimp only [regF]; eval_upd
                        · dsimp only [regF]; eval_upd
                        · dsimp only [regF]; eval_upd
                        · dsimp only [regF]; eval_upd
                        · dsimp only [regF]; eval_upd; rw [hrA15, hleaf]; simp [optPtr]
                        · dsimp only [regF]; eval_upd; rw [hrA16, hleaf]; simp [optPtr]
                        · dsimp only [regF]; eval_upd; rw [hrA_4]; simp [optPtr, newIt]
                        · dsimp only [regF]; eval_upd; rw [hrA17, hleaf]; simp [optPtr]
    | .internal (d := d) ctx nd lIts rIts lCs cL cR rCs hplug hits hcs hl hr =>
        -- `tgt` is in internal node `nd`: target bottom node is rightmost bottom node of `cL`!
        let rR := cL.locateRightmost
        let pR : NPath 0 d := rR.val.1
        let leaf : NTree 0 := rR.val.2
        have hpRPlug : pR.plug leaf = cL := rR.property.1
        have hpRRight : pR.rightInOrder = [] := rR.property.2.1
        let ndStep : NPath d (d + 1) :=
          .up nd.addr lIts (tgt :: rIts) lCs (cR :: rCs)
            hl (by simp [hr])
            (by have := nd.hlo; rw [hits] at this; simp at this ⊢; omega)
            (by have := nd.hhi; rw [hits] at this; simp at this ⊢; omega) .top
        have hndPlug : ndStep.plug cL = nd := by
          have hI : lIts ++ (tgt :: rIts) = nd.items := by rw [hits]; simp [List.append_assoc]
          have hC : lCs ++ [cL] ++ (cR :: rCs) = nd.children := by rw [hcs]; simp [List.append_assoc]
          change (⟨nd.addr, lIts ++ (tgt :: rIts), lCs ++ [cL] ++ (cR :: rCs), _, _, _⟩ : BranchNode _) = nd
          cases nd; simp only [BranchNode.mk.injEq] at hI hC ⊢; exact ⟨trivial, hI, hC⟩
        let fullCtx : NPath 0 H := pR.comp (ndStep.comp ctx)
        have hfullPlug : fullCtx.plug leaf = tree := by
          rw [NPath.comp_plug, NPath.comp_plug, hpRPlug, hndPlug, hplug]
        have hfullRight : fullCtx.rightInOrder =
            [tgt] ++ cR.inOrder ++ interleaveSuffix rIts (rCs.map NTree.inOrder) ++ ctx.rightInOrder := by
          simp only [fullCtx, NPath.comp_rightInOrder, hpRRight, List.nil_append, ndStep,
            NPath.rightInOrder, List.append_nil, List.map_cons, interleaveSuffix, List.append_assoc, List.cons_append]
        have htreeIn : (fullCtx.leftInOrder ++ leaf.items) ++ [tgt] ++
            (cR.inOrder ++ interleaveSuffix rIts (rCs.map NTree.inOrder) ++ ctx.rightInOrder) = preI ++ [tgt] ++ sufI := by
          rw [← hinOrder, ← hfullPlug, fullCtx.plug_inOrder leaf, hfullRight]
          simp [NTree.inOrder, List.append_assoc]
        have hndIn : ((fullCtx.leftInOrder ++ leaf.items) ++ [tgt] ++
            (cR.inOrder ++ interleaveSuffix rIts (rCs.map NTree.inOrder) ++ ctx.rightInOrder)).Nodup := by
          have h2 : tree.inOrder.Nodup := List.Nodup.of_map Item.addr (List.nodup_append.mp hndTree).1
          rw [hinOrder, ← htreeIn] at h2; exact h2
        obtain ⟨hpreEq, hsufEq⟩ := nodup_append_mid_inj hndIn htreeIn
        have hitemsPlug : fullCtx.leftInOrder ++ (leaf.items ++ [newIt] ++ []) ++ fullCtx.rightInOrder = items' := by
          rw [hfullRight]; simp [items', ← hpreEq, ← hsufEq, List.append_assoc]
        -- Extract `lastIt = leaf.items.getLast`, proving `preI ≠ []` and `(preI.map addr).getLast? = some lastIt.addr`!
        have hleafNe : leaf.items ≠ [] := by intro h; have := leaf.hlo; simp [h] at this
        let lastIt := leaf.items.getLast hleafNe
        have hpreMapNe : preI.map Item.addr ≠ [] := by
          rw [← hpreEq]; intro h; simp at h; exact hleafNe h.2
        have hpreLast : (preI.map Item.addr).getLast? = some lastIt.addr := by
          rw [← hpreEq, List.map_append, List.getLast?_append_of_ne_nil _ (by simp [hleafNe]),
            List.getLast?_map, List.getLast?_eq_getLast_of_ne_nil hleafNe]; rfl
        have hnodesNd : (ctx.plug nd).NodesStored o2 (ctx.rootOf nd.rootAddr) := by
          have : (ctx.plug nd).rootAddr = ctx.rootOf nd.rootAddr := ctx.plug_rootAddr nd
          rw [← this, hplug]; exact hnodesO2
        obtain ⟨_, ⟨⟨rowNd, hlNd, _, hc0Nd, _⟩, hitsNd, _⟩⟩ := (NPath.NodesStored_plug o2 ctx nd).mp hnodesNd
        obtain ⟨rowT, hlT, hparT, _⟩ := hitsNd tgt (by rw [hits]; simp)
        have hc0NdNe : rowNd child0Field ≠ .nil := by
          have hneC : nd.children ≠ [] := by rw [hcs]; simp
          cases hch0 : nd.children with
          | nil => exact (hneC hch0).elim
          | cons ch0 _ => rw [hc0Nd, hch0]; simp [optPtr]
        have hnodesLeaf : (fullCtx.plug leaf).NodesStored o2 (fullCtx.rootOf leaf.addr) := by
          have : (fullCtx.plug leaf).rootAddr = fullCtx.rootOf leaf.addr := fullCtx.plug_rootAddr leaf
          rw [← this, hfullPlug]; exact hnodesO2
        obtain ⟨_, ⟨⟨rowL, hlL, _, _, _, _, _, hi0L, hi1L, hi2L⟩, hitsL⟩⟩ :=
          (NPath.NodesStored_plug o2 fullCtx leaf).mp hnodesLeaf
        obtain ⟨rowLast, hlLast, hparLast, _⟩ := hitsL lastIt (List.getLast_mem hleafNe)
        let reg3 := Function.update reg2 reg5 (.ptr nd.addr)
        let reg4' := Function.update reg3 reg19 (rowNd child0Field)
        let reg5' := Function.update reg4' reg5 (.ptr leaf.addr)
        let rA1 := Function.update reg5' reg15 (optPtr (leaf.items[0]?.map Item.addr))
        let rA2 := Function.update rA1 reg16 (optPtr (leaf.items[1]?.map Item.addr))
        let rA := Function.update rA2 reg17 (optPtr (leaf.items[2]?.map Item.addr))
        have hr2_I : reg2 rItem = .ptr tgt.addr := by rw [hreg2_base rItem (by decide) (by decide) (by decide)]; exact hregItem
        have hr2_8 : reg2 reg8 = .ptr lastIt.addr := by
          dsimp only [reg2]; eval_upd; simp only [hpreMapNe, ↓reduceIte, hpreLast, optPtr]
        have hstP : (Step.read rItem parentField reg5).exec ⟨reg2, o2 ∪ frame⟩ = some ⟨reg3, o2 ∪ frame⟩ := by
          have h := Step.exec_read rItem parentField reg5 (s := ⟨reg2, o2 ∪ frame⟩) hr2_I (lookup_union_owned hlT)
          rw [Store.put, hparT] at h; exact h
        have hstC0 : (Step.read reg5 child0Field reg19).exec ⟨reg3, o2 ∪ frame⟩ = some ⟨reg4', o2 ∪ frame⟩ := by
          have h := Step.exec_read reg5 child0Field reg19 (s := ⟨reg3, o2 ∪ frame⟩)
            (by dsimp only [reg3]; eval_upd) (lookup_union_owned hlNd)
          rw [Store.put] at h; exact h
        have hstL : (Step.read reg8 parentField reg5).exec ⟨reg4', o2 ∪ frame⟩ = some ⟨reg5', o2 ∪ frame⟩ := by
          have h := Step.exec_read reg8 parentField reg5 (s := ⟨reg4', o2 ∪ frame⟩)
            (by dsimp only [reg4', reg3]; eval_upd; exact hr2_8) (lookup_union_owned hlLast)
          rw [Store.put, hparLast] at h; exact h
        have hread3 : (Step.seqList [.read reg5 item0Field reg15, .read reg5 item1Field reg16, .read reg5 item2Field reg17]).exec
            ⟨reg5', o2 ∪ frame⟩ = some ⟨rA, o2 ∪ frame⟩ :=
          readLeafItems_exec (by dsimp only [reg5']; eval_upd) hlL hi0L hi1L hi2L
        have hrA_Root : rA rRoot = .ptr (fullCtx.rootOf leaf.addr) := by
          dsimp only [rA, rA2, rA1, reg5', reg4', reg3]; eval_upd
          rw [hreg2_base rRoot (by decide) (by decide) (by decide), hregRoot, ← hrootEq, ← hfullPlug, fullCtx.plug_rootAddr leaf]; rfl
        have hrA_Null : rA rNull = .nil := by dsimp only [rA, rA2, rA1, reg5', reg4', reg3, reg2, reg1]; eval_upd
        have hrA_4 : rA reg4 = .ptr newA := by dsimp only [rA, rA2, rA1, reg5', reg4', reg3, reg2, reg1]; eval_upd
        have hrA_5 : rA reg5 = .ptr leaf.addr := by dsimp only [rA, rA2, rA1, reg5']; eval_upd
        have hrA15 : rA reg15 = optPtr (leaf.items[0]?.map Item.addr) := by dsimp only [rA, rA2, rA1]; eval_upd
        have hrA16 : rA reg16 = optPtr (leaf.items[1]?.map Item.addr) := by dsimp only [rA, rA2, rA1]; eval_upd
        have hrA17 : rA reg17 = optPtr (leaf.items[2]?.map Item.addr) := by dsimp only [rA, rA2, rA1]; eval_upd
        have hfinishInt : ∀ regF,
            (Step.ifEq reg16 rNull
              (Step.seqList [.copy reg4 reg16, .clear reg18])
              (.ifEq reg17 rNull
                (Step.seqList [.copy reg4 reg17, .clear reg18])
                (.copy reg4 reg18))).exec ⟨rA, o2 ∪ frame⟩ = some ⟨regF, o2 ∪ frame⟩ →
            regF rRoot = rA rRoot → regF rNull = rA rNull → regF reg4 = rA reg4 → regF reg5 = rA reg5 →
            regF reg15 = optPtr ((leaf.items ++ [newIt] ++ [])[0]?.map Item.addr) →
            regF reg16 = optPtr ((leaf.items ++ [newIt] ++ [])[1]?.map Item.addr) →
            regF reg17 = optPtr ((leaf.items ++ [newIt] ++ [])[2]?.map Item.addr) →
            regF reg18 = optPtr ((leaf.items ++ [newIt] ++ [])[3]?.map Item.addr) →
            ∃ (ctx0 : NPath 0 H) (leaf0 : NTree 0) (l0 r0 : List Item) (u : Store24),
              insertBeforePreStep.exec s = some u ∧ ctx0.plug leaf0 = tree ∧
              BottomInsertReady ctx0 leaf0 l0 r0 newIt items' o2 u frame := by
          intro regF hbr hFR hFN hF4 hF5 hF15 hF16 hF17 hF18
          refine ⟨fullCtx, leaf, leaf.items, [], ⟨regF, o2 ∪ frame⟩, ?_, hfullPlug, ?_⟩
          · apply hpreSeq
            refine Step.exec_seq hstP (Step.exec_seq hstC0 ?_)
            apply Step.exec_ifEq_false (by
              change reg4' reg19 ≠ reg4' rNull
              have hN : reg4' rNull = .nil := by dsimp only [reg4', reg3, reg2, reg1]; eval_upd
              have h19 : reg4' reg19 = rowNd child0Field := by dsimp only [reg4']; eval_upd
              rw [hN, h19]; exact hc0NdNe)
            refine Step.exec_seq hstL ?_
            have hr := hread3
            simp only [Step.seqList, Step.exec, Option.bind_eq_some_iff] at hr ⊢
            rcases hr with ⟨u1, hu1, u2, hu2, hu3⟩
            exact ⟨u1, hu1, u2, hu2, ⟨rA, o2 ∪ frame⟩, hu3, hbr⟩
          · refine ⟨rfl, hd2, hFR.trans hrA_Root, hFN.trans hrA_Null, hF4.trans hrA_4, hF5.trans hrA_5,
              hF15, hF16, hF17, hF18, by simp, hitemsPlug,
              hfullPlug.symm ▸ hnewNotIn, hfullPlug.symm ▸ hndTree, hsorted', hfullPlug.symm ▸ hkeysO2,
              hnodesLeaf, hnewRowO2, hdllI'_eq, fun d hd => hfullPlug.symm ▸ hdllNO2 d hd⟩
        cases hlf : leaf.items with
        | nil => exact (hleafNe hlf).elim
        | cons x0 rest1 =>
            cases rest1 with
            | nil =>
                have h16Nil : rA reg16 = rA rNull := by rw [hrA16, hrA_Null, hlf]; rfl
                let regF := Function.update (Function.update rA reg16 (rA reg4)) reg18 .nil
                apply hfinishInt regF (Step.exec_ifEq_true h16Nil (by simp [Step.seqList, Step.exec, Store.put, regF]))
                · dsimp only [regF]; eval_upd
                · dsimp only [regF]; eval_upd
                · dsimp only [regF]; eval_upd
                · dsimp only [regF]; eval_upd
                · dsimp only [regF]; eval_upd; rw [hrA15, hlf]; simp [optPtr]
                · dsimp only [regF]; eval_upd; rw [hrA_4, hlf]; simp [optPtr, newIt]
                · dsimp only [regF]; eval_upd; rw [hrA17, hlf]; simp [optPtr]
                · dsimp only [regF]; eval_upd; simp [hlf, optPtr]
            | cons x1 rest2 =>
                have h16Ne : rA reg16 ≠ rA rNull := by rw [hrA16, hrA_Null, hlf]; simp [optPtr]
                cases rest2 with
                | nil =>
                    have h17Nil : rA reg17 = rA rNull := by rw [hrA17, hrA_Null, hlf]; rfl
                    let regF := Function.update (Function.update rA reg17 (rA reg4)) reg18 .nil
                    apply hfinishInt regF (Step.exec_ifEq_false h16Ne (Step.exec_ifEq_true h17Nil (by
                      simp [Step.seqList, Step.exec, Store.put, regF])))
                    · dsimp only [regF]; eval_upd
                    · dsimp only [regF]; eval_upd
                    · dsimp only [regF]; eval_upd
                    · dsimp only [regF]; eval_upd
                    · dsimp only [regF]; eval_upd; rw [hrA15, hlf]; simp [optPtr]
                    · dsimp only [regF]; eval_upd; rw [hrA16, hlf]; simp [optPtr]
                    · dsimp only [regF]; eval_upd; rw [hrA_4, hlf]; simp [optPtr, newIt]
                    · dsimp only [regF]; eval_upd; simp [hlf, optPtr]
                | cons x2 rest3 =>
                    cases rest3 with
                    | cons _ _ => have := leaf.hhi; rw [hlf] at this; simp at this; omega
                    | nil =>
                        have h17Ne : rA reg17 ≠ rA rNull := by rw [hrA17, hrA_Null, hlf]; simp [optPtr]
                        let regF := Function.update rA reg18 (rA reg4)
                        apply hfinishInt regF (Step.exec_ifEq_false h16Ne (Step.exec_ifEq_false h17Ne (by
                          simp [Step.exec, Store.put, regF])))
                        · dsimp only [regF]; eval_upd
                        · dsimp only [regF]; eval_upd
                        · dsimp only [regF]; eval_upd
                        · dsimp only [regF]; eval_upd
                        · dsimp only [regF]; eval_upd; rw [hrA15, hlf]; simp [optPtr]
                        · dsimp only [regF]; eval_upd; rw [hrA16, hlf]; simp [optPtr]
                        · dsimp only [regF]; eval_upd; rw [hrA17, hlf]; simp [optPtr]
                        · dsimp only [regF]; eval_upd; rw [hrA_4, hlf]; simp [optPtr, newIt]
  -- Phase 3: run `bottomCommitAndSplitRoutine` from `u`!
  obtain ⟨ctx0, leaf, lIts, rIts, u, hpreExec, hplug, hdy⟩ := hready
  have hpreRun := (insertBeforePreStep.sound rGuard hpreExec).1
  have hpreAllocs : insertBeforePreStep.allocs = 1 := rfl
  rw [hpreAllocs] at hpreRun
  obtain ⟨t, owned', root', phi', workTail, htailRun, hheap', hdisj', hrRoot', hrItem', hmod', hworkTail, _, hcardGe⟩ :=
    bottomCommitAndSplitRoutine_runs hdy
  have hfullRun := Routine.seq_runs rGuard hpreRun htailRun
  have hcard1 : o2.keys.card = owned.keys.card + 1 := by
    rw [hk2, hk1, Finset.card_insert_of_notMem (by rwa [Finmap.mem_keys])]
  have hsSz : s.size = owned.keys.card + frame.keys.card := by
    simp only [Store.size, hheap, rows_union_card hdisj]
  have htSz : t.size = owned'.keys.card + frame.keys.card := by
    simp only [Store.size, hheap', rows_union_card hdisj']
  have hszBound : t.size ≤ frame.keys.card + 2 * (preI.length + sufI.length + 2) := by
    have hle := hmod'.card_le
    simp only [items', List.length_append, List.length_cons, List.length_nil] at hle
    omega
  refine ⟨t, owned', root', newA, phi', insertBeforePreStep.cost + 1 + workTail,
    hfullRun.mono le_rfl (by omega), hheap', hdisj', hrRoot', hrItem', hnotO, hmod', ?_, hszBound⟩
  rw [hplug, ← hphiEq] at hworkTail
  simp only [C_pot_ins, C_ins_before]
  omega


end DCH.Unified.Merger.FingerTree24Mut
