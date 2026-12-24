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

theorem openRoot_exec {H : ℕ} {fL fR : NTree H} {mid : Item}
    {items : List Item} {owned frame : Rows} {s : Store24}
    (inv : OpenInv border NPath.top fL fR mid items owned s frame) :
    ∃ t owned' root',
      rootSplitStep.exec s = some t ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      t.reg rRoot = .ptr root' ∧ t.reg reg6 = .nil ∧ t.reg rNull = .nil ∧
      t.reg reg4 = s.reg reg4 ∧
      OpenTree border H root' items (splitCredit NPath.top fL fR + 1) owned' ∧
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
  have hdllStep : ∀ {i} L, newA ∉ L → border.links i owned L → border.links i o4 L := by
    intro i L hnotL hd
    exact (((hd.fresh hnotL).parent hrowL1).parent hrowR2).parent hrowM3
  have hdllI : border.links none o4 (newT.inOrder.map Item.addr) := by
    rw [hnewInOrder]
    apply hdllStep _ (fun hm => hnotIn (by rw [← inv.hitems] at hm; exact List.mem_append_left _ hm)) inv.hdllI
  have hdllN : ∀ d ≤ H + 1, border.links (some d) o4 (newT.levelAt d) := by
    intro d hd
    by_cases htop : d = H + 1
    · subst d
      have hlevTop : newT.levelAt (H + 1) = [newA] := by simp [newT, NTree.levelAt]
      rw [hlevTop,Border.closed (Nat.lt_succ_of_le inv.limit)]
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
    ⟨H + 1, newT, rfl, hnewInOrder, hnewNodup, inv.hsorted, hkeysT, hnodesT, hdllI, hdllN, hcred,by omega,le_rfl⟩, hcard⟩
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
