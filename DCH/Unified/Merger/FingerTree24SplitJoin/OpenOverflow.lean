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

theorem openOverflow_exec {h H : ℕ} {parAddr : ℕ}
    {lIts rIts : List Item} {lCs rCs : List (NTree h)}
    {hlenL : lCs.length = lIts.length} {hlenR : rCs.length = rIts.length}
    {hlo : 1 ≤ lIts.length + rIts.length} {hhi : lIts.length + rIts.length ≤ 3}
    {outer : NPath (h + 1) H} {fL fR : NTree h} {mid : Item}
    {items : List Item} {owned frame : Rows} {s0 : Store24} {reg : Fin R → Word}
    (inv : OpenInv border (.up parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer) fL fR mid items owned s0 frame)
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
      OpenInv border outer pL pR i2 items owned' t frame ∧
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
    exact (hlevH1 ▸ ((Border.closed (Nat.lt_succ_of_le inv.limit)).mp (inv.hdllN (h + 1) hHge))).congr_insert_fresh hnotL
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
  obtain ⟨parR', hwPar, hd2, hk2, prevP, nextP, hparP', hc0P, hc1P, hc2P, hc3P, hi0P, hi1P, hi2P, _, hag12⟩ :=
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
  obtain ⟨sibR', hwSib, hd6, hk6, prevS, nextS, hparS', hc0S, hc1S, hc2S, hc3S, hi0S, hi1S, hi2S, _, hag56⟩ :=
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
  -- Construct `pL`, `pR` and verify `OpenInv border outer pL pR i2 items o9 t frame`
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
  have hdll19 : ∀ {i} L, border.links i o1 L → border.links i o9 L := by
    intro i L hd
    have h2 : border.links i o2 L := hd.write hlP1 prevP nextP
    have h5 : border.links i o5 L := ((h2.parent hrowR2).parent hrowM3).parent hlS4
    have h6 : border.links i o6 L := h5.write (Finmap.lookup_insert _) prevS nextS
    exact ((h6.parent hrowC3).parent hrowC4).parent hrowI3
  have hdllO1_of_disj : ∀ {i} L, (∀ a ∈ L, a ≠ parAddr ∧ a ≠ sibAddr ∧ a ∉ outer.rightLevel (h + 1)) →
      border.links i owned L → border.links i o1 L := by
    intro i L hdisjL hd
    refine hd.congr (fun a ha rx hrx => ?_)
    obtain ⟨hneP, hneS, hnotR⟩ := hdisjL a ha
    refine ⟨rx, ?_, rfl, rfl⟩
    rw [hlkUnch1 a hneP hneS (fun s0 ss heq => fun eq => hnotR (by rw [heq]; simp [eq])),
      Finmap.lookup_insert_of_ne _ hneS]
    exact hrx
  have hdllI9 : border.links none o9 (items.map Item.addr) := by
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
  have hdllN9 : ∀ d ≤ H, border.links (some d) o9 (outer.splitLevel d pL pR) := by
    intro d hd
    rw [hlevEq d]
    by_cases heq : d = h + 1
    · subst d; rw [ite_eq_left rfl]; exact hdll19 _ ((Border.closed (Nat.lt_succ_of_le inv.limit)).mpr hdllH1')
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
    hkeysNew, hout9, hpL9, hpR9, hi2St9, Nat.le_succ_of_le inv.limit, hdllI9, hdllN9⟩, hcred, hcard9⟩
  · dsimp only [t, regF, reg4', reg3]; eval_upd; exact hreg2_eq reg4 (by decide) (by decide)
  · dsimp only [t, regF, reg4', reg3]; eval_upd; rw [hreg2_eq rRoot (by decide) (by decide)]; exact hrRoot
  · dsimp only [t, regF, reg4', reg3]; eval_upd; exact hr2_Null
  · dsimp only [t, regF, reg4', reg3]; eval_upd; rfl
  · dsimp only [t, regF, reg4', reg3]; eval_upd
  · dsimp only [t, regF, reg4', reg3]; eval_upd; rfl
