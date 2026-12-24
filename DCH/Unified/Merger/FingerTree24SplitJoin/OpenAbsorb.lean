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

theorem openAbsorb_exec {h H : ℕ} {parAddr : ℕ}
    {lIts rIts : List Item} {lCs rCs : List (NTree h)}
    {hlenL : lCs.length = lIts.length} {hlenR : rCs.length = rIts.length}
    {hlo : 1 ≤ lIts.length + rIts.length} {hhi : lIts.length + rIts.length ≤ 3}
    {outer : NPath (h + 1) H} {fL fR : NTree h} {mid : Item}
    {items : List Item} {owned frame : Rows} {s0 : Store24} {reg : Fin R → Word}
    (inv : OpenInv border (.up parAddr lIts rIts lCs rCs hlenL hlenR hlo hhi outer) fL fR mid items owned s0 frame)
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
      OpenTree border H (outer.rootOf parAddr) items phi' owned' ∧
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
  obtain ⟨parR', hwPar, hd1, hk1, keepPrev, keepNext, hparP', hc0', hc1', hc2', hc3', hi0', hi1', hi2', _, hag1⟩ :=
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
  have hdll3 : ∀ {i} L, border.links i owned L → border.links i o3 L := fun _ hd =>
    ((hd.write hlP keepPrev keepNext).parent hrowR1).parent hrowM2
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
      fun d hd => by rw [hnewLev d]; exact hdll3 _ (inv.hdllN d hd), rfl,le_rfl,by omega⟩,
    hcredLe, by rw [hk3]⟩
  · dsimp only [t, regF]; eval_upd; exact hrRoot
  · dsimp only [t, regF]; eval_upd
  · dsimp only [t, regF]; eval_upd; exact hrNull
  · dsimp only [t, regF]; eval_upd
