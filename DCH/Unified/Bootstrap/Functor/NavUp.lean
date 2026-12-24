module

public import DCH.Unified.Bootstrap.Functor.NavStack
public import DCH.Unified.Bootstrap.PolyNavPut
import all DCH.Unified.Bootstrap.PolyNavPut
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyNav
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open IntervalTree.Sentinels.Symbolic RecordKeys
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (nodeId)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Cslib.Algorithms.Lean
open DCH.Unified.Bootstrap.CostShadow
open DCH.Unified.Bootstrap.PolyFleet
open DCH.Unified.Bootstrap.PolyPage
open DCH.Unified.Bootstrap.PolyPageOps
open DCH.Unified.Bootstrap.PolyPageEdit
open DCH.Unified.Bootstrap.PolyPageRepair
open DCH.Unified.Bootstrap.PolyNavSplit
open DCH.Unified.Bootstrap.PolyNavAlloc
open DCH.Unified.Bootstrap.PolyNavZipper
open DCH.Unified.Bootstrap.PolyNavPutStep
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}


theorem safe_putAscendLoop_runs (S : PhysSecondary hp X)
    {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
    (path : AscentPath h cur hRoot tRoot) :
    ∀ {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned stkRows evRows frame
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
      {rootPar g : ℕ} {b : RecordKeys.Batch h} {ws : List RecordKeys.Site}
      {extents0 : ℕ → RecordKeys.Site} {evAddrs : List ℕ} {pend : Bool}
      (s : Store (NavRegs S) 12),
      s.heap = stkRows ∪ (evRows ∪ (owned ∪ frame)) →
      stkRows.Disjoint evRows → stkRows.Disjoint owned → stkRows.Disjoint frame →
      evRows.Disjoint owned → evRows.Disjoint frame → owned.Disjoint frame →
      evRows.keys = evAddrs.toFinset → evAddrs.Nodup →
      evAddrs.length ≤ nonFleet owned resSet slot →
      EventQueue c loExt hiExt evRows pend (s.reg (nR S 16)) (s.reg (nR S 14)) b.events.reverse evAddrs →
      EventsOk liveNodes (growthNodes h b.result) rootPar pend loExt hiExt tag tickets owned b.events.reverse →
      (∀ ev ∈ (if pend then b.events.reverse.dropLast else b.events.reverse), ev.parent ∈ liveNodes) →
      (pend = true → ∀ evLast, b.events.reverse.getLast? = some evLast → evLast.parent = rootPar) →
      (pathIsTop path = false → pend = false) →
      (pend = true → (∃ a b2, b.result = .two a b2) ∧ b.events ≠ []) →
      (pathIsTop path = true → (∃ a b2, b.result = .two a b2) → (pend = true ↔ b.events ≠ [])) →
      SafeMid S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
        resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
        path b (RecordKeys.publish extents0 ws) →
      PagesIsolated addr pgSlot owned resSet slot liveNodes →
      AscentStack addr pgSlot tickets stkRows (s.reg (nR S 11)) path →
      1 ≤ g →
      (∀ k ref i, e k ref i = .nil) →
      s.reg (nR S 5) = nodeArW →
      s.reg (nR S 8) = (if s.reg (nR S 11) = .nil then .scalar 1 else .nil) →
      s.reg (nR S 9) = .scalar (g : ℝ) →
      (match b.result with
       | .one a => s.reg (nR S 12) = .ptr (addr (nodeId h a)) ∧ s.reg (nR S 13) = .nil
       | .two a b2 => s.reg (nR S 12) = .ptr (addr (nodeId h a)) ∧ s.reg (nR S 13) = .ptr (addr (nodeId h b2))) →
      s.reg (nR S 19) = .nil →
      let rep := path.replay g rootPar b ws
      ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory) (e' : Registry.Native.Extra)
        (addr' loExt' hiExt' : ℕ → ℕ) (pgSlot' : ℕ → PageSlot) (owned' evRows' : Rows 12)
        (evAddrs' : List ℕ) (pend' : Bool) (resSet' : Finset ℕ) (slot' : ℕ → Slot S)
        (nodeArW' : Word) (nodeOrder' liveNodes' : List ℕ) (work : ℕ),
        (Routine.repeatWhile (.equal (nR S 8) (nR S 19)) (nR S 17) (putAscendBody S)).Runs s t work
          (frame.keys.card + 8 * nonFleet owned' resSet' slot' + fleetCap resSet' slot' + S.spaceC + 80) ∧
        work ≤ (S.rate + 1420) * rep.time + 1 ∧
        t.heap = evRows' ∪ (owned' ∪ frame) ∧
        evRows'.Disjoint owned' ∧ evRows'.Disjoint frame ∧ owned'.Disjoint frame ∧
        evRows'.keys = evAddrs'.toFinset ∧ evAddrs'.Nodup ∧
        evAddrs'.length ≤ nonFleet owned' resSet' slot' ∧
        EventQueue c' loExt' hiExt' evRows' pend' (t.reg (nR S 16)) (t.reg (nR S 14))
          rep.ret.1.events.reverse evAddrs' ∧
        EventsOk liveNodes' (growthNodes hRoot rep.ret.1.result) rootPar pend'
          loExt' hiExt' tag tickets owned' rep.ret.1.events.reverse ∧
        (∀ ev ∈ (if pend' then rep.ret.1.events.reverse.dropLast else rep.ret.1.events.reverse),
          ev.parent ∈ liveNodes') ∧
        (pend' = true → ∀ evLast, rep.ret.1.events.reverse.getLast? = some evLast → evLast.parent = rootPar) ∧
        (pend' = true → (∃ a b2, rep.ret.1.result = .two a b2) ∧ rep.ret.1.events ≠ []) ∧
        ((∃ a b2, rep.ret.1.result = .two a b2) → (pend' = true ↔ rep.ret.1.events ≠ [])) ∧
        SafeMid S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
          resSet' lineSet slot' nodeArW' lineArW nodeOrder' lineOrder db bounds liveNodes' rootPar
          (AscentPath.top (t := tRoot)) rep.ret.1 (RecordKeys.publish extents0 rep.ret.2) ∧
        PagesIsolated addr' pgSlot' owned' resSet' slot' liveNodes' ∧
        (∀ k ref i, e' k ref i = .nil) ∧
        nonFleet owned resSet slot ≤ nonFleet owned' resSet' slot' ∧
        fleetCap resSet slot ≤ fleetCap resSet' slot' ∧
        fleetCredit resSet' slot' = fleetCredit resSet slot ∧
        t.reg (nR S 5) = nodeArW' ∧
        (match rep.ret.1.result with
         | .one a => t.reg (nR S 12) = .ptr (addr' (nodeId hRoot a)) ∧ t.reg (nR S 13) = .nil
         | .two a b2 => t.reg (nR S 12) = .ptr (addr' (nodeId hRoot a)) ∧ t.reg (nR S 13) = .ptr (addr' (nodeId hRoot b2))) ∧
        (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  induction path with
  | top =>
    intro c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned stkRows evRows frame
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar g b ws
      extents0 evAddrs pend s hheap _ _ _ hdisEO hdisEF hdisOF hevKeys hevNd hevLen hevQ hevsOk
      hevParInit hevParLast _ hpendTwo hpendTopIff hm hiso hastk _ heNil r5 r8 _ r1213 r19
    generalize hw11 : s.reg (nR S 11) = w11 at hastk
    cases hastk
    have hr11 : s.reg (nR S 11) = .nil := hw11
    have hcond : (Comparison.equal (nR S 8) (nR S 19)).target s = some false := by
      simp [Comparison.target, r8, hr11, r19]
    have hsHeap : s.heap = evRows ∪ (owned ∪ frame) := by rw [hheap, Finmap.empty_union]
    have hsSz : s.size ≤ frame.keys.card + 8 * nonFleet owned resSet slot + fleetCap resSet slot + S.spaceC + 80 := by
      show s.heap.keys.card ≤ _
      rw [hsHeap, rows_union_card (rows_disj_union_right.mpr ⟨hdisEO, hdisEF⟩), rows_union_card hdisOF]
      have h1 : evRows.keys.card = evAddrs.length := by rw [hevKeys, List.toFinset_card_of_nodup hevNd]
      have h2 := hm.inv.bkt.owned_card_le
      omega
    exact ⟨s, c, e, addr, loExt, hiExt, pgSlot, owned, evRows, evAddrs, pend, resSet, slot,
      nodeArW, nodeOrder, liveNodes, 1,
      (Routine.while_done (reg := nR S 17) hcond).mono le_rfl hsSz,
      by simp [AscentPath.replay], hsHeap, hdisEO, hdisEF, hdisOF, hevKeys, hevNd, hevLen,
      hevQ, hevsOk, hevParInit, hevParLast, hpendTwo, hpendTopIff rfl, hm, hiso, heNil, le_rfl, le_rfl, rfl, r5, r1213,
      fun _ _ => rfl⟩
  | @step h hRoot cur tRoot u st focus hcur hclose up ih =>
    intro c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned stkRows evRows frame
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar g b ws
      extents0 evAddrs pend s hheap hdisSE hdisSO hdisSF hdisEO hdisEF hdisOF hevKeys hevNd hevLen
      hevQ hevsOk hevParInit _ hpendNoStep _ _ hm hiso hastk hg1 heNil r5 r8 r9 r1213 r19
    have hpendFalse : pend = false := hpendNoStep rfl
    subst hpendFalse
    generalize hw11 : s.reg (nR S 11) = w11 at hastk
    cases hastk with
    | @step _ _ _ _ _ _ _ _ _ _ sf tipNd tipSet sfRow pgStkRows restStkRows pgStkW prevSfW pgStkAddrs
        hsfRow hsfDisPg hsfDisRest hdisPgRest hpgStkKeys htip hpgStk hastkUp =>
      have hr11 : s.reg (nR S 11) = .ptr sf := hw11
      have hcond : (Comparison.equal (nR S 8) (nR S 19)).target s = some true := by
        simp [Comparison.target, r8, hr11, r19]
      have hstkCard : (Finmap.singleton sf sfRow ∪ (pgStkRows ∪ restStkRows)).keys.card ≤ nonFleet owned resSet slot :=
        safe_ascentStack_card_le_nonFleet hm.inv
          (fun v hv => List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr hv)))
          hm.outsideNd hm.ancOk
          (.step hsfRow hsfDisPg hsfDisRest hdisPgRest hpgStkKeys htip hpgStk hastkUp)
      have hsSzLe : s.size ≤ frame.keys.card + 3 * nonFleet owned resSet slot + fleetCap resSet slot := by
        show s.heap.keys.card ≤ _
        rw [hheap, rows_union_card (rows_disj_union_right.mpr ⟨hdisSE, rows_disj_union_right.mpr ⟨hdisSO, hdisSF⟩⟩),
          rows_union_card (rows_disj_union_right.mpr ⟨hdisEO, hdisEF⟩), rows_union_card hdisOF]
        have h1 : evRows.keys.card = evAddrs.length := by rw [hevKeys, List.toFinset_card_of_nodup hevNd]
        have h2 := hm.inv.bkt.owned_card_le
        omega
      have hsfLkStk : (Finmap.singleton sf sfRow ∪ (pgStkRows ∪ restStkRows)).lookup sf = some sfRow := by
        rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some (Finmap.lookup_singleton_eq ..)), Finmap.lookup_singleton_eq]
      have hsfLkS : s.heap.lookup sf = some sfRow := by
        rw [hheap, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hsfLkStk), hsfLkStk]
      let s1 := ((((s.put (nR S 2) (.ptr sf)).put (nR S 15) (.ptr (addr u))).put
        (nR S 0) (.ptr tipNd)).put (nR S 1) pgStkW).put (nR S 11) prevSfW
      have hev1 : (ops [.assignment (.copy (nR S 11) (nR S 2)),
             .read (nR S 2) 0 (nR S 15),
             .read (nR S 2) 1 (nR S 0),
             .read (nR S 2) 2 (nR S 1),
             .read (nR S 2) 3 (nR S 11)] : Script (NavRegs S) 12).exec s = some s1 := by
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hr11, hsfLkS,
          hsfRow.1, hsfRow.2.1, hsfRow.2.2.1, hsfRow.2.2.2, nR_eq_iff, s1]
      have step1 := ((ops _).sound (nR S 17) hev1).1
      have hcost1 : (ops [.assignment (.copy (nR S 11) (nR S 2)),
             .read (nR S 2) 0 (nR S 15),
             .read (nR S 2) 1 (nR S 0),
             .read (nR S 2) 2 (nR S 1),
             .read (nR S 2) 3 (nR S 11)] : Script (NavRegs S) 12).cost ≤ 10 := by simp [ops, Script.cost]
      have hs1Keep : ∀ k : Fin 20, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 11 → k ≠ 15 → s1.reg (nR S k) = s.reg (nR S k) :=
        fun k h0 h1 h2 h11 h15 => by simp [s1, Store.put, nR_eq_iff, h0, h1, h2, h11, h15]
      let s2 : Store (NavRegs S) 12 := ⟨s1.reg, s1.heap.erase sf⟩
      have hsfLive : sf ∈ s1.heap := Finmap.mem_of_lookup_eq_some hsfLkS
      have step2 : (Barrier.freeReg (nR S 2)).Runs s1 s2 1 s1.size :=
        Barrier.freeReg_runs s1 (nR S 2) (by simp [s1, Store.put, nR_eq_iff]) hsfLive
      have hs1Sz : s1.size = s.size := rfl
      have hs2Sz : s2.size ≤ s.size := step2.output_size
      have hsfNotE : sf ∉ evRows := fun m => hdisSE sf (Finmap.mem_of_lookup_eq_some hsfLkStk) m
      have hsfNotO : sf ∉ owned := fun m => hdisSO sf (Finmap.mem_of_lookup_eq_some hsfLkStk) m
      have hsfNotF : sf ∉ frame := fun m => hdisSF sf (Finmap.mem_of_lookup_eq_some hsfLkStk) m
      have hs2Heap : s2.heap = pgStkRows ∪ (restStkRows ∪ (evRows ∪ (owned ∪ frame))) := by
        change s.heap.erase sf = _; rw [hheap]
        apply Finmap.ext_lookup; intro x
        by_cases hxs : x = sf
        · subst x
          have h1 : sf ∉ pgStkRows := fun m => hsfDisPg (Finmap.mem_keys.mpr m)
          have h2 : sf ∉ restStkRows := fun m => hsfDisRest (Finmap.mem_keys.mpr m)
          rw [Finmap.lookup_erase, Finmap.lookup_union_right h1, Finmap.lookup_union_right h2,
            Finmap.lookup_union_right hsfNotE, Finmap.lookup_union_right hsfNotO, Finmap.lookup_eq_none.mpr hsfNotF]
        · rw [Finmap.lookup_erase_ne hxs]
          have hns : x ∉ (Finmap.singleton sf sfRow : Rows 12) := fun m => hxs (mem_singleton_eq m)
          by_cases hpg : x ∈ pgStkRows
          · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl hpg)))),
              Finmap.lookup_union_right hns, Finmap.lookup_union_left hpg, Finmap.lookup_union_left hpg]
          · rw [Finmap.lookup_union_right hpg]
            by_cases hr : x ∈ restStkRows
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hr)))),
                Finmap.lookup_union_right hns, Finmap.lookup_union_right hpg, Finmap.lookup_union_left hr]
            · have hnStk : x ∉ Finmap.singleton sf sfRow ∪ (pgStkRows ∪ restStkRows) :=
                fun m => (Finmap.mem_union.mp m).elim hns (fun m' => (Finmap.mem_union.mp m').elim hpg hr)
              rw [Finmap.lookup_union_right hnStk, Finmap.lookup_union_right hr]
      have hdisPS_E : pgStkRows.Disjoint evRows := fun x h1 h2 => hdisSE x (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl h1)))) h2
      have hdisPS_O : pgStkRows.Disjoint owned := fun x h1 h2 => hdisSO x (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl h1)))) h2
      have hdisPS_F : pgStkRows.Disjoint frame := fun x h1 h2 => hdisSF x (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl h1)))) h2
      have hdisR_E : restStkRows.Disjoint evRows := fun x h1 h2 => hdisSE x (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr h1)))) h2
      have hdisR_O : restStkRows.Disjoint owned := fun x h1 h2 => hdisSO x (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr h1)))) h2
      have hdisR_F : restStkRows.Disjoint frame := fun x h1 h2 => hdisSF x (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr h1)))) h2
      cases hb : b with
      | mk bRes bEvs bFresh =>
        cases bRes with
        | one a =>
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hevQ hevsOk hevParInit hm r1213 ⊢
          have hs2_13 : s2.reg (nR S 13) = .nil := (hs1Keep 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r1213.2
          have hs2_19 : s2.reg (nR S 19) = .nil := (hs1Keep 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r19
          have hbr : (Comparison.equal (nR S 13) (nR S 19)).target s2 = some true := by
            simp [Comparison.target, hs2_13, hs2_19]
          obtain ⟨s3, pgSlot1, owned1, w3, step3, hw3, hs3h, hdisR_O1, hdisE_O1, hdisO1_F,
              hm1, hpgOut1, hownLoHi1, hiso1, hnf1, hs3_12, hs3_13, hs3Keep⟩ :=
            safe_putAscendOne_runs S (g := g) s2 hs2Heap hdisPgRest hdisPS_E hdisPS_O hdisPS_F
              hdisR_O hdisEO hdisOF hpgStkKeys htip hpgStk hm hiso
              (by simp [s2, s1, Store.put, nR_eq_iff])
              (by simp [s2, s1, Store.put, nR_eq_iff])
              ((hs1Keep 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r1213.1)
              (by simp [s2, s1, Store.put, nR_eq_iff])
              hs2_19
          have hs3_19 : s3.reg (nR S 19) = .nil := (hs3Keep 19 (by simp)).trans hs2_19
          have hs3_11 : s3.reg (nR S 11) = prevSfW := (hs3Keep 11 (by simp)).trans (by simp [s2, s1, Store.put])
          let s4 := s3.put (nR S 8) (if s3.reg (nR S 11) = .nil then .scalar 1 else .nil)
          have step4 := setFlag_runs S (nR S 11) (nR S 19) (nR S 8) s3 hs3_19
          have hbody : (putAscendBody S).Runs s s4 _ _ :=
            Routine.seq_runs (nR S 17) step1
            (Routine.seq_runs (nR S 17) step2
            (Routine.seq_runs (nR S 17) (Routine.branch_runs hbr step3) step4))
          let rep1 := st.repair g focus (.one (RecordKeys.entry h a))
          let b1 := RecordKeys.attach u (up.parentOf rootPar) ⟨.one a, bEvs, bFresh⟩ rep1.ret
          let ws' := RecordKeys.writeRoots (h + 1) b1.result ws
          have hpubEq : RecordKeys.publish (RecordKeys.publish extents0 ws) (RecordKeys.writeRoots (h + 1) b1.result []) =
              RecordKeys.publish extents0 ws' := by
            rw [← publish_append, ← writeRoots_eq_append]
          have hs4Keep : ∀ k : Fin 20, k ≠ 8 → s4.reg (nR S k) = s3.reg (nR S k) := fun k hk => by
            simp [s4, Store.put, nR_eq_iff, hk]
          have hs4_11 : s4.reg (nR S 11) = prevSfW := (hs4Keep 11 (by decide)).trans hs3_11
          have hs4_14 : s4.reg (nR S 14) = s.reg (nR S 14) :=
            (hs4Keep 14 (by decide)).trans ((hs3Keep 14 (by simp)).trans (hs1Keep 14 (by decide) (by decide) (by decide) (by decide) (by decide)))
          have hs4_16 : s4.reg (nR S 16) = s.reg (nR S 16) :=
            (hs4Keep 16 (by decide)).trans ((hs3Keep 16 (by simp)).trans (hs1Keep 16 (by decide) (by decide) (by decide) (by decide) (by decide)))
          have hevsOk1 : EventsOk liveNodes (growthNodes (h + 1) b1.result) rootPar false loExt hiExt tag tickets owned1 b1.events.reverse := by
            have hqPerm : (pageItems (RecordKeys.Page.close focus.path (.tip (RecordKeys.entry h a))).ret).Perm
                (focus.path.flatMap frameItems ++ [RecordKeys.entry h a]) := by
              simpa [pageItems] using pageItems_close_perm focus.path (.tip (RecordKeys.entry h a))
            have hneU_a : ∀ v ∈ treeNodes h a, v ≠ u := fun v hv eq =>
              Finset.disjoint_left.mp hm.liveDisj (List.mem_toFinset.mpr List.mem_cons_self) (List.mem_toFinset.mpr (eq ▸ hv))
            have hlive_a : ∀ v ∈ treeNodes h a, v ∈ liveNodes := fun v hv =>
              List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hv))
            refine hevsOk.mono (fun _ h0 => h0) (fun v hv => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
              (fun v hv => (hownLoHi1 v (hlive_a v hv) (hneU_a v hv)).2)
              (fun v hv => (hownLoHi1 v (hlive_a v hv) (hneU_a v hv)).1)
            change v ∈ u :: (pageItems (RecordKeys.Page.close focus.path (.tip (RecordKeys.entry h a))).ret).flatMap
              (fun ch => treeNodes h ch.data)
            exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨RecordKeys.entry h a,
              hqPerm.mem_iff.mpr (List.mem_append_right _ List.mem_cons_self), by rwa [entry_data_eq]⟩)
          have hrep1Time : rep1.time = 5 * focus.path.length + 3 := store_repair_time_one g st focus (RecordKeys.entry h a)
          obtain ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', evRows', evAddrs', pend',
              resSet', slot', nodeArW', nodeOrder', liveNodes', wRest, runRest, hwRest,
              hth, hdisE'_O', hdisE'_F, hdisO'_F, hevKeys', hevNd', hevLen', hevQ', hevsOk',
              hevParInit', hevParLast', hpendTwo', hpendTopIff', hmid', hiso', heNil',
              hnfLe', hcapLe', hcred', ht5, ht1213, htKeep⟩ :=
            ih (b := b1) (ws := ws') (extents0 := extents0) s4 hs3h hdisR_E hdisR_O1 hdisR_F
              hdisE_O1 hdisEF hdisO1_F hevKeys hevNd (hnf1.symm ▸ hevLen)
              (by rw [hs4_16, hs4_14]; exact hevQ) hevsOk1 hevParInit (fun h0 => by cases h0)
              (fun _ => rfl) (fun h0 => by cases h0) (fun _ ⟨a0, b0, h0⟩ => by cases h0)
              (hpubEq ▸ hm1) hiso1
              (hs4_11.symm ▸ hastkUp.congr_nodes (fun _ _ => rfl) rfl hpgOut1) hg1 heNil
              ((hs4Keep 5 (by decide)).trans ((hs3Keep 5 (by simp)).trans ((hs1Keep 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r5)))
              (by rw [show s4.reg (nR S 11) = s3.reg (nR S 11) from hs4Keep 11 (by decide)]; simp [s4, Store.put])
              ((hs4Keep 9 (by decide)).trans ((hs3Keep 9 (by simp)).trans ((hs1Keep 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r9)))
              (by simp only [b1, rep1, RecordKeys.Store.repair, RecordKeys.attach, nodeId]; exact ⟨(hs4Keep 12 (by decide)).trans hs3_12, (hs4Keep 13 (by decide)).trans hs3_13⟩)
              ((hs4Keep 19 (by decide)).trans hs3_19)
          have hfull := Routine.while_step hcond hbody runRest
          have hs3Sz : s3.size ≤ s.size := step3.output_size.trans hs2Sz
          have hs4Sz : s4.size ≤ s.size := hs3Sz
          refine ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', evRows', evAddrs', pend',
            resSet', slot', nodeArW', nodeOrder', liveNodes', _,
            hfull.mono le_rfl (by clear * - hsSzLe hs1Sz hs2Sz hs3Sz hs4Sz hnf1 hnfLe' hcapLe'; omega),
            ?_, hth, hdisE'_O', hdisE'_F, hdisO'_F, hevKeys', hevNd', hevLen',
            hevQ', hevsOk', hevParInit', hevParLast', hpendTwo', hpendTopIff', hmid', hiso', heNil',
            hnf1 ▸ hnfLe', hcapLe', hcred', ht5, ht1213, fun k hk => ?_⟩
          · dsimp only [AscentPath.replay, BTree.Growth.map]
            have hstepW : 202 * focus.path.length + 170 ≤ (S.rate + 1420) * (rep1.time + 21) := by
              have h1 : 1420 * (5 * focus.path.length + 24) ≤ (S.rate + 1420) * (5 * focus.path.length + 24) :=
                Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
              rw [hrep1Time, show 5 * focus.path.length + 3 + 21 = 5 * focus.path.length + 24 by omega]
              clear * - h1; omega
            dsimp only [b1, rep1, ws'] at hwRest hstepW ⊢
            rw [Nat.mul_add]; clear * - hcost1 hw3 hwRest hstepW; omega
          · have hne : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 8 ∧ k ≠ 11 ∧ k ≠ 15 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
            exact (htKeep k hk).trans ((hs4Keep k hne.2.2.2.1).trans
              ((hs3Keep k (by rcases hk with rfl | rfl | rfl | rfl <;> simp)).trans
                (hs1Keep k hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2)))
        | two a bChild =>
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hevQ hevsOk hevParInit hm r1213 ⊢
          have hs2_13 : s2.reg (nR S 13) = .ptr (addr (nodeId h bChild)) :=
            (hs1Keep 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r1213.2
          have hs2_19 : s2.reg (nR S 19) = .nil :=
            (hs1Keep 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r19
          have hbr : (Comparison.equal (nR S 13) (nR S 19)).target s2 = some false := by
            simp [Comparison.target, hs2_13, hs2_19]
          have hs2_11 : s2.reg (nR S 11) = prevSfW := by simp [s2, s1, Store.put]
          have hs2_14 : s2.reg (nR S 14) = s.reg (nR S 14) := hs1Keep 14 (by decide) (by decide) (by decide) (by decide) (by decide)
          have hs2_16 : s2.reg (nR S 16) = s.reg (nR S 16) := hs1Keep 16 (by decide) (by decide) (by decide) (by decide) (by decide)
          obtain ⟨s3, c1, e1, addr1, loExt1, hiExt1, pgSlot1, owned1, evRows1, evAddrs1, resSet1, slot1,
              nodeArW1, nodeOrder1, liveNodes1, w3, step3, hw3, hs3h, hdisR_E1, hdisR_O1, hdisE1_O1,
              hdisE1_F, hdisO1_F, hevKeys1, hevNd1, hevQ1, hevsOk1, hm1, hiso1, he1NilFn, hastkUp1, hnf1, hcap1,
              hcred1, hs3_5, hs3_1213, hs3Keep⟩ :=
            safe_putAscendTwo_runs S s2 hs2Heap hdisPgRest hdisPS_E hdisPS_O hdisPS_F
              hdisR_E hdisR_O hdisR_F hdisEO hdisEF hdisOF hpgStkKeys htip hpgStk
              hevKeys hevNd (by rw [hs2_16, hs2_14]; exact hevQ) hevsOk hm hiso
              (hs2_11.symm ▸ hastkUp) hg1
              (by simp [s2, s1, Store.put, nR_eq_iff])
              (by simp [s2, s1, Store.put, nR_eq_iff])
              ((hs1Keep 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r5)
              ((hs1Keep 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r9)
              ((hs1Keep 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r1213.1)
              hs2_13
              (by simp [s2, s1, Store.put, nR_eq_iff])
              hs2_19
          have hs3_19 : s3.reg (nR S 19) = .nil := (hs3Keep 19 (by simp)).trans hs2_19
          have hs3_11 : s3.reg (nR S 11) = prevSfW := (hs3Keep 11 (by simp)).trans hs2_11
          let s4 := s3.put (nR S 8) (if s3.reg (nR S 11) = .nil then .scalar 1 else .nil)
          have step4 := setFlag_runs S (nR S 11) (nR S 19) (nR S 8) s3 hs3_19
          have hbody : (putAscendBody S).Runs s s4 _ _ :=
            Routine.seq_runs (nR S 17) step1
            (Routine.seq_runs (nR S 17) step2
            (Routine.seq_runs (nR S 17) (Routine.branch_runs hbr step3) step4))
          let rep1 := st.repair g focus (.two (RecordKeys.entry h a) (RecordKeys.entry h bChild))
          let b1 := RecordKeys.attach u (up.parentOf rootPar) ⟨.two a bChild, bEvs, bFresh⟩ rep1.ret
          let ws' := RecordKeys.writeRoots (h + 1) b1.result ws
          let pend1 : Bool := match rep1.ret with | .one _ => false | .two _ _ => pathIsTop up
          have hpubEq : RecordKeys.publish (RecordKeys.publish extents0 ws) (RecordKeys.writeRoots (h + 1) b1.result []) =
              RecordKeys.publish extents0 ws' := by
            rw [← publish_append, ← writeRoots_eq_append]
          have hs4Keep : ∀ k : Fin 20, k ≠ 8 → s4.reg (nR S k) = s3.reg (nR S k) := fun k hk => by
            simp [s4, Store.put, nR_eq_iff, hk]
          have hevLen1 : evAddrs1.length ≤ nonFleet owned1 resSet1 slot1 := by
            have h1 := hevQ1.length_eq
            have h2 := hevQ.length_eq
            have hlenEv : b1.events.length ≤ bEvs.length + 1 := by
              dsimp only [b1]; cases rep1.ret <;> simp [RecordKeys.attach]
            simp only [List.length_reverse] at h1 h2
            dsimp only [b1, rep1] at hlenEv
            clear * - h1 h2 hlenEv hevLen hnf1; omega
          have he1Nil : ∀ k ref i, e1 k ref i = .nil := he1NilFn heNil
          have hliveSub1 : ∀ v ∈ liveNodes, v ∈ liveNodes1 := by
            intro v hv
            have h1 : v ∈ (AscentPath.step u st focus hcur hclose up).outsideNodes ∨ v ∈ growthNodes h (.two a bChild) := by
              rw [← List.mem_toFinset, ← List.mem_toFinset, ← Finset.mem_union, ← hm.liveEq, List.mem_toFinset]; exact hv
            rw [← List.mem_toFinset, hm1.liveEq, Finset.mem_union]
            rcases h1 with hOut | hG
            · simp only [AscentPath.outsideNodes, List.cons_append, List.mem_cons, List.mem_append] at hOut
              rcases hOut with rfl | hSib | hUp
              · right; cases rep1.ret <;> simp [RecordKeys.attach, growthNodes, treeNodes]
              · right
                obtain ⟨fr, hfr, hch⟩ := List.mem_flatMap.mp hSib
                obtain ⟨ch, hchF, hvCh⟩ := List.mem_flatMap.mp hch
                let q0 := (RecordKeys.Page.close focus.path
                    (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))).ret
                have hqPerm : (pageItems q0).Perm
                    (focus.path.flatMap frameItems ++ [RecordKeys.entry h a, RecordKeys.entry h bChild]) := by
                  simpa [q0, pageItems, RecordKeys.Page.link] using pageItems_close_perm focus.path
                    (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))
                have hchQ : ch ∈ pageItems q0 :=
                  hqPerm.mem_iff.mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨fr, hfr, hchF⟩))
                have hcoll : (RecordKeys.Page.collect q0 []).ret = pageItems q0 := by
                  simpa [q0] using collect_eq_pageItems q0 []
                have hlenQ : (pageItems q0).length = st.arity + 1 := by
                  obtain ⟨pre, post, h1', h2'⟩ := pageItems_close focus.path (.tip focus.entry)
                    (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))
                  rw [hclose] at h1'; have harU := hm.ancOk.2.1
                  have hl1 := congrArg List.length h1'; have hl2 := congrArg List.length h2'
                  simp only [pageItems, RecordKeys.Page.link, List.length_append, List.length_cons, List.length_nil] at hl1 hl2
                  dsimp only [q0, RecordKeys.Page.link]; clear * - harU hl1 hl2; omega
                dsimp only [b1, rep1, RecordKeys.Store.repair, RecordKeys.Store.pack, RecordKeys.attach]
                split_ifs with hlt
                · simp only [growthNodes, treeNodes, List.mem_toFinset, List.mem_cons]
                  right; refine List.mem_flatMap.mpr ⟨ch, ?_, hvCh⟩
                  change ch ∈ pageItems (RecordKeys.Page.build (RecordKeys.entry h a) (RecordKeys.Page.collect q0 []).ret).ret
                  rw [pageItems_build _ _ (by rw [hcoll]; exact pageItems_nonempty _), hcoll]; exact hchQ
                · simp only [growthNodes, treeNodes, List.mem_toFinset, List.mem_append, List.mem_cons]
                  have hsplit : ch ∈ (pageItems q0).take g ∨ ch ∈ (pageItems q0).drop g := by
                    rw [← List.mem_append, List.take_append_drop]; exact hchQ
                  rcases hsplit with hL | hR
                  · left; right; refine List.mem_flatMap.mpr ⟨ch, ?_, hvCh⟩
                    change ch ∈ pageItems (RecordKeys.Page.build (RecordKeys.entry h a) ((RecordKeys.Page.collect q0 []).ret.take g)).ret
                    rw [pageItems_build _ _ (by intro h0; have := congrArg List.length h0; simp [hcoll, hlenQ] at this; omega), hcoll]; exact hL
                  · right; right; refine List.mem_flatMap.mpr ⟨ch, ?_, hvCh⟩
                    change ch ∈ pageItems (RecordKeys.Page.build (RecordKeys.entry h bChild) ((RecordKeys.Page.collect q0 []).ret.drop g)).ret
                    rw [pageItems_build _ _ (by intro h0; have := congrArg List.length h0; simp [hcoll, hlenQ] at this; omega), hcoll]; exact hR
              · left; exact List.mem_toFinset.mpr hUp
            · right
              let q0 := (RecordKeys.Page.close focus.path
                  (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))).ret
              have hqPerm : (pageItems q0).Perm
                  (focus.path.flatMap frameItems ++ [RecordKeys.entry h a, RecordKeys.entry h bChild]) := by
                simpa [q0, pageItems, RecordKeys.Page.link] using pageItems_close_perm focus.path
                  (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))
              have hchQ : ∃ ch ∈ pageItems q0, v ∈ treeNodes h ch.data := by
                rcases List.mem_append.mp hG with hvA | hvB
                · exact ⟨RecordKeys.entry h a, hqPerm.mem_iff.mpr (List.mem_append_right _ List.mem_cons_self), by rwa [entry_data_eq]⟩
                · exact ⟨RecordKeys.entry h bChild, hqPerm.mem_iff.mpr (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)), by rwa [entry_data_eq]⟩
              obtain ⟨ch, hchQ, hvCh⟩ := hchQ
              have hcoll : (RecordKeys.Page.collect q0 []).ret = pageItems q0 := by
                simpa [q0] using collect_eq_pageItems q0 []
              have hlenQ : (pageItems q0).length = st.arity + 1 := by
                obtain ⟨pre, post, h1', h2'⟩ := pageItems_close focus.path (.tip focus.entry)
                  (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))
                rw [hclose] at h1'; have harU := hm.ancOk.2.1
                have hl1 := congrArg List.length h1'; have hl2 := congrArg List.length h2'
                simp only [pageItems, RecordKeys.Page.link, List.length_append, List.length_cons, List.length_nil] at hl1 hl2
                dsimp only [q0, RecordKeys.Page.link]; clear * - harU hl1 hl2; omega
              dsimp only [b1, rep1, RecordKeys.Store.repair, RecordKeys.Store.pack, RecordKeys.attach]
              split_ifs with hlt
              · simp only [growthNodes, treeNodes, List.mem_toFinset, List.mem_cons]
                right; refine List.mem_flatMap.mpr ⟨ch, ?_, hvCh⟩
                change ch ∈ pageItems (RecordKeys.Page.build (RecordKeys.entry h a) (RecordKeys.Page.collect q0 []).ret).ret
                rw [pageItems_build _ _ (by rw [hcoll]; exact pageItems_nonempty _), hcoll]; exact hchQ
              · simp only [growthNodes, treeNodes, List.mem_toFinset, List.mem_append, List.mem_cons]
                have hsplit : ch ∈ (pageItems q0).take g ∨ ch ∈ (pageItems q0).drop g := by
                  rw [← List.mem_append, List.take_append_drop]; exact hchQ
                rcases hsplit with hL | hR
                · left; right; refine List.mem_flatMap.mpr ⟨ch, ?_, hvCh⟩
                  change ch ∈ pageItems (RecordKeys.Page.build (RecordKeys.entry h a) ((RecordKeys.Page.collect q0 []).ret.take g)).ret
                  rw [pageItems_build _ _ (by intro h0; have := congrArg List.length h0; simp [hcoll, hlenQ] at this; omega), hcoll]; exact hL
                · right; right; refine List.mem_flatMap.mpr ⟨ch, ?_, hvCh⟩
                  change ch ∈ pageItems (RecordKeys.Page.build (RecordKeys.entry h bChild) ((RecordKeys.Page.collect q0 []).ret.drop g)).ret
                  rw [pageItems_build _ _ (by intro h0; have := congrArg List.length h0; simp [hcoll, hlenQ] at this; omega), hcoll]; exact hR
          have hevParInit1 : ∀ ev ∈ (if pend1 then b1.events.reverse.dropLast else b1.events.reverse),
              ev.parent ∈ liveNodes1 := by
            intro ev hev
            cases hr : rep1.ret with
            | one st1 =>
              simp only [pend1, b1, hr, RecordKeys.attach, Bool.false_eq_true, ↓reduceIte] at hev
              exact hliveSub1 _ (hevParInit ev hev)
            | two st1 st2 =>
              cases htop : pathIsTop up with
              | false =>
                simp only [pend1, hr, htop, Bool.false_eq_true, ↓reduceIte] at hev
                have hp := (hevsOk1 ev hev).2.2.1
                dsimp only [rep1] at hr
                rw [hr, htop] at hp
                simpa only [Bool.false_eq_true, false_and, or_false] using hp
              | true =>
                simp only [pend1, b1, hr, htop, ↓reduceIte, RecordKeys.attach, List.reverse_cons] at hev
                rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil] at hev
                exact hliveSub1 _ (hevParInit ev hev)
          have hevParLast1 : pend1 = true → ∀ evLast, b1.events.reverse.getLast? = some evLast → evLast.parent = rootPar := by
            intro hp evLast hlast
            cases hr : rep1.ret with
            | one _ => simp [pend1, hr] at hp
            | two st1 st2 =>
              simp only [pend1, hr] at hp
              simp only [b1, hr, RecordKeys.attach, List.reverse_cons, List.getLast?_concat, Option.some.injEq] at hlast
              subst hlast
              cases up with
              | top => rfl
              | step _ _ _ _ _ _ => simp [pathIsTop] at hp
          have hpend1NoStep : pathIsTop up = false → pend1 = false := fun ht => by
            cases hr : rep1.ret <;> simp [pend1, hr, ht]
          have hpend1Two : pend1 = true → (∃ a0 b0, b1.result = .two a0 b0) ∧ b1.events ≠ [] := fun hp => by
            cases hr : rep1.ret with
            | one _ => simp [pend1, hr] at hp
            | two stL stR => simp [b1, hr, RecordKeys.attach]
          have hpend1TopIff : pathIsTop up = true → (∃ a0 b0, b1.result = .two a0 b0) → (pend1 = true ↔ b1.events ≠ []) := by
            intro ht ⟨a0, b0, htwo⟩
            cases hr : rep1.ret with
            | one _ => simp [b1, hr, RecordKeys.attach] at htwo
            | two stL stR => simp [pend1, b1, hr, ht, RecordKeys.attach]
          have har18 : 18 * (st.arity + 1) ≤ 3 * nonFleet owned resSet slot + 30 :=
            safe_arity_mul18_le_nonFleet hm.inv (List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr List.mem_cons_self)))
              hm.ancOk.2.1 hm.ancOk.2.2.2.2.2.1
          obtain ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', evRows', evAddrs', pend',
              resSet', slot', nodeArW', nodeOrder', liveNodes', wRest, runRest, hwRest,
              hth, hdisE'_O', hdisE'_F, hdisO'_F, hevKeys', hevNd', hevLen', hevQ', hevsOk',
              hevParInit', hevParLast', hpendTwo', hpendTopIff', hmid', hiso', heNil',
              hnfLe', hcapLe', hcred', ht5, ht1213, htKeep⟩ :=
            ih (b := b1) (ws := ws') (extents0 := extents0) s4 hs3h hdisR_E1 hdisR_O1 hdisR_F
              hdisE1_O1 hdisE1_F hdisO1_F hevKeys1 hevNd1 hevLen1
              (by rw [hs4Keep 16 (by decide), hs4Keep 14 (by decide)]; exact hevQ1)
              hevsOk1 hevParInit1 hevParLast1 hpend1NoStep hpend1Two hpend1TopIff (hpubEq ▸ hm1) hiso1
              (by rw [hs4Keep 11 (by decide)]; exact hastkUp1) hg1 he1Nil
              ((hs4Keep 5 (by decide)).trans hs3_5)
              (by rw [hs4Keep 11 (by decide)]; simp [s4, Store.put])
              ((hs4Keep 9 (by decide)).trans ((hs3Keep 9 (by simp)).trans ((hs1Keep 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r9)))
              (by cases hr : b1.result with
                | one x1 => rw [hr] at hs3_1213; exact ⟨(hs4Keep 12 (by decide)).trans hs3_1213.1, (hs4Keep 13 (by decide)).trans hs3_1213.2⟩
                | two x1 x2 => rw [hr] at hs3_1213; exact ⟨(hs4Keep 12 (by decide)).trans hs3_1213.1, (hs4Keep 13 (by decide)).trans hs3_1213.2⟩)
              ((hs4Keep 19 (by decide)).trans hs3_19)
          have hfull := Routine.while_step hcond hbody runRest
          have hs3Sz : s3.size ≤ frame.keys.card + 8 * nonFleet owned' resSet' slot' + fleetCap resSet' slot' + S.spaceC + 80 := by
            show s3.heap.keys.card ≤ _
            rw [hs3h]
            have hdis1 := rows_disj_union_right.mpr ⟨hdisR_E1, rows_disj_union_right.mpr ⟨hdisR_O1, hdisR_F⟩⟩
            have hdis2 := rows_disj_union_right.mpr ⟨hdisE1_O1, hdisE1_F⟩
            rw [rows_union_card hdis1, rows_union_card hdis2, rows_union_card hdisO1_F]
            have h1 : restStkRows.keys.card ≤ nonFleet owned1 resSet1 slot1 :=
              safe_ascentStack_card_le_nonFleet hm1.inv
                (fun v hv => List.mem_toFinset.mp (hm1.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr hv)))
                hm1.outsideNd hm1.ancOk hastkUp1
            have h2 : evRows1.keys.card = evAddrs1.length := by rw [hevKeys1, List.toFinset_card_of_nodup hevNd1]
            have h3 := hm1.inv.bkt.owned_card_le
            omega
          have hs4Sz : s4.size ≤ frame.keys.card + 8 * nonFleet owned' resSet' slot' + fleetCap resSet' slot' + S.spaceC + 80 := hs3Sz
          refine ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', evRows', evAddrs', pend',
            resSet', slot', nodeArW', nodeOrder', liveNodes', _,
            hfull.mono le_rfl (by clear * - hsSzLe hs1Sz hs2Sz hs3Sz hs4Sz har18 hnf1 hnfLe' hcap1 hcapLe'; omega),
            ?_, hth, hdisE'_O', hdisE'_F, hdisO'_F, hevKeys', hevNd', hevLen',
            hevQ', hevsOk', hevParInit', hevParLast', hpendTwo', hpendTopIff', hmid', hiso', heNil',
            by omega, by omega, hcred'.trans hcred1, ht5, ht1213, fun k hk => ?_⟩
          · dsimp only [AscentPath.replay, BTree.Growth.map]
            have hstepW : (S.rate + 1400) * rep1.time + 28 ≤ (S.rate + 1420) * (rep1.time + 21) := by
              have h1 : (S.rate + 1400) * rep1.time ≤ (S.rate + 1420) * rep1.time := Nat.mul_le_mul_right _ (by omega)
              have h2 : 28 ≤ (S.rate + 1420) * 21 := by clear * -; omega
              rw [Nat.mul_add]; clear * - h1 h2; omega
            dsimp only [b1, rep1, ws'] at hwRest hstepW ⊢
            rw [Nat.mul_add]; clear * - hcost1 hw3 hwRest hstepW; omega
          · have hne : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 8 ∧ k ≠ 11 ∧ k ≠ 15 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
            exact (htKeep k hk).trans ((hs4Keep k hne.2.2.2.1).trans
              ((hs3Keep k (by rcases hk with rfl | rfl | rfl | rfl <;> simp)).trans
                (hs1Keep k hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2)))

theorem safe_putAscend_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned stkRows frame
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {hRoot rootPar g : ℕ} {leaf : RecordKeys.Tree 0} {tRoot : RecordKeys.Tree hRoot}
    {path : AscentPath 0 leaf hRoot tRoot} {b : RecordKeys.Batch 0} {ws : List RecordKeys.Site}
    {extents0 : ℕ → RecordKeys.Site}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = stkRows ∪ (owned ∪ frame))
    (hdisSO : stkRows.Disjoint owned) (hdisSF : stkRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hbEvs : b.events = [])
    (hm : SafeMid S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
      path b (RecordKeys.publish extents0 ws))
    (hiso : PagesIsolated addr pgSlot owned resSet slot liveNodes)
    (hastk : AscentStack addr pgSlot tickets stkRows (s.reg (nR S 11)) path)
    (hg1 : 1 ≤ g)
    (heNil : ∀ k ref i, e k ref i = .nil)
    (r5 : s.reg (nR S 5) = nodeArW)
    (r9 : s.reg (nR S 9) = .scalar (g : ℝ))
    (r1213 : match b.result with
     | .one a => s.reg (nR S 12) = .ptr (addr a.1) ∧ s.reg (nR S 13) = .nil
     | .two a b2 => s.reg (nR S 12) = .ptr (addr a.1) ∧ s.reg (nR S 13) = .ptr (addr b2.1))
    (r14 : s.reg (nR S 14) = .nil)
    (r16 : s.reg (nR S 16) = .nil)
    (r19 : s.reg (nR S 19) = .nil) :
    let rep := path.replay g rootPar b ws
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory) (e' : Registry.Native.Extra)
      (addr' loExt' hiExt' : ℕ → ℕ) (pgSlot' : ℕ → PageSlot) (owned' evRows' : Rows 12)
      (evAddrs' : List ℕ) (pend' : Bool) (resSet' : Finset ℕ) (slot' : ℕ → Slot S)
      (nodeArW' : Word) (nodeOrder' liveNodes' : List ℕ) (work : ℕ),
      (putAscend S).Runs s t work
        (frame.keys.card + 8 * nonFleet owned' resSet' slot' + fleetCap resSet' slot' + S.spaceC + 80) ∧
      work ≤ (S.rate + 1420) * rep.time + 5 ∧
      t.heap = evRows' ∪ (owned' ∪ frame) ∧
      evRows'.Disjoint owned' ∧ evRows'.Disjoint frame ∧ owned'.Disjoint frame ∧
      evRows'.keys = evAddrs'.toFinset ∧ evAddrs'.Nodup ∧
      evAddrs'.length ≤ nonFleet owned' resSet' slot' ∧
      EventQueue c' loExt' hiExt' evRows' pend' (t.reg (nR S 16)) (t.reg (nR S 14))
        rep.ret.1.events.reverse evAddrs' ∧
      EventsOk liveNodes' (growthNodes hRoot rep.ret.1.result) rootPar pend'
        loExt' hiExt' tag tickets owned' rep.ret.1.events.reverse ∧
      (∀ ev ∈ (if pend' then rep.ret.1.events.reverse.dropLast else rep.ret.1.events.reverse),
        ev.parent ∈ liveNodes') ∧
      (pend' = true → ∀ evLast, rep.ret.1.events.reverse.getLast? = some evLast → evLast.parent = rootPar) ∧
      (pend' = true → (∃ a b2, rep.ret.1.result = .two a b2) ∧ rep.ret.1.events ≠ []) ∧
      ((∃ a b2, rep.ret.1.result = .two a b2) → (pend' = true ↔ rep.ret.1.events ≠ [])) ∧
      SafeMid S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet' lineSet slot' nodeArW' lineArW nodeOrder' lineOrder db bounds liveNodes' rootPar
        (AscentPath.top (t := tRoot)) rep.ret.1 (RecordKeys.publish extents0 rep.ret.2) ∧
      PagesIsolated addr' pgSlot' owned' resSet' slot' liveNodes' ∧
      (∀ k ref i, e' k ref i = .nil) ∧
      nonFleet owned resSet slot ≤ nonFleet owned' resSet' slot' ∧
      fleetCap resSet slot ≤ fleetCap resSet' slot' ∧
      fleetCredit resSet' slot' = fleetCredit resSet slot ∧
      t.reg (nR S 5) = nodeArW' ∧
      (match rep.ret.1.result with
       | .one a => t.reg (nR S 12) = .ptr (addr' (nodeId hRoot a)) ∧ t.reg (nR S 13) = .nil
       | .two a b2 => t.reg (nR S 12) = .ptr (addr' (nodeId hRoot a)) ∧ t.reg (nR S 13) = .ptr (addr' (nodeId hRoot b2))) ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  have step1 := setFlag_runs S (nR S 11) (nR S 19) (nR S 8) s r19
  let s1 := s.put (nR S 8) (if s.reg (nR S 11) = .nil then .scalar 1 else .nil)
  have hs1Keep : ∀ k : Fin 20, k ≠ 8 → s1.reg (nR S k) = s.reg (nR S k) := fun k hk => by
    simp [s1, Store.put, nR_eq_iff, hk]
  have hs1Heap : s1.heap = stkRows ∪ (∅ ∪ (owned ∪ frame)) := by rw [Finmap.empty_union]; exact hheap
  have hdisE : ∀ r : Rows 12, (∅ : Rows 12).Disjoint r := fun _ _ h => by cases h
  have hdisSE : stkRows.Disjoint (∅ : Rows 12) := fun _ _ h => by cases h
  obtain ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', evRows', evAddrs', pend',
      resSet', slot', nodeArW', nodeOrder', liveNodes', wL, runL, hwL, hth, hdisEO', hdisEF', hdisOF',
      hevKeys', hevNd', hevLen', hevQ', hevsOk', hevParInit', hevParLast', hpendTwo', hpendTopIff',
      hmid', hiso', heNil', hnf', hcap', hcred', ht5, ht1213, htKeep⟩ :=
    safe_putAscendLoop_runs S path (evRows := ∅) (evAddrs := []) (pend := false) s1
      hs1Heap hdisSE hdisSO hdisSF (hdisE _) (hdisE _) hdisOF (by simp) List.nodup_nil (Nat.zero_le _)
      (by rw [hbEvs, hs1Keep 16 (by decide), hs1Keep 14 (by decide), r16, r14]; exact EventQueue.empty)
      (by rw [hbEvs]; intro _ h; cases h)
      (by rw [hbEvs]; intro _ h; cases h)
      (fun h => by cases h) (fun _ => rfl) (fun h => by cases h)
      (fun _ _ => by simp [hbEvs])
      hm hiso (by rw [hs1Keep 11 (by decide)]; exact hastk) hg1 heNil
      ((hs1Keep 5 (by decide)).trans r5) (by rw [hs1Keep 11 (by decide)]; simp [s1, Store.put])
      ((hs1Keep 9 (by decide)).trans r9)
      (by cases hr : b.result with
        | one a => rw [hr] at r1213; exact ⟨(hs1Keep 12 (by decide)).trans r1213.1, (hs1Keep 13 (by decide)).trans r1213.2⟩
        | two a b2 => rw [hr] at r1213; exact ⟨(hs1Keep 12 (by decide)).trans r1213.1, (hs1Keep 13 (by decide)).trans r1213.2⟩)
      ((hs1Keep 19 (by decide)).trans r19)
  have htot := Routine.seq_runs (nR S 17) step1 runL
  have hs0Sz : s.size ≤ frame.keys.card + 8 * nonFleet owned' resSet' slot' + fleetCap resSet' slot' + S.spaceC + 80 := by
    show s.heap.keys.card ≤ _
    rw [hheap, rows_union_card (rows_disj_union_right.mpr ⟨hdisSO, hdisSF⟩), rows_union_card hdisOF]
    have h1 := safe_ascentStack_card_le_nonFleet hm.inv
      (fun v hv => List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr hv)))
      hm.outsideNd hm.ancOk hastk
    have h2 := hm.inv.bkt.owned_card_le
    omega
  refine ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', evRows', evAddrs', pend',
    resSet', slot', nodeArW', nodeOrder', liveNodes', _,
    htot.mono le_rfl (by clear * - hs0Sz; omega), by omega, hth, hdisEO', hdisEF', hdisOF',
    hevKeys', hevNd', hevLen', hevQ', hevsOk', hevParInit', hevParLast',
    hpendTwo', hpendTopIff', hmid', hiso', heNil', hnf', hcap', hcred', ht5, ht1213,
    fun k hk => (htKeep k hk).trans (hs1Keep k (by rcases hk with rfl | rfl | rfl | rfl <;> decide))⟩

end DCH.Unified.Bootstrap.PolyNav
