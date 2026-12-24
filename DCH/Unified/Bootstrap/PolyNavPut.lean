module

public import DCH.Unified.Bootstrap.PolyNavPutTwo
import Mathlib.Tactic

/-! Complete B-tree key insertion (`polyNavPut S`) and full `RecordKeys.insertKey`
(`polyNavInsertKey S`) for `PolyNav`:
- `putAscend S`: bottom-up ascent loop unwinding `AscentStack`, dispatching between
  `putAscendOne S` and `putAscendTwo S` with hardware `.release` of every stack frame;
- `putRootFinish S`: handles single-root vs root-split (building a 2-child `PageAt12` via
  `makeTip12` + `makeFork12`, calling `allocDirNode S`, and patching the pending root parent
  in `EventQueue`);
- `polyNavPut S`: full `RecordKeys.put g x m.tree` with exact `NavRep S`, `rootPageLinked`,
  `treeValidKeys`, `PagesIsolated`, `EventChain`, and `hevsOk`;
- `polyNavInsertKey S`: composes `polyNavPut S` + `polyNavSplits S` (releasing 100% of
  `evRows`) in `NavRegs S + 4` registers to realize `RecordKeys.insertKey` cleanly. -/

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

section PutHelpers
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

theorem writeRoots_eq_append (h : ℕ) (v : BTree.Growth (RecordKeys.Tree h)) (ws : List RecordKeys.Site) :
    RecordKeys.writeRoots h v ws = RecordKeys.writeRoots h v [] ++ ws := by
  cases v <;> rfl

/-- Tight bound `18 * (st.arity + 1) ≤ 3 * nonFleet + 30` for any live internal node `u`. -/
theorem arity_mul18_le_nonFleet {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {h u : ℕ} {st : RecordKeys.Store (RecordKeys.Tree h)}
    (hst : StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes)
    (hu : u ∈ liveNodes)
    (har : st.arity = (pageItems st.dir).length)
    (hpgAt : PageAt12 (fun ch => addr (nodeId h ch)) tickets (pgSlot u).rows st.dir
      (pgSlot u).root (pgSlot u).arenaW (pgSlot u).arenaList) :
    18 * (st.arity + 1) ≤ 3 * nonFleet owned resSet slot + 30 := by
  have hc := pageAt12_card_eq hpgAt
  rw [← har] at hc
  have hsub : (pgSlot u).rows.keys ⊆ owned.keys \ fleetKeys resSet slot := fun x hx => by
    rw [hst.ownedPartition]
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hu, Finset.mem_union_right _ hx⟩)))
  have hle : (pgSlot u).rows.keys.card ≤ nonFleet owned resSet slot := Finset.card_le_card hsub
  omega

/-- Number of live nodes is at most `nonFleet` (each live node owns its header cell `addr u`). -/
theorem liveNodes_card_le_nonFleet {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m}
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m) :
    (rootNodes m.tree.root).toFinset.card ≤ nonFleet owned resSet slot := by
  have hinj : Set.InjOn addr ((rootNodes m.tree.root).toFinset : Set ℕ) := fun u hu v hv eq =>
    hn.bkt.pageInj u v ((hn.liveHeads u).mpr (List.mem_toFinset.mp hu))
      ((hn.liveHeads v).mpr (List.mem_toFinset.mp hv)) eq
  rw [← Finset.card_image_of_injOn hinj]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  rw [hn.ownedPartition]
  exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨u, hu, by simp [nodeOwnKeys]⟩)))

/-- With the same database, only the per-node capacity charge can increase. -/
theorem fleetCap_balance_of_same_db {S : PhysSecondary hp X}
    {c c' e e' addr addr' loExt loExt' hiExt hiExt' loBnd hiBnd tkAddr pgSlot pgSlot' point tag
      tickets owned owned' resSet resSet' lineSet slot slot' rootW rootW' nodeArW nodeArW'
      lineArW nodeOrder nodeOrder' lineOrder m tree'}
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hn' : NavRep S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
      resSet' lineSet slot' rootW' nodeArW' lineArW nodeOrder' lineOrder { m with tree := tree' }) :
    fleetCap resSet' slot' + S.spaceC * (rootNodes m.tree.root).toFinset.card ≤
      fleetCap resSet slot + S.spaceC * (rootNodes tree'.root).toFinset.card := by
  have h1 := fleetCap_eq_history hn.bkt (rootNodes m.tree.root).toFinset hn.resEq
    (fun u hu => (hn.liveHeads u).mpr (List.mem_toFinset.mp hu))
  have h2 := fleetCap_eq_history hn'.bkt (rootNodes tree'.root).toFinset hn'.resEq
    (fun u hu => (hn'.liveHeads u).mpr (List.mem_toFinset.mp hu))
  have hhist : fleetHistory (rootNodes tree'.root).toFinset m.db ≤
      fleetHistory (rootNodes m.tree.root).toFinset m.db := by
    unfold fleetHistory
    have hsplit :
        ∑ u ∈ (rootNodes tree'.root).toFinset, (m.db.heaps u).epoch.history =
        ∑ u ∈ (rootNodes tree'.root).toFinset ∩ (rootNodes m.tree.root).toFinset,
          (m.db.heaps u).epoch.history := by
      refine (Finset.sum_subset Finset.inter_subset_left fun u hu hnot => ?_).symm
      have huNotOld : u ∉ rootNodes m.tree.root := fun hm =>
        hnot (Finset.mem_inter.mpr ⟨hu, List.mem_toFinset.mpr hm⟩)
      rw [hn.freshEmpty u huNotOld]
      rfl
    rw [hsplit]
    exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have hm := Nat.mul_le_mul_left S.spaceC hhist
  rw [h1, h2]; dsimp only; clear * - hm; omega

theorem fleetCap_le_of_same_db {S : PhysSecondary hp X}
    {c c' e e' addr addr' loExt loExt' hiExt hiExt' loBnd hiBnd tkAddr pgSlot pgSlot' point tag
      tickets owned owned' resSet resSet' lineSet slot slot' rootW rootW' nodeArW nodeArW'
      lineArW nodeOrder nodeOrder' lineOrder m tree'}
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hn' : NavRep S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
      resSet' lineSet slot' rootW' nodeArW' lineArW nodeOrder' lineOrder { m with tree := tree' }) :
    fleetCap resSet' slot' ≤ fleetCap resSet slot + S.spaceC * nonFleet owned' resSet' slot' := by
  have h := fleetCap_balance_of_same_db hn hn'
  have hm := Nat.mul_le_mul_left S.spaceC (liveNodes_card_le_nonFleet hn')
  dsimp only at hm
  clear * - h hm; omega

end PutHelpers

/-! ### 1. `putAscend S`: Bottom-Up Ascent Loop Unwinding `AscentStack` -/

section PutAscend
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Single iteration of `putAscend`: pops one stack frame `sf`, hardware-`.release`s `sf`,
dispatches between `putAscendOne S` (`nR 13 = .nil`) and `putAscendTwo S` (`nR 13 ≠ .nil`),
and refreshes the loop flag `nR 8 := (nR 11 == .nil)`. -/
def putAscendBody (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((ops [.assignment (.copy (nR S 11) (nR S 2)),
           .read (nR S 2) 0 (nR S 15),
           .read (nR S 2) 1 (nR S 0),
           .read (nR S 2) 2 (nR S 1),
           .read (nR S 2) 3 (nR S 11)] : Script (NavRegs S) 12).code (nR S 17))
  (.seq (nR S 17) (Barrier.freeReg (nR S 2))
  (.seq (nR S 17)
    (.branch (.equal (nR S 13) (nR S 19))
      (putAscendOne S)
      (putAscendTwo S))
    (setFlag S (nR S 11) (nR S 19) (nR S 8))))

/-- Complete bottom-up ascent loop from `(h, cur)` to `(hRoot, tRoot)`. -/
def putAscend (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17) (setFlag S (nR S 11) (nR S 19) (nR S 8))
    (.repeatWhile (.equal (nR S 8) (nR S 19)) (nR S 17) (putAscendBody S))

private theorem putAscendLoop_runs (S : PhysSecondary hp X)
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
      MidNavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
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
        MidNavRep S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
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
    -- Unpack `AscentStack.step`
    generalize hw11 : s.reg (nR S 11) = w11 at hastk
    cases hastk with
    | @step _ _ _ _ _ _ _ _ _ _ sf tipNd tipSet sfRow pgStkRows restStkRows pgStkW prevSfW pgStkAddrs
        hsfRow hsfDisPg hsfDisRest hdisPgRest hpgStkKeys htip hpgStk hastkUp =>
      have hr11 : s.reg (nR S 11) = .ptr sf := hw11
      have hcond : (Comparison.equal (nR S 8) (nR S 19)).target s = some true := by
        simp [Comparison.target, r8, hr11, r19]
      -- Size bound on `s`
      have hstkCard : (Finmap.singleton sf sfRow ∪ (pgStkRows ∪ restStkRows)).keys.card ≤ nonFleet owned resSet slot :=
        ascentStack_card_le_nonFleet hm.inv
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
      -- Step 1: pop `sf` fields into `nR 2, 15, 0, 1, 11`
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
      -- Step 2: hardware-`.release` `sf` (`nR 2`)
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
      -- Step 3: dispatch on `b.result` (`.one` vs `.two`)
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
            putAscendOne_runs S (g := g) s2 hs2Heap hdisPgRest hdisPS_E hdisPS_O hdisPS_F
              hdisR_O hdisEO hdisOF hpgStkKeys htip hpgStk hm hiso
              (by simp [s2, s1, Store.put, nR_eq_iff])
              (by simp [s2, s1, Store.put, nR_eq_iff])
              ((hs1Keep 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans r1213.1)
              (by simp [s2, s1, Store.put, nR_eq_iff])
              hs2_19
          -- Step 4: `setFlag` (`nR 8`)
          have hs3_19 : s3.reg (nR S 19) = .nil := (hs3Keep 19 (by simp)).trans hs2_19
          have hs3_11 : s3.reg (nR S 11) = prevSfW := (hs3Keep 11 (by simp)).trans (by simp [s2, s1, Store.put])
          let s4 := s3.put (nR S 8) (if s3.reg (nR S 11) = .nil then .scalar 1 else .nil)
          have step4 := setFlag_runs S (nR S 11) (nR S 19) (nR S 8) s3 hs3_19
          have hbody : (putAscendBody S).Runs s s4 _ _ :=
            Routine.seq_runs (nR S 17) step1
            (Routine.seq_runs (nR S 17) step2
            (Routine.seq_runs (nR S 17) (Routine.branch_runs hbr step3) step4))
          -- Prepare IH on `up`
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
            putAscendTwo_runs S s2 hs2Heap hdisPgRest hdisPS_E hdisPS_O hdisPS_F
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
          -- Step 4: `setFlag` (`nR 8`)
          have hs3_19 : s3.reg (nR S 19) = .nil := (hs3Keep 19 (by simp)).trans hs2_19
          have hs3_11 : s3.reg (nR S 11) = prevSfW := (hs3Keep 11 (by simp)).trans hs2_11
          let s4 := s3.put (nR S 8) (if s3.reg (nR S 11) = .nil then .scalar 1 else .nil)
          have step4 := setFlag_runs S (nR S 11) (nR S 19) (nR S 8) s3 hs3_19
          have hbody : (putAscendBody S).Runs s s4 _ _ :=
            Routine.seq_runs (nR S 17) step1
            (Routine.seq_runs (nR S 17) step2
            (Routine.seq_runs (nR S 17) (Routine.branch_runs hbr step3) step4))
          -- Prepare IH invariants on `up`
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
            -- Actually easier: `liveNodes1` contains `u`, `up.outsideNodes`, and all sibling/growth nodes!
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
            arity_mul18_le_nonFleet hm.inv (List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr List.mem_cons_self)))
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
              ascentStack_card_le_nonFleet hm1.inv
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

theorem putAscend_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned stkRows frame
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {hRoot rootPar g : ℕ} {leaf : RecordKeys.Tree 0} {tRoot : RecordKeys.Tree hRoot}
    {path : AscentPath 0 leaf hRoot tRoot} {b : RecordKeys.Batch 0} {ws : List RecordKeys.Site}
    {extents0 : ℕ → RecordKeys.Site}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = stkRows ∪ (owned ∪ frame))
    (hdisSO : stkRows.Disjoint owned) (hdisSF : stkRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hbEvs : b.events = [])
    (hm : MidNavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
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
      MidNavRep S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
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
    putAscendLoop_runs S path (evRows := ∅) (evAddrs := []) (pend := false) s1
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
    have h1 := ascentStack_card_le_nonFleet hm.inv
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

end PutAscend

/-! ### 2. `putRootFinish S`: Final Root Handling & Pending Event Patching -/

section PutRootFinish
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Build a fresh 2-child `PageAt12` for `RecordKeys.Page.link (.tip (entry hRoot a)) (.tip (entry hRoot b2))`
with hardware `.release` of the two temporary item cells. -/
def putRootBuildPage (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17) (Barrier.allocReg (nR S 6))
  (.seq (nR S 17) (Barrier.allocReg (nR S 7))
  (.seq (nR S 17)
    ((ops [.write (nR S 6) 0 (nR S 12),
           .read (nR S 12) 5 (nR S 2),
           .write (nR S 6) 1 (nR S 2),
           .read (nR S 12) 6 (nR S 2),
           .write (nR S 6) 2 (nR S 2),
           .write (nR S 7) 0 (nR S 13),
           .read (nR S 13) 5 (nR S 2),
           .write (nR S 7) 1 (nR S 2),
           .read (nR S 13) 6 (nR S 2),
           .write (nR S 7) 2 (nR S 2),
           .assignment (.copy (nR S 6) (embPage S (pReg 0))),
           .assignment (.clear (embPage S (pReg 15))),
           .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).code (nR S 17))
  (.seq (nR S 17) (RegisterMap.program makeTip12 (embPage S))
  (.seq (nR S 17)
    ((ops [.assignment (.copy (embPage S (pReg 0)) (nR S 8)),
           .assignment (.copy (nR S 7) (embPage S (pReg 0)))] : Script (NavRegs S) 12).code (nR S 17))
  (.seq (nR S 17) (RegisterMap.program makeTip12 (embPage S))
  (.seq (nR S 17)
    ((ops [.assignment (.copy (embPage S (pReg 0)) (embPage S (pReg 1))),
           .assignment (.copy (nR S 8) (embPage S (pReg 0)))] : Script (NavRegs S) 12).code (nR S 17))
  (.seq (nR S 17) (RegisterMap.program makeFork12 (embPage S))
  (.seq (nR S 17) (Barrier.freeReg (nR S 6))
    (Barrier.freeReg (nR S 7))))))))))

/-- Root-split handler (`b.result = .two a b2`): runs `putRootBuildPage S`, allocates the new
root directory node `rootPar` via `allocDirNode S`, and patches `evTail[2] := rNewRoot[8]` if
`nR 14 ≠ .nil`. -/
def putRootFinishTwo (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17) (putRootBuildPage S)
  (.seq (nR S 17)
    ((ops [.read (embPage S (pReg 0)) 4 (nR S 0),
           .read (embPage S (pReg 0)) 5 (nR S 1),
           .assignment (.copy (embPage S (pReg 0)) (nR S 2)),
           .assignment (.copy (embPage S (pReg 15)) (nR S 3)),
           .assignment (.constant 2 (nR S 4))] : Script (NavRegs S) 12).code (nR S 17))
  (.seq (nR S 17) (allocDirNode S)
  (.seq (nR S 17)
    (.branch (.equal (nR S 14) (nR S 19))
      ((ops [] : Script (NavRegs S) 12).code (nR S 17))
      ((ops [.read (nR S 6) 8 (nR S 0),
             .write (nR S 14) 2 (nR S 0)] : Script (NavRegs S) 12).code (nR S 17)))
    ((assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).code (nR S 17)))))

/-- Complete root finish routine dispatching between single root (`nR 13 = .nil`) and root split. -/
def putRootFinish (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .branch (.equal (nR S 13) (nR S 19))
    ((assign (.copy (nR S 12) (nR S 15)) : Script (NavRegs S) 12).code (nR S 17))
    (putRootFinishTwo S)

private theorem putRootBuildPage_runs (S : PhysSecondary hp X)
    {c : Registry.Native.Directory} {addr loExt hiExt : ℕ → ℕ} {tickets owned evRows frame : Rows 12}
    {hRoot : ℕ} {a b2 : RecordKeys.Tree hRoot}
    {dirA pgA dirB pgB : Word} {arA arB : ℕ}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = evRows ∪ (owned ∪ frame))
    (hdisEO : evRows.Disjoint owned) (hdisEF : evRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (htkSub : ∀ i r, tickets.lookup i = some r → owned.lookup i = some r)
    (hnA : NodeAt12 c addr loExt hiExt tickets owned (nodeId hRoot a) dirA pgA arA
      (RecordKeys.entry hRoot a).lo (RecordKeys.entry hRoot a).hi)
    (hnB : NodeAt12 c addr loExt hiExt tickets owned (nodeId hRoot b2) dirB pgB arB
      (RecordKeys.entry hRoot b2).lo (RecordKeys.entry hRoot b2).hi)
    (r12 : s.reg (nR S 12) = .ptr (addr (nodeId hRoot a)))
    (r13 : s.reg (nR S 13) = .ptr (addr (nodeId hRoot b2)))
    (r19 : s.reg (nR S 19) = .nil) :
    ∃ (t : Store (NavRegs S) 12) (pgRoot : Rows 12) (ndF : ℕ) (arenaRoot : List ℕ) (work : ℕ),
      (putRootBuildPage S).Runs s t work (s.size + 13) ∧
      work ≤ 450 ∧
      t.heap = (pgRoot ∪ owned) ∪ (evRows ∪ frame) ∧
      pgRoot.Disjoint evRows ∧ pgRoot.Disjoint owned ∧ pgRoot.Disjoint frame ∧
      t.size = s.size + 11 ∧
      PageAt12 (fun ch => addr (nodeId hRoot ch)) tickets pgRoot
        (RecordKeys.Page.link (.tip (RecordKeys.entry hRoot a)) (.tip (RecordKeys.entry hRoot b2)))
        ndF (.ptr ndF) arenaRoot ∧
      t.reg (embPage S (pReg 0)) = .ptr ndF ∧
      t.reg (embPage S (pReg 15)) = .ptr ndF ∧
      (∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 14 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
        t.reg (nR S k) = s.reg (nR S k)) := by
  obtain ⟨aRow0, haRd, _, _, _, ha5, ha6, _, _, _, _⟩ := hnA.hdr
  obtain ⟨bRow0, hbRd, _, _, _, hb5, hb6, _, _, _, _⟩ := hnB.hdr
  -- Steps 1 & 2: allocate `aCell` (`nR 6`) and `bCell` (`nR 7`)
  let aCell := s.heap.keys.sup Nat.succ
  have haFresh : aCell ∉ s.heap.keys := fun m => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) m)
  let s1 : Store (NavRegs S) 12 := ⟨Function.update s.reg (nR S 6) (.ptr aCell), s.heap.insert aCell (fun _ => .nil)⟩
  have step1 : (Barrier.allocReg (nR S 6)).Runs s s1 1 (s.size + 1) := Barrier.allocReg_runs s (nR S 6)
  have hs1Sz : s1.size = s.size + 1 := by
    show (s.heap.insert aCell _).keys.card = s.heap.keys.card + 1
    rw [rows_keys_insert, Finset.card_insert_of_notMem haFresh]
  let bCell := s1.heap.keys.sup Nat.succ
  have hbFresh1 : bCell ∉ s1.heap.keys := fun m => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) m)
  have hbNeA : bCell ≠ aCell := fun eq => hbFresh1 (eq ▸ by show aCell ∈ (s.heap.insert aCell _).keys; rw [rows_keys_insert]; exact Finset.mem_insert_self ..)
  have hbFresh : bCell ∉ s.heap.keys := fun m => hbFresh1 (by show bCell ∈ (s.heap.insert aCell _).keys; rw [rows_keys_insert]; exact Finset.mem_insert_of_mem m)
  let s2 : Store (NavRegs S) 12 := ⟨Function.update s1.reg (nR S 7) (.ptr bCell), s1.heap.insert bCell (fun _ => .nil)⟩
  have step2 : (Barrier.allocReg (nR S 7)).Runs s1 s2 1 (s1.size + 1) := Barrier.allocReg_runs s1 (nR S 7)
  have hs2Sz : s2.size = s.size + 2 := by
    show (s1.heap.insert bCell _).keys.card = s.heap.keys.card + 2
    rw [rows_keys_insert, Finset.card_insert_of_notMem hbFresh1]; exact congrArg (· + 1) hs1Sz
  -- Step 3: populate `aCell[0..2]`, `bCell[0..2]` and `embPage S`
  have hOInS : ∀ x r, owned.lookup x = some r → s.heap.lookup x = some r := fun x r rd => by
    have hm0 := Finmap.mem_of_lookup_eq_some rd
    rw [hheap, Finmap.lookup_union_right (fun m => hdisEO x m hm0), Finmap.lookup_union_left hm0, rd]
  have hOInAB : ∀ rA rB x r, owned.lookup x = some r →
      ((s.heap.insert aCell rA).insert bCell rB).lookup x = some r := fun rA rB x r rd => by
    have hxS : x ∈ s.heap.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (hOInS x r rd))
    have hneB : x ≠ bCell := fun eq => hbFresh (eq ▸ hxS)
    have hneA : x ≠ aCell := fun eq => haFresh (eq ▸ hxS)
    rw [Finmap.lookup_insert_of_ne _ hneB, Finmap.lookup_insert_of_ne _ hneA, hOInS x r rd]
  let aRowC : Fin 12 → Word :=
    Function.update (Function.update (Function.update (fun _ => .nil) 0 (.ptr (addr (nodeId hRoot a)))) 1
      (.ptr (loExt (nodeId hRoot a)))) 2 (.ptr (hiExt (nodeId hRoot a)))
  let bRowC : Fin 12 → Word :=
    Function.update (Function.update (Function.update (fun _ => .nil) 0 (.ptr (addr (nodeId hRoot b2)))) 1
      (.ptr (loExt (nodeId hRoot b2)))) 2 (.ptr (hiExt (nodeId hRoot b2)))
  let reg3 : Fin (NavRegs S) → Word :=
    (((Function.update s2.reg (nR S 2) (.ptr (hiExt (nodeId hRoot b2))))
      |> fun r => Function.update r (embPage S (pReg 0)) (.ptr aCell))
      |> fun r => Function.update r (embPage S (pReg 15)) .nil)
      |> fun r => Function.update r (embPage S (pReg 19)) .nil
  let s3 : Store (NavRegs S) 12 := ⟨reg3, (s.heap.insert aCell aRowC).insert bCell bRowC⟩
  have hev3 : (ops [.write (nR S 6) 0 (nR S 12),
           .read (nR S 12) 5 (nR S 2),
           .write (nR S 6) 1 (nR S 2),
           .read (nR S 12) 6 (nR S 2),
           .write (nR S 6) 2 (nR S 2),
           .write (nR S 7) 0 (nR S 13),
           .read (nR S 13) 5 (nR S 2),
           .write (nR S 7) 1 (nR S 2),
           .read (nR S 13) 6 (nR S 2),
           .write (nR S 7) 2 (nR S 2),
           .assignment (.copy (nR S 6) (embPage S (pReg 0))),
           .assignment (.clear (embPage S (pReg 15))),
           .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).exec s2 = some s3 := by
    have hinsComm : ∀ (h0 : Rows 12) rA rB, (h0.insert aCell rA).insert bCell rB = (h0.insert bCell rB).insert aCell rA := fun h0 rA rB => by
      apply Finmap.ext_lookup; intro x
      by_cases hxb : x = bCell
      · subst hxb; rw [Finmap.lookup_insert, Finmap.lookup_insert_of_ne _ hbNeA, Finmap.lookup_insert]
      · by_cases hxa : x = aCell
        · subst hxa; rw [Finmap.lookup_insert_of_ne _ hxb, Finmap.lookup_insert, Finmap.lookup_insert]
        · rw [Finmap.lookup_insert_of_ne _ hxb, Finmap.lookup_insert_of_ne _ hxa,
            Finmap.lookup_insert_of_ne _ hxa, Finmap.lookup_insert_of_ne _ hxb]
    have hrdA1 : ∀ rA, ((s.heap.insert aCell rA).insert bCell (fun _ => .nil)).lookup (addr (nodeId hRoot a)) = some aRow0 :=
      fun rA => hOInAB rA _ _ _ haRd
    have hrdB1 : ∀ rB, ((s.heap.insert aCell aRowC).insert bCell rB).lookup (addr (nodeId hRoot b2)) = some bRow0 :=
      fun rB => hOInAB aRowC rB _ _ hbRd
    have h1 : ∀ rA, ((s.heap.insert aCell (fun _ => .nil)).insert bCell (fun _ => .nil)).insert aCell rA =
        (s.heap.insert aCell rA).insert bCell (fun _ => .nil) := fun rA => by
      rw [hinsComm, Finmap.insert_insert, hinsComm]
    have h2 : ∀ rA1 rA2, ((s.heap.insert aCell rA1).insert bCell (fun _ => .nil)).insert aCell rA2 =
        (s.heap.insert aCell rA2).insert bCell (fun _ => .nil) := fun rA1 rA2 => by
      rw [hinsComm, Finmap.insert_insert, hinsComm]
    have hs2_6 : s2.reg (nR S 6) = .ptr aCell := by simp [s2, s1, nR_eq_iff]
    have hs2_7 : s2.reg (nR S 7) = .ptr bCell := by simp [s2]
    have hs2_12 : s2.reg (nR S 12) = .ptr (addr (nodeId hRoot a)) := by simp [s2, s1, nR_eq_iff, r12]
    have hs2_13 : s2.reg (nR S 13) = .ptr (addr (nodeId hRoot b2)) := by simp [s2, s1, nR_eq_iff, r13]
    have hs2_19 : s2.reg (nR S 19) = .nil := by simp [s2, s1, nR_eq_iff, r19]
    have hs2H : s2.heap = (s.heap.insert aCell (fun _ => .nil)).insert bCell (fun _ => .nil) := rfl
    have hlkA0 : ∀ rA, ((s.heap.insert aCell rA).insert bCell (fun _ => .nil)).lookup aCell = some rA := fun rA => by
      rw [Finmap.lookup_insert_of_ne _ hbNeA.symm, Finmap.lookup_insert]
    simp only [ops, Script.exec, Atom.exec, Assignment.eval, Store.put]
    simp [hs2H, hs2_6, hs2_7, hs2_12, hs2_13, hs2_19, nR_eq_iff, nR_ne_embPage,
      hlkA0, h1, h2, hrdA1, hrdB1, ha5, ha6, hb5, hb6, Finmap.insert_insert, aRowC]
    simp [s3, reg3, aRowC, bRowC]
  have step3 := ((ops _).sound (nR S 17) hev3).1
  have hcost3 : (ops [.write (nR S 6) 0 (nR S 12),
           .read (nR S 12) 5 (nR S 2),
           .write (nR S 6) 1 (nR S 2),
           .read (nR S 12) 6 (nR S 2),
           .write (nR S 6) 2 (nR S 2),
           .write (nR S 7) 0 (nR S 13),
           .read (nR S 13) 5 (nR S 2),
           .write (nR S 7) 1 (nR S 2),
           .read (nR S 13) 6 (nR S 2),
           .write (nR S 7) 2 (nR S 2),
           .assignment (.copy (nR S 6) (embPage S (pReg 0))),
           .assignment (.clear (embPage S (pReg 15))),
           .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).cost ≤ 26 := by simp [ops, Script.cost]
  have hs3Sz : s3.size = s.size + 2 := by
    show ((s.heap.insert aCell aRowC).insert bCell bRowC).keys.card = s.heap.keys.card + 2
    rw [rows_keys_insert, rows_keys_insert,
      Finset.card_insert_of_notMem (by simp [hbFresh, hbNeA]), Finset.card_insert_of_notMem haFresh]
  -- Prepare `framePg = abRows ∪ (evRows ∪ (owned ∪ frame))`
  let abRows : Rows 12 := Finmap.singleton bCell bRowC ∪ Finmap.singleton aCell aRowC
  let framePg : Rows 12 := abRows ∪ (evRows ∪ (owned ∪ frame))
  have hs3HeapPg : s3.heap = ∅ ∪ framePg := by
    rw [Finmap.empty_union]; show (s.heap.insert aCell aRowC).insert bCell bRowC = abRows ∪ (evRows ∪ (owned ∪ frame))
    apply Finmap.ext_lookup; intro x
    by_cases hxb : x = bCell
    · subst hxb
      rw [Finmap.lookup_insert,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some (Finmap.lookup_singleton_eq ..)))),
        Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some (Finmap.lookup_singleton_eq ..)), Finmap.lookup_singleton_eq]
    · by_cases hxa : x = aCell
      · subst hxa
        have hnaB : aCell ∉ (Finmap.singleton bCell bRowC : Rows 12) := fun m => hbNeA.symm (mem_singleton_eq m)
        rw [Finmap.lookup_insert_of_ne _ hbNeA.symm, Finmap.lookup_insert,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_of_lookup_eq_some (Finmap.lookup_singleton_eq ..)))),
          Finmap.lookup_union_right hnaB, Finmap.lookup_singleton_eq]
      · have hnotAB : x ∉ abRows := fun m => (Finmap.mem_union.mp m).elim
          (fun m1 => hxb (mem_singleton_eq m1)) (fun m2 => hxa (mem_singleton_eq m2))
        rw [Finmap.lookup_insert_of_ne _ hxb, Finmap.lookup_insert_of_ne _ hxa,
          Finmap.lookup_union_right hnotAB, hheap]
  have habNotS : ∀ x ∈ abRows, x ∉ s.heap := fun x hx hxs => by
    rcases Finmap.mem_union.mp hx with h1 | h2
    · exact hbFresh (mem_singleton_eq h1 ▸ Finmap.mem_keys.mpr hxs)
    · exact haFresh (mem_singleton_eq h2 ▸ Finmap.mem_keys.mpr hxs)
  have hOInFpg : ∀ x r, owned.lookup x = some r → framePg.lookup x = some r := fun x r rd => by
    have h1 := hOInS x r rd
    have hnotAB : x ∉ abRows := fun m => habNotS x m (Finmap.mem_of_lookup_eq_some h1)
    rw [Finmap.lookup_union_right hnotAB, ← hheap]; exact h1
  have haCellFpg : framePg.lookup aCell = some aRowC := by
    have hnaB : aCell ∉ (Finmap.singleton bCell bRowC : Rows 12) := fun m => hbNeA.symm (mem_singleton_eq m)
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_of_lookup_eq_some (Finmap.lookup_singleton_eq ..)))),
      Finmap.lookup_union_right hnaB, Finmap.lookup_singleton_eq]
  have hbCellFpg : framePg.lookup bCell = some bRowC := by
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some (Finmap.lookup_singleton_eq ..)))),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some (Finmap.lookup_singleton_eq ..)), Finmap.lookup_singleton_eq]
  have haLoFpg : KeyOwned12 tickets framePg (loExt (nodeId hRoot a)) (RecordKeys.entry hRoot a).lo := by
    have ⟨r0, rd0, _⟩ := hnA.loKey; exact hnA.loKey.mono ((hOInFpg _ _ rd0).trans rd0.symm)
  have haHiFpg : KeyOwned12 tickets framePg (hiExt (nodeId hRoot a)) (RecordKeys.entry hRoot a).hi := by
    have ⟨r0, rd0, _⟩ := hnA.hiKey; exact hnA.hiKey.mono ((hOInFpg _ _ rd0).trans rd0.symm)
  have hbLoFpg : KeyOwned12 tickets framePg (loExt (nodeId hRoot b2)) (RecordKeys.entry hRoot b2).lo := by
    have ⟨r0, rd0, _⟩ := hnB.loKey; exact hnB.loKey.mono ((hOInFpg _ _ rd0).trans rd0.symm)
  have hbHiFpg : KeyOwned12 tickets framePg (hiExt (nodeId hRoot b2)) (RecordKeys.entry hRoot b2).hi := by
    have ⟨r0, rd0, _⟩ := hnB.hiKey; exact hnB.hiKey.mono ((hOInFpg _ _ rd0).trans rd0.symm)
  -- Step 4: first `makeTip12` (`aCell`)
  obtain ⟨t4Sub, pg1, ndL, loL, hiL, run4Sub, ht4h, hdisP1_FP, hpg1Keys, hnd1, hsp1, hpt1, _, _,
      ht4_0, ht4_15, ht4_19, _, _, _⟩ :=
    makeTip12_runs (childAddr := fun ch => addr (nodeId hRoot ch)) (tickets := tickets) (pg := ∅) (frame := framePg)
      (e := RecordKeys.entry hRoot a) (itCell := aCell) (loSrc := loExt (nodeId hRoot a)) (hiSrc := hiExt (nodeId hRoot a))
      (arenaW := .nil) (arenaList := [])
      ⟨s3.reg ∘ embPage S, s3.heap⟩ hs3HeapPg (fun _ h => by cases h) (by simp) List.nodup_nil trivial rfl
      (by rw [hs3HeapPg, Finmap.empty_union]; exact haCellFpg) (by simp [aRowC, entry_data_eq]) (by simp [aRowC]) (by simp [aRowC])
      (by rw [hs3HeapPg, Finmap.empty_union]; exact haLoFpg) (by rw [hs3HeapPg, Finmap.empty_union]; exact haHiFpg)
      (by simp [s3, reg3, (embPage S).injective.eq_iff, pReg_ne (by decide : (0 : Fin 20) ≠ 19), pReg_ne (by decide : (0 : Fin 20) ≠ 15)])
      (by simp [s3, reg3, (embPage S).injective.eq_iff, pReg_ne (by decide : (15 : Fin 20) ≠ 19)])
      (by simp [s3, reg3])
  obtain ⟨s4, step4, hs4h, hs4Emb, hs4Out⟩ := regMap_emb_runs makeTip12 (embPage S) s3 run4Sub
  have hs4_nR : ∀ k : Fin 20, s4.reg (nR S k) = s3.reg (nR S k) := fun k =>
    hs4Out (nR S k) (fun ⟨j, hj⟩ => nR_ne_embPage S k j hj.symm)
  have hs4Sz : s4.size ≤ s.size + 5 := by have := step4.output_size; change s4.size ≤ s3.size + 3 at this; omega
  -- Step 5: save `ndL` into `nR 8`, load `bCell` into `embPage (pReg 0)`
  let s5 := (s4.put (nR S 8) (.ptr ndL)).put (embPage S (pReg 0)) (.ptr bCell)
  have hev5 : (ops [.assignment (.copy (embPage S (pReg 0)) (nR S 8)),
           .assignment (.copy (nR S 7) (embPage S (pReg 0)))] : Script (NavRegs S) 12).exec s4 = some s5 := by
    have hs4_7 : s4.reg (nR S 7) = .ptr bCell := by rw [hs4_nR 7]; simp [s3, reg3, s2, nR_ne_embPage, nR_eq_iff]
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs4Emb (pReg 0), ht4_0, hs4_7, nR_eq_iff, s5]
  have step5 := ((ops _).sound (nR S 17) hev5).1
  have hcost5 : (ops [.assignment (.copy (embPage S (pReg 0)) (nR S 8)),
           .assignment (.copy (nR S 7) (embPage S (pReg 0)))] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
  -- Step 6: second `makeTip12` (`bCell`)
  have hFPInPg1 : ∀ x r, framePg.lookup x = some r → (pg1 ∪ framePg).lookup x = some r := fun x r rd => by
    rw [Finmap.lookup_union_right (fun m => hdisP1_FP x m (Finmap.mem_of_lookup_eq_some rd)), rd]
  have hs5Heap : s5.heap = pg1 ∪ framePg := hs4h.trans ht4h
  have hbLo5 : KeyOwned12 tickets s5.heap (loExt (nodeId hRoot b2)) (RecordKeys.entry hRoot b2).lo := by
    rw [hs5Heap]; have ⟨r0, rd0, _⟩ := hbLoFpg; exact hbLoFpg.mono ((hFPInPg1 _ _ rd0).trans rd0.symm)
  have hbHi5 : KeyOwned12 tickets s5.heap (hiExt (nodeId hRoot b2)) (RecordKeys.entry hRoot b2).hi := by
    rw [hs5Heap]; have ⟨r0, rd0, _⟩ := hbHiFpg; exact hbHiFpg.mono ((hFPInPg1 _ _ rd0).trans rd0.symm)
  obtain ⟨t6Sub, pg2, ndR, loR, hiR, run6Sub, ht6h, hdisP2_FP, hpg2Keys, hnd2, hsp2, hpt2, hdisRL, hpg2Keep1,
      ht6_0, ht6_15, ht6_19, _, _, _⟩ :=
    makeTip12_runs (childAddr := fun ch => addr (nodeId hRoot ch)) (tickets := tickets) (pg := pg1) (frame := framePg)
      (e := RecordKeys.entry hRoot b2) (itCell := bCell) (loSrc := loExt (nodeId hRoot b2)) (hiSrc := hiExt (nodeId hRoot b2))
      (arenaW := .ptr ndL) (arenaList := [ndL, hiL, loL])
      ⟨s5.reg ∘ embPage S, s5.heap⟩ hs5Heap hdisP1_FP hpg1Keys hnd1 hsp1 rfl
      (by rw [hs5Heap]; exact hFPInPg1 _ _ hbCellFpg) (by simp [bRowC, entry_data_eq]) (by simp [bRowC]) (by simp [bRowC])
      hbLo5 hbHi5
      (by simp [s5, Store.put])
      (by simp [s5, Store.put, (embPage S).injective.eq_iff, pReg_ne (by decide : (15 : Fin 20) ≠ 0), (nR_ne_embPage S 8 (pReg 15)).symm, hs4Emb (pReg 15), ht4_15])
      (by simp [s5, Store.put, (embPage S).injective.eq_iff, pReg_ne (by decide : (19 : Fin 20) ≠ 0), (nR_ne_embPage S 8 (pReg 19)).symm, hs4Emb (pReg 19), ht4_19])
  obtain ⟨s6, step6, hs6h, hs6Emb, hs6Out⟩ := regMap_emb_runs makeTip12 (embPage S) s5 run6Sub
  have hs6_nR : ∀ k : Fin 20, s6.reg (nR S k) = s5.reg (nR S k) := fun k =>
    hs6Out (nR S k) (fun ⟨j, hj⟩ => nR_ne_embPage S k j hj.symm)
  have hs5Sz : s5.size ≤ s.size + 5 := hs4Sz
  have hs6Sz : s6.size ≤ s.size + 8 := by have := step6.output_size; change s6.size ≤ s5.size + 3 at this; omega
  -- Step 7: load `pReg 0 := ndL`, `pReg 1 := ndR`
  let s7 := (s6.put (embPage S (pReg 1)) (.ptr ndR)).put (embPage S (pReg 0)) (.ptr ndL)
  have hev7 : (ops [.assignment (.copy (embPage S (pReg 0)) (embPage S (pReg 1))),
           .assignment (.copy (nR S 8) (embPage S (pReg 0)))] : Script (NavRegs S) 12).exec s6 = some s7 := by
    have hs6_8 : s6.reg (nR S 8) = .ptr ndL := by rw [hs6_nR 8]; simp [s5, Store.put, nR_ne_embPage]
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs6Emb (pReg 0), ht6_0, hs6_8, nR_ne_embPage, s7]
  have step7 := ((ops _).sound (nR S 17) hev7).1
  have hcost7 : (ops [.assignment (.copy (embPage S (pReg 0)) (embPage S (pReg 1))),
           .assignment (.copy (nR S 8) (embPage S (pReg 0)))] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
  -- Step 8: `makeFork12`
  have hs7Heap : s7.heap = pg2 ∪ framePg := hs6h.trans ht6h
  have hpt1_2 : PageTree (fun ch => addr (nodeId hRoot ch)) tickets pg2 (.tip (RecordKeys.entry hRoot a)) ndL {ndL, loL, hiL} :=
    hpt1.mono (fun x hx => hpg2Keep1 x (Finmap.mem_keys.mp (hpt1.sub_keys hx)))
  have hdisLR : Disjoint ({ndL, loL, hiL} : Finset ℕ) {ndR, loR, hiR} := by
    refine hdisRL.symm.mono_left (fun x hx => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  have htkInPg2FP : ∀ i r, tickets.lookup i = some r → (pg2 ∪ framePg).lookup i = some r := fun i r rd => by
    have h1 := hOInFpg i r (htkSub i r rd)
    rw [Finmap.lookup_union_right (fun m => hdisP2_FP i m (Finmap.mem_of_lookup_eq_some h1)), h1]
  obtain ⟨t8Sub, pgRoot, ndF, loA, hiA, aA, bA, run8Sub, ht8h, hdisPR_FP, hpgRKeys, hndR, hspR, hptR, _, _,
      ht8_0, ht8_15, _, _⟩ :=
    makeFork12_runs (childAddr := fun ch => addr (nodeId hRoot ch)) (tickets := tickets) (pg := pg2) (frame := framePg)
      (arenaW := .ptr ndR) (arenaList := [ndR, hiR, loR, ndL, hiL, loL])
      ⟨s7.reg ∘ embPage S, s7.heap⟩ hs7Heap hdisP2_FP hpg2Keys hnd2 hsp2 rfl htkInPg2FP
      hpt1_2 hpt2 hdisLR hpt1_2.sub_keys hpt2.sub_keys
      (by simp [s7, Store.put])
      (by simp [s7, Store.put, (embPage S).injective.eq_iff, pReg_ne (by decide : (1 : Fin 20) ≠ 0)])
      (by simp [s7, Store.put, (embPage S).injective.eq_iff, pReg_ne (by decide : (15 : Fin 20) ≠ 0), pReg_ne (by decide : (15 : Fin 20) ≠ 1), hs6Emb (pReg 15), ht6_15])
      (by simp [s7, Store.put, (embPage S).injective.eq_iff, pReg_ne (by decide : (19 : Fin 20) ≠ 0), pReg_ne (by decide : (19 : Fin 20) ≠ 1), hs6Emb (pReg 19), ht6_19])
  obtain ⟨s8, step8, hs8h, hs8Emb, hs8Out⟩ := regMap_emb_runs makeFork12 (embPage S) s7 run8Sub
  have hs8_nR : ∀ k : Fin 20, s8.reg (nR S k) = s7.reg (nR S k) := fun k =>
    hs8Out (nR S k) (fun ⟨j, hj⟩ => nR_ne_embPage S k j hj.symm)
  have hs8KeepS : ∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 14 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
      s8.reg (nR S k) = s.reg (nR S k) := fun k hk => by
    have hne : k ≠ 2 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h7 : s7.reg (nR S k) = s6.reg (nR S k) := by simp [s7, Store.put, nR_ne_embPage]
    have h5 : s5.reg (nR S k) = s4.reg (nR S k) := by simp [s5, Store.put, nR_ne_embPage, nR_eq_iff, hne.2.2.2]
    have h3 : s3.reg (nR S k) = s2.reg (nR S k) := by simp [s3, reg3, nR_ne_embPage, nR_eq_iff, hne.1]
    have h2' : s2.reg (nR S k) = s.reg (nR S k) := by simp [s2, s1, nR_eq_iff, hne.2.1, hne.2.2.1]
    rw [hs8_nR k, h7, hs6_nR k, h5, hs4_nR k, h3, h2']
  have hs8_6 : s8.reg (nR S 6) = .ptr aCell := by
    have h7 : s7.reg (nR S 6) = s6.reg (nR S 6) := by simp [s7, Store.put, nR_ne_embPage]
    have h5 : s5.reg (nR S 6) = s4.reg (nR S 6) := by simp [s5, Store.put, nR_ne_embPage, nR_eq_iff]
    have h3 : s3.reg (nR S 6) = s2.reg (nR S 6) := by simp [s3, reg3, nR_ne_embPage, nR_eq_iff]
    rw [hs8_nR 6, h7, hs6_nR 6, h5, hs4_nR 6, h3]; simp [s2, s1, nR_eq_iff]
  have hs8_7 : s8.reg (nR S 7) = .ptr bCell := by
    have h7 : s7.reg (nR S 7) = s6.reg (nR S 7) := by simp [s7, Store.put, nR_ne_embPage]
    have h5 : s5.reg (nR S 7) = s4.reg (nR S 7) := by simp [s5, Store.put, nR_ne_embPage, nR_eq_iff]
    have h3 : s3.reg (nR S 7) = s2.reg (nR S 7) := by simp [s3, reg3, nR_ne_embPage, nR_eq_iff]
    rw [hs8_nR 7, h7, hs6_nR 7, h5, hs4_nR 7, h3]; simp [s2]
  have hs7Sz : s7.size ≤ s.size + 8 := hs6Sz
  have hs8Sz : s8.size ≤ s.size + 13 := by have := step8.output_size; change s8.size ≤ s7.size + 5 at this; omega
  let arenaRoot : List ℕ := [ndF, bA, aA, hiA, loA, ndR, hiR, loR, ndL, hiL, loL]
  have hsetEq : ({ndF, loA, hiA, aA, bA} ∪ ({ndL, loL, hiL} ∪ {ndR, loR, hiR}) : Finset ℕ) = arenaRoot.toFinset := by
    ext x; simp only [arenaRoot, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      List.toFinset_cons, List.toFinset_nil, Finset.notMem_empty, or_false]; clear * -; tauto
  have hpgRootAt : PageAt12 (fun ch => addr (nodeId hRoot ch)) tickets pgRoot
      (RecordKeys.Page.link (.tip (RecordKeys.entry hRoot a)) (.tip (RecordKeys.entry hRoot b2)))
      ndF (.ptr ndF) arenaRoot :=
    ⟨hsetEq ▸ hptR, hpgRKeys, hndR, hspR, rfl⟩
  -- Steps 9 & 10: hardware-`.release` `aCell` (`nR 6`) and `bCell` (`nR 7`)
  have haLive8 : aCell ∈ s8.heap := by
    rw [hs8h, ht8h]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_of_lookup_eq_some haCellFpg))
  let s9 : Store (NavRegs S) 12 := ⟨s8.reg, s8.heap.erase aCell⟩
  have step9 : (Barrier.freeReg (nR S 6)).Runs s8 s9 1 s8.size := Barrier.freeReg_runs s8 (nR S 6) hs8_6 haLive8
  have hbLive9 : bCell ∈ s9.heap := by
    show bCell ∈ s8.heap.erase aCell; rw [Finmap.mem_erase]; refine ⟨hbNeA, ?_⟩
    rw [hs8h, ht8h]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_of_lookup_eq_some hbCellFpg))
  let s10 : Store (NavRegs S) 12 := ⟨s8.reg, s9.heap.erase bCell⟩
  have step10 : (Barrier.freeReg (nR S 7)).Runs s9 s10 1 s9.size := Barrier.freeReg_runs s9 (nR S 7) hs8_7 hbLive9
  have hdisPR_EOF : pgRoot.Disjoint (evRows ∪ (owned ∪ frame)) := (rows_disj_union_right.mp hdisPR_FP).2
  have hdisPR_E : pgRoot.Disjoint evRows := (rows_disj_union_right.mp hdisPR_EOF).1
  have hdisPR_O : pgRoot.Disjoint owned := (rows_disj_union_right.mp (rows_disj_union_right.mp hdisPR_EOF).2).1
  have hdisPR_F : pgRoot.Disjoint frame := (rows_disj_union_right.mp (rows_disj_union_right.mp hdisPR_EOF).2).2
  have hdisMid_FE : (pgRoot ∪ owned).Disjoint (evRows ∪ frame) :=
    rows_disj_union_left.mpr ⟨rows_disj_union_right.mpr ⟨hdisPR_E, hdisPR_F⟩,
      rows_disj_union_right.mpr ⟨rows_disj_symm hdisEO, hdisOF⟩⟩
  have hs10Heap : s10.heap = (pgRoot ∪ owned) ∪ (evRows ∪ frame) := by
    change (s8.heap.erase aCell).erase bCell = _; rw [hs8h, ht8h]
    apply Finmap.ext_lookup; intro x
    by_cases hxb : x = bCell
    · subst hxb
      have hnbP : bCell ∉ pgRoot := fun m => hdisPR_FP _ m (Finmap.mem_of_lookup_eq_some hbCellFpg)
      have hnbS : bCell ∉ evRows ∪ (owned ∪ frame) := fun m => hbFresh (Finmap.mem_keys.mpr (hheap.symm ▸ m))
      have hnbO : bCell ∉ owned := fun m => hnbS (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl m))))
      have hnbE : bCell ∉ evRows := fun m => hnbS (Finmap.mem_union.mpr (.inl m))
      have hnbF : bCell ∉ frame := fun m => hnbS (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr m))))
      rw [Finmap.lookup_erase, Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnbP hnbO),
        Finmap.lookup_eq_none.mpr (fun m => (Finmap.mem_union.mp m).elim hnbE hnbF)]
    · by_cases hxa : x = aCell
      · subst hxa
        have hnaP : aCell ∉ pgRoot := fun m => hdisPR_FP _ m (Finmap.mem_of_lookup_eq_some haCellFpg)
        have hnaS : aCell ∉ evRows ∪ (owned ∪ frame) := fun m => haFresh (Finmap.mem_keys.mpr (hheap.symm ▸ m))
        have hnaO : aCell ∉ owned := fun m => hnaS (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl m))))
        have hnaE : aCell ∉ evRows := fun m => hnaS (Finmap.mem_union.mpr (.inl m))
        have hnaF : aCell ∉ frame := fun m => hnaS (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr m))))
        rw [Finmap.lookup_erase_ne hbNeA.symm, Finmap.lookup_erase,
          Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnaP hnaO),
          Finmap.lookup_eq_none.mpr (fun m => (Finmap.mem_union.mp m).elim hnaE hnaF)]
      · have hxNotAB : x ∉ abRows := fun m => (Finmap.mem_union.mp m).elim
          (fun m1 => hxb (mem_singleton_eq m1)) (fun m2 => hxa (mem_singleton_eq m2))
        rw [Finmap.lookup_erase_ne hxb, Finmap.lookup_erase_ne hxa]
        by_cases hxp : x ∈ pgRoot
        · rw [Finmap.lookup_union_left hxp, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hxp)),
            Finmap.lookup_union_left hxp]
        · rw [Finmap.lookup_union_right hxp, Finmap.lookup_union_right hxNotAB]
          by_cases hxo : x ∈ owned
          · have hne : x ∉ evRows := fun m => hdisEO x m hxo
            rw [Finmap.lookup_union_right hne, Finmap.lookup_union_left hxo,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hxo)), Finmap.lookup_union_right hxp]
          · have hnm : x ∉ pgRoot ∪ owned := fun m => (Finmap.mem_union.mp m).elim hxp hxo
            rw [Finmap.lookup_union_right hnm]
            by_cases hxe : x ∈ evRows
            · rw [Finmap.lookup_union_left hxe, Finmap.lookup_union_left hxe]
            · rw [Finmap.lookup_union_right hxe, Finmap.lookup_union_right hxo, Finmap.lookup_union_right hxe]
  have hs10Sz : s10.size = s.size + 11 := by
    have hcR := pageAt12_card_eq hpgRootAt
    have hlenR : (pageItems (RecordKeys.Page.link (.tip (RecordKeys.entry hRoot a)) (.tip (RecordKeys.entry hRoot b2)))).length = 2 := rfl
    rw [hlenR] at hcR
    show s10.heap.keys.card = s.heap.keys.card + 11
    rw [hs10Heap, hheap, rows_union_card hdisMid_FE, rows_union_card hdisPR_O,
      rows_union_card (rows_disj_union_right.mpr ⟨hdisEO, hdisEF⟩), rows_union_card hdisOF,
      rows_union_card hdisEF]
    omega
  have htot : (putRootBuildPage S).Runs s s10 _ _ :=
    Routine.seq_runs (nR S 17) step1
    (Routine.seq_runs (nR S 17) step2
    (Routine.seq_runs (nR S 17) step3
    (Routine.seq_runs (nR S 17) step4
    (Routine.seq_runs (nR S 17) step5
    (Routine.seq_runs (nR S 17) step6
    (Routine.seq_runs (nR S 17) step7
    (Routine.seq_runs (nR S 17) step8
    (Routine.seq_runs (nR S 17) step9 step10))))))))
  have hsub3Sz : (Store.mk (s3.reg ∘ embPage S) s3.heap).size = s.size + 2 := hs3Sz
  have hsub5Sz : (Store.mk (s5.reg ∘ embPage S) s5.heap).size ≤ s.size + 5 := hs5Sz
  have hsub7Sz : (Store.mk (s7.reg ∘ embPage S) s7.heap).size ≤ s.size + 8 := hs7Sz
  have hs9Sz : s9.size ≤ s8.size := step9.output_size
  refine ⟨s10, pgRoot, ndF, arenaRoot, _,
    htot.mono le_rfl (by simp only [max_le_iff]; exact ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega⟩),
    by omega, hs10Heap, hdisPR_E, hdisPR_O, hdisPR_F, hs10Sz, hpgRootAt,
    (hs8Emb (pReg 0)).trans ht8_0, (hs8Emb (pReg 15)).trans ht8_15, hs8KeepS⟩

private theorem putRootFinishTwo_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned evRows frame
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {hRoot rootPar : ℕ} {tRoot a b2 : RecordKeys.Tree hRoot}
    {evs : List RecordKeys.Event} {fresh : ℕ} {ws : List RecordKeys.Site}
    {extents0 : ℕ → RecordKeys.Site} {evAddrs : List ℕ} {pend : Bool}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = evRows ∪ (owned ∪ frame))
    (hdisEO : evRows.Disjoint owned) (hdisEF : evRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hevKeys : evRows.keys = evAddrs.toFinset) (hevNd : evAddrs.Nodup)
    (hevQ : EventQueue c loExt hiExt evRows pend (s.reg (nR S 16)) (s.reg (nR S 14)) evs.reverse evAddrs)
    (hevsOk : EventsOk liveNodes (growthNodes hRoot (.two a b2)) rootPar pend loExt hiExt tag tickets owned evs.reverse)
    (hevParInit : ∀ ev ∈ (if pend then evs.reverse.dropLast else evs.reverse), ev.parent ∈ liveNodes)
    (hevParLast : pend = true → ∀ evLast, evs.reverse.getLast? = some evLast → evLast.parent = rootPar)
    (hpendIff : pend = true ↔ evs ≠ [])
    (hm : MidNavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
      (AscentPath.top (t := tRoot)) ⟨.two a b2, evs, fresh⟩ (RecordKeys.publish extents0 ws))
    (hiso : PagesIsolated addr pgSlot owned resSet slot liveNodes)
    (heNil : ∀ k ref i, e k ref i = .nil)
    (r5 : s.reg (nR S 5) = nodeArW)
    (r12 : s.reg (nR S 12) = .ptr (addr (nodeId hRoot a)))
    (r13 : s.reg (nR S 13) = .ptr (addr (nodeId hRoot b2)))
    (r19 : s.reg (nR S 19) = .nil) :
    let p := RecordKeys.pair rootPar a b2
    let stNew : RecordKeys.State := ⟨.live (hRoot + 1) p, fresh,
      RecordKeys.publish extents0 (RecordKeys.self (hRoot + 1) p :: ws)⟩
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory) (e' : Registry.Native.Extra)
      (addr' loExt' hiExt' : ℕ → ℕ) (pgSlot' : ℕ → PageSlot) (owned' evRows' : Rows 12)
      (resSet' : Finset ℕ) (slot' : ℕ → Slot S) (rootW' nodeArW' : Word)
      (nodeOrder' : List ℕ) (work : ℕ),
      (putRootFinishTwo S).Runs s t work (s.size + S.spaceC + 20) ∧
      work ≤ S.rate + 700 ∧
      t.heap = evRows' ∪ (owned' ∪ frame) ∧
      evRows'.Disjoint owned' ∧ evRows'.Disjoint frame ∧ owned'.Disjoint frame ∧
      evRows'.keys = evAddrs.toFinset ∧
      EventChain c' loExt' hiExt' evRows' (t.reg (nR S 16)) evs.reverse evAddrs ∧
      NavRep S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet' lineSet slot' rootW' nodeArW' lineArW nodeOrder' lineOrder ⟨stNew, db, bounds⟩ ∧
      rootPageLinked stNew.root ∧
      treeValidKeys tag (hRoot + 1) p ∧
      PagesIsolated addr' pgSlot' owned' resSet' slot' (rootNodes stNew.root) ∧
      (∀ k ref i, e' k ref i = .nil) ∧
      (∀ ev ∈ evs.reverse,
        ev.old ∈ rootNodes stNew.root ∧ ev.sibling ∈ rootNodes stNew.root ∧
        ev.parent ∈ rootNodes stNew.root ∧
        (∀ q ∈ ev.leftHigh.origin, q.Valid tag) ∧ (∀ q ∈ ev.rightLow.origin, q.Valid tag) ∧
        KeyOwned12 tickets owned' (hiExt' ev.old) ev.leftHigh ∧
        KeyOwned12 tickets owned' (loExt' ev.sibling) ev.rightLow) ∧
      nonFleet owned' resSet' slot' = nonFleet owned resSet slot + 18 ∧
      fleetCap resSet' slot' = fleetCap resSet slot + S.spaceC ∧
      fleetCredit resSet' slot' = fleetCredit resSet slot ∧
      t.reg (nR S 5) = nodeArW' ∧ t.reg (nR S 15) = rootW' ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  intro p stNew
  obtain ⟨hlnkA, hvalA, htA, hlnkB, hvalB, htB⟩ := hm.growthOk
  have hliveEqTop : liveNodes.toFinset = (growthNodes hRoot (.two a b2)).toFinset := by
    simpa [AscentPath.outsideNodes] using hm.liveEq
  have haLive : nodeId hRoot a ∈ liveNodes := List.mem_toFinset.mp (hliveEqTop ▸ List.mem_toFinset.mpr
    (List.mem_append_left _ (nodeId_mem_treeNodes hRoot a)))
  have hbLive : nodeId hRoot b2 ∈ liveNodes := List.mem_toFinset.mp (hliveEqTop ▸ List.mem_toFinset.mpr
    (List.mem_append_right _ (nodeId_mem_treeNodes hRoot b2)))
  obtain ⟨_, _, _, hnA⟩ := treeAt12_root_node htA
  obtain ⟨_, _, _, hnB⟩ := treeAt12_root_node htB
  -- Part A: build `pgRoot` (`putRootBuildPage S`)
  obtain ⟨s10, pgRoot, ndF, arenaRoot, wA, stepA, hwA, hs10Heap, hdisPR_E, hdisPR_O, hdisPR_F,
      hs10Sz, hpgRootAt, hs10_e0, hs10_e15, hs10KeepS⟩ :=
    putRootBuildPage_runs S s hheap hdisEO hdisEF hdisOF hm.inv.ticketsSub hnA hnB r12 r13 r19
  let ownedMid : Rows 12 := pgRoot ∪ owned
  let frameExt : Rows 12 := evRows ∪ frame
  have hdisMid_FE : ownedMid.Disjoint frameExt :=
    rows_disj_union_left.mpr ⟨rows_disj_union_right.mpr ⟨hdisPR_E, hdisPR_F⟩,
      rows_disj_union_right.mpr ⟨rows_disj_symm hdisEO, hdisOF⟩⟩
  -- Step 11: prepare `nR 0..4` for `allocDirNode S`
  obtain ⟨ndFRow, loRootA, hiRootA, hndFRd, hndF4, hndF5, _, _, hloRootK, hhiRootK⟩ := hpgRootAt.tree.extrema
  have hndFRd10 : s10.heap.lookup ndF = some ndFRow := by
    rw [hs10Heap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some hndFRd))),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hndFRd), hndFRd]
  let s11 := ((((s10.put (nR S 0) (.ptr loRootA)).put (nR S 1) (.ptr hiRootA)).put
    (nR S 2) (.ptr ndF)).put (nR S 3) (.ptr ndF)).put (nR S 4) (.scalar 2)
  have hev11 : (ops [.read (embPage S (pReg 0)) 4 (nR S 0),
           .read (embPage S (pReg 0)) 5 (nR S 1),
           .assignment (.copy (embPage S (pReg 0)) (nR S 2)),
           .assignment (.copy (embPage S (pReg 15)) (nR S 3)),
           .assignment (.constant 2 (nR S 4))] : Script (NavRegs S) 12).exec s10 = some s11 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs10_e0, hs10_e15, hndFRd10, hndF4, hndF5,
      (nR_ne_embPage S _ _).symm, s11]
  have step11 := ((ops _).sound (nR S 17) hev11).1
  have hcost11 : (ops [.read (embPage S (pReg 0)) 4 (nR S 0),
           .read (embPage S (pReg 0)) 5 (nR S 1),
           .assignment (.copy (embPage S (pReg 0)) (nR S 2)),
           .assignment (.copy (embPage S (pReg 15)) (nR S 3)),
           .assignment (.constant 2 (nR S 4))] : Script (NavRegs S) 12).cost ≤ 10 := by simp [ops, Script.cost]
  have hs11Keep : ∀ k : Fin 20, 5 ≤ k.val → s11.reg (nR S k) = s10.reg (nR S k) := fun k hk => by
    have h0 : k ≠ 0 := fun e => by subst e; omega
    have h1 : k ≠ 1 := fun e => by subst e; omega
    have h2 : k ≠ 2 := fun e => by subst e; omega
    have h3 : k ≠ 3 := fun e => by subst e; omega
    have h4 : k ≠ 4 := fun e => by subst e; omega
    simp [s11, Store.put, nR_eq_iff, h0, h1, h2, h3, h4]
  -- Step 12: absorb `pgRoot` and run `allocDirNode S` for `rootPar`
  have hpgDisFl : Disjoint pgRoot.keys (fleetKeys resSet slot) := by
    rw [Finset.disjoint_left]; intro x hxP hxF
    exact hdisPR_O x (Finmap.mem_keys.mp hxP) (Finmap.mem_keys.mp (hm.inv.bkt.fleet.keys_sub hxF))
  have hchNF : ∀ e0 ∈ pageItems p.2.dir, addr (nodeId hRoot e0.data) ∈ owned.keys \ fleetKeys resSet slot := by
    intro e0 he0
    have hmem : nodeId hRoot e0.data ∈ liveNodes := by
      simp only [p, RecordKeys.pair, RecordKeys.Page.link, pageItems, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at he0
      rcases he0 with rfl | rfl
      · rwa [entry_data_eq]
      · rwa [entry_data_eq]
    rw [hm.inv.ownedPartition]
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr hmem, by simp [nodeOwnKeys]⟩)))
  have hbktMid : BucketRep S c e addr point ownedMid resSet slot db :=
    BucketRep.absorb_nonFleet hm.inv.bkt hdisPR_O (fun j row rd fk a0 hf =>
      .inl (pageAt12_closed6 hpgRootAt (hm.inv.ownedPartition.symm ▸ Finset.subset_union_left) hchNF hpgDisFl j row rd fk a0 hf))
  have htkSubMid : ∀ i r, tickets.lookup i = some r → ownedMid.lookup i = some r := fun i r rd => by
    have h1 := hm.inv.ticketsSub i r rd
    rw [Finmap.lookup_union_right (fun m => hdisPR_O i m (Finmap.mem_of_lookup_eq_some h1)), h1]
  have hrpNotLive : rootPar ∉ liveNodes := fun hm0 => (hm.liveFresh rootPar hm0).2 rfl
  have hrpFresh : Incidence.Ref.head rootPar ∉ c.nodes.live := fun hm0 => hrpNotLive ((hm.inv.liveHeads rootPar).mp hm0)
  have hrpEmpty : db.heaps rootPar = SecondaryStore.empty hp.toVerticalHeap := hm.inv.freshEmpty rootPar hrpNotLive
  have hloS11 : KeyOwned12 tickets s11.heap loRootA p.2.dir.low := by
    have ⟨r0, rd0, _⟩ := hloRootK
    refine hloRootK.mono ?_
    change s10.heap.lookup loRootA = pgRoot.lookup loRootA
    rw [hs10Heap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd0))),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd0)]
  have hhiS11 : KeyOwned12 tickets s11.heap hiRootA p.2.dir.high := by
    have ⟨r0, rd0, _⟩ := hhiRootK
    refine hhiRootK.mono ?_
    change s10.heap.lookup hiRootA = pgRoot.lookup hiRootA
    rw [hs10Heap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd0))),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd0)]
  have hndFInMidNF : ndF ∈ ownedMid.keys \ fleetKeys resSet slot := by
    have hmP : ndF ∈ pgRoot.keys := Finmap.mem_of_lookup_eq_some hndFRd
    exact Finset.mem_sdiff.mpr ⟨by rw [Finmap.keys_union]; exact Finset.mem_union_left _ hmP,
      Finset.disjoint_left.mp hpgDisFl hmP⟩
  obtain ⟨s12, c', rRoot, loER, hiER, aHdr, ownedR, regRows, owned', w12, run12, hw12, hs12h, hdisO'_FE,
      hrNotMid, hloNotMid, hhiNotMid, hrNeLo, hrNeHi, hloNeHi, hownRKeys, hownRDisMid, haNeR, haNeLo, haNeHi,
      hregDisMid, hregDisOR, hrNotReg, hloNotReg, hhiNotReg, hc'Live, hc'Stable, hregCells, hown'Keys,
      hown'Old, hnodeRoot, hr10, hbkt', hnf12, hcap12, hcred12, hs12_5, hs12_6, _, _, hs12Keep, hregCl6⟩ :=
    allocDirNode_runs S (loExt := loExt) (hiExt := hiExt) (u := rootPar) (arity := 2)
      (dirW := .ptr ndF) (pgArW := .ptr ndF) (nodeArW := nodeArW)
      s11 hs10Heap hdisMid_FE hbktMid htkSubMid hm.inv.ticketsDisjFleet hrpFresh hrpEmpty hloS11 hhiS11
      (fun a0 h0 => by cases h0; exact hndFInMidNF) (fun a0 h0 => by cases h0; exact hndFInMidNF)
      (by simp [s11, Store.put, nR_eq_iff]) (by simp [s11, Store.put, nR_eq_iff])
      (by simp [s11, Store.put, nR_eq_iff]) (by simp [s11, Store.put, nR_eq_iff])
      (by simp [s11, Store.put])
      ((hs11Keep 5 (by decide)).trans ((hs10KeepS 5 (by simp)).trans r5))
  have hs11Sz : s11.size = s.size + 11 := hs10Sz
  have hs12Sz : s12.size ≤ s.size + S.spaceC + 20 := by have := run12.output_size; omega
  -- Structural invariants (`StructInv`, `PagesIsolated`, `NavRep`)
  let newPgSlot : PageSlot := ⟨pgRoot, ndF, .ptr ndF, arenaRoot⟩
  let addr' := Function.update addr rootPar rRoot
  let loExt' := Function.update loExt rootPar loER
  let hiExt' := Function.update hiExt rootPar hiER
  let pgSlot' := Function.update pgSlot rootPar newPgSlot
  let resSet' := insert rRoot resSet
  let slot' := Function.update slot rRoot ⟨aHdr, S.emptyState, ownedR⟩
  have hst' := StructInv.add_node hm.inv newPgSlot rfl hrpNotLive hdisPR_O
    hrNotMid hloNotMid hhiNotMid hrNeLo hrNeHi hloNeHi hownRKeys hownRDisMid haNeR haNeLo haNeHi
    hregDisMid hregDisOR hrNotReg hloNotReg hhiNotReg hc'Live hc'Stable hregCells hown'Keys
    hown'Old hr10 hbkt'
  have hiso' : PagesIsolated addr' pgSlot' owned' resSet' slot' (rootPar :: liveNodes) := by
    refine PagesIsolated.of_add_node newPgSlot rfl hm.inv hiso hrpNotLive hdisPR_O
      hrNotMid hloNotMid hhiNotMid hownRKeys hownRDisMid hregDisMid hown'Keys hown'Old
      hnodeRoot hbkt' hregCl6
      (fun a0 h0 => by cases h0; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hndFRd))
      (fun a0 h0 => by cases h0; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hndFRd))
      (fun j row rd fk a0 hf => ?_)
    have hf10 : row (Fin.castAdd 2 (Fin.castAdd 4 fk)) = .ptr a0 := by
      have : Fin.castAdd 2 (Fin.castAdd 4 fk) = Fin.castAdd 6 fk := Fin.ext rfl; rwa [this]
    rcases hpgRootAt.tree.closed09 j (hpgRootAt.keys ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
        row rd (Fin.castAdd 4 fk) a0 hf10 with h1 | h2 | ⟨e0, he0, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hpgRootAt.keys.symm ▸ h1))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
    · have hmem : nodeId hRoot e0.data ∈ liveNodes := by
        simp only [RecordKeys.Page.link, pageItems, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at he0
        rcases he0 with rfl | rfl <;> rwa [entry_data_eq]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem addr (List.mem_toFinset.mpr hmem))
  have hnf' : nonFleet owned' resSet' slot' = nonFleet owned resSet slot + 18 := by
    have hcR := pageAt12_card_eq hpgRootAt
    have hlenR : (pageItems (RecordKeys.Page.link (.tip (RecordKeys.entry hRoot a)) (.tip (RecordKeys.entry hRoot b2)))).length = 2 := rfl
    rw [hlenR] at hcR
    have hnfMid : nonFleet ownedMid resSet slot = nonFleet owned resSet slot + pgRoot.keys.card := by
      unfold nonFleet ownedMid
      rw [Finmap.keys_union, Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hpgDisFl,
        Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
          hdisPR_O x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp (Finset.mem_sdiff.mp h2).1))]
      omega
    dsimp only [ownedMid] at hnfMid
    dsimp only [resSet', slot'] at hnf12 ⊢
    clear * - hcR hnfMid hnf12; omega
  -- Prove `TreeAt12` for `p = RecordKeys.pair rootPar a b2` and `NavRep`
  have hown'OfO : ∀ j ∈ owned.keys, owned'.lookup j = owned.lookup j := fun j hj => by
    have h1 := hown'Old j (by rw [Finmap.keys_union]; exact Finset.mem_union_right _ hj)
    rw [h1, Finmap.lookup_union_right (fun m => hdisPR_O j m (Finmap.mem_keys.mp hj))]
  have hown'OfPg : ∀ j row, pgRoot.lookup j = some row → owned'.lookup j = some row := fun j row rd => by
    have hmem := Finmap.mem_of_lookup_eq_some rd
    have h1 := hown'Old j (by rw [Finmap.keys_union]; exact Finset.mem_union_left _ (Finmap.mem_keys.mpr hmem))
    rw [h1, Finmap.lookup_union_left hmem, rd]
  have hliveSub : ∀ v ∈ growthNodes hRoot (.two a b2), v ∈ liveNodes := fun v hv =>
    List.mem_toFinset.mp (hliveEqTop ▸ List.mem_toFinset.mpr hv)
  have hneRP_live : ∀ v ∈ liveNodes, v ≠ rootPar := fun v hv eq => hrpNotLive (eq ▸ hv)
  have hownNodeKeep : ∀ v ∈ liveNodes,
      owned'.lookup (addr v) = owned.lookup (addr v) ∧
      owned'.lookup (loExt v) = owned.lookup (loExt v) ∧
      owned'.lookup (hiExt v) = owned.lookup (hiExt v) ∧
      ∀ i ∈ (pgSlot v).rows.keys, owned'.lookup i = owned.lookup i := fun v hv => by
    have hmemO : ∀ a0 ∈ nodeOwnKeys addr loExt hiExt pgSlot v, a0 ∈ owned.keys := fun a0 ha0 =>
      (Finset.mem_sdiff.mp (hm.inv.ownedPartition.symm ▸ Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, ha0⟩))))).1
    exact ⟨hown'OfO _ (hmemO _ (by simp [nodeOwnKeys])),
      hown'OfO _ (hmemO _ (by simp [nodeOwnKeys])),
      hown'OfO _ (hmemO _ (by simp [nodeOwnKeys])),
      fun i hi => hown'OfO i (hmemO i (Finset.mem_union_right _ hi))⟩
  have htreeA' : TreeAt12 c' addr' loExt' hiExt' pgSlot' tickets owned' stNew.extents hRoot a :=
    treeAt12_congr_full htA
      (fun v hv => hc'Stable none (.head v) ((hm.inv.liveHeads v).mpr (hliveSub v (List.mem_append_left _ hv))))
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_left _ hv))) ..)
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_left _ hv))) ..)
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_left _ hv))) ..)
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_left _ hv))) ..)
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_left _ hv))) ..)
      (fun v hv => hownNodeKeep v (hliveSub v (List.mem_append_left _ hv)))
  have htreeB' : TreeAt12 c' addr' loExt' hiExt' pgSlot' tickets owned' stNew.extents hRoot b2 :=
    treeAt12_congr_full htB
      (fun v hv => hc'Stable none (.head v) ((hm.inv.liveHeads v).mpr (hliveSub v (List.mem_append_right _ hv))))
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_right _ hv))) ..)
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_right _ hv))) ..)
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_right _ hv))) ..)
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_right _ hv))) ..)
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_right _ hv))) ..)
      (fun v hv => hownNodeKeep v (hliveSub v (List.mem_append_right _ hv)))
  have hrootNodesEq : rootNodes stNew.root = rootPar :: growthNodes hRoot (.two a b2) := by
    simp [stNew, rootNodes, treeNodes, p, RecordKeys.pair, RecordKeys.Page.link, pageItems, growthNodes, entry_data_eq]
  have hliveFinEq : (rootPar :: liveNodes).toFinset = (rootNodes stNew.root).toFinset := by
    rw [hrootNodesEq, List.toFinset_cons, List.toFinset_cons, hliveEqTop]
  have hrootNd : (rootNodes stNew.root).Nodup := by
    rw [hrootNodesEq]; exact List.nodup_cons.mpr ⟨fun hm0 => hrpNotLive (hliveSub _ hm0), hm.growthNd⟩
  have hrootFresh : ∀ u ∈ rootNodes stNew.root, u < stNew.fresh := fun u hu => by
    rw [hrootNodesEq] at hu
    rcases List.mem_cons.mp hu with rfl | hG
    · exact hm.rootParLt
    · exact (hm.liveFresh u (hliveSub u hG)).1
  have htreeP : TreeAt12 c' addr' loExt' hiExt' pgSlot' tickets owned' stNew.extents (hRoot + 1) p := by
    refine ⟨by simpa [p, RecordKeys.pair, pgSlot', newPgSlot] using hnodeRoot, rfl, by simp [stNew, RecordKeys.publish, p, RecordKeys.self],
      by
        simp only [p, RecordKeys.pair, pgSlot', Function.update_self, newPgSlot]
        refine pageAt12_congr_childAddr hpgRootAt fun ch hch => ?_
        simp only [RecordKeys.Page.link, pageItems, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hch
        rcases hch with rfl | rfl
        · rw [entry_data_eq]; exact (Function.update_of_ne (hneRP_live _ haLive) ..).symm
        · rw [entry_data_eq]; exact (Function.update_of_ne (hneRP_live _ hbLive) ..).symm,
      by simp only [p, RecordKeys.pair, pgSlot', Function.update_self, newPgSlot]; exact hown'OfPg,
      fun ch hch => ?_⟩
    simp only [p, RecordKeys.pair, RecordKeys.Page.link, pageItems, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl
    · rw [entry_data_eq]; exact ⟨rfl, rfl, htreeA'⟩
    · rw [entry_data_eq]; exact ⟨rfl, rfl, htreeB'⟩
  have hnav' : NavRep S c' (Registry.Native.moreExtra e (.head rootPar)) addr' loExt' hiExt'
      loBnd hiBnd tkAddr pgSlot' point tag tickets owned' resSet' lineSet slot' (.ptr rRoot) (.ptr rRoot)
      lineArW (rootPar :: nodeOrder) lineOrder ⟨stNew, db, bounds⟩ :=
    hst'.toNavRep hliveFinEq ⟨by simp [nodeId, p, RecordKeys.pair, addr'], htreeP⟩ hrootNd hrootFresh
  have hlnkP : rootPageLinked stNew.root := by
    refine ⟨pageLinked_link trivial trivial, fun ch hch => ?_⟩
    simp only [p, RecordKeys.pair, RecordKeys.Page.link, pageItems, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl <;> rwa [entry_data_eq]
  have hvalP : treeValidKeys tag (hRoot + 1) p := by
    refine ⟨pageValidKeys_link (treeValidKeys_entry hvalA) (treeValidKeys_entry hvalB), fun ch hch => ?_⟩
    simp only [p, RecordKeys.pair, RecordKeys.Page.link, pageItems, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl <;> rwa [entry_data_eq]
  have hisoRoot : PagesIsolated addr' pgSlot' owned' resSet' slot' (rootNodes stNew.root) := by
    intro v hv; exact hiso' v (List.mem_toFinset.mp (hliveFinEq.symm ▸ List.mem_toFinset.mpr hv))
  -- Lift `EventQueue` to `(c', loExt', hiExt')` and prepare `hevsOk'`
  have hevQ12 : EventQueue c' loExt' hiExt' evRows pend (s.reg (nR S 16)) (s.reg (nR S 14)) evs.reverse evAddrs := by
    refine hevQ.mono_dir (fun ev hev => ?_)
      (fun ev hev => Function.update_of_ne (hneRP_live _ (hliveSub _ (hevsOk ev hev).1)) ..)
      (fun ev hev => Function.update_of_ne (hneRP_live _ (hliveSub _ (hevsOk ev hev).2.1)) ..)
    refine ⟨hc'Stable none (.head ev.old) ((hm.inv.liveHeads _).mpr (hliveSub _ (hevsOk ev hev).1)),
      hc'Stable none (.head ev.sibling) ((hm.inv.liveHeads _).mpr (hliveSub _ (hevsOk ev hev).2.1)),
      fun hcase => hc'Stable none (.head ev.parent) ((hm.inv.liveHeads _).mpr ?_)⟩
    cases pend with
    | false => exact hevParInit ev hev
    | true =>
      rcases hcase with h0 | hdrop
      · cases h0
      · exact hevParInit ev hdrop
  have hevsOk' : ∀ ev ∈ evs.reverse,
      ev.old ∈ rootNodes stNew.root ∧ ev.sibling ∈ rootNodes stNew.root ∧
      ev.parent ∈ rootNodes stNew.root ∧
      (∀ q ∈ ev.leftHigh.origin, q.Valid tag) ∧ (∀ q ∈ ev.rightLow.origin, q.Valid tag) ∧
      KeyOwned12 tickets owned' (hiExt' ev.old) ev.leftHigh ∧
      KeyOwned12 tickets owned' (loExt' ev.sibling) ev.rightLow := by
    intro ev hev
    obtain ⟨ho, hs, hp, vh, vl, kh, kl⟩ := hevsOk ev hev
    refine ⟨hrootNodesEq.symm ▸ List.mem_cons_of_mem _ ho,
      hrootNodesEq.symm ▸ List.mem_cons_of_mem _ hs,
      ?_, vh, vl,
      by rw [show hiExt' ev.old = hiExt ev.old from Function.update_of_ne (hneRP_live _ (hliveSub _ ho)) ..]
         exact kh.mono (hownNodeKeep _ (hliveSub _ ho)).2.2.1,
      by rw [show loExt' ev.sibling = loExt ev.sibling from Function.update_of_ne (hneRP_live _ (hliveSub _ hs)) ..]
         exact kl.mono (hownNodeKeep _ (hliveSub _ hs)).2.1⟩
    rcases hp with hL | ⟨_, _, hR⟩
    · exact List.mem_toFinset.mp (hliveFinEq ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ hL))
    · rw [hR, hrootNodesEq]; exact List.mem_cons_self
  -- Reassociate `s12.heap = evRows ∪ (owned' ∪ frame)`
  have hdisE_O' : evRows.Disjoint owned' := rows_disj_symm (rows_disj_union_right.mp hdisO'_FE).1
  have hdisO'_F : owned'.Disjoint frame := (rows_disj_union_right.mp hdisO'_FE).2
  have hs12HeapEq : s12.heap = evRows ∪ (owned' ∪ frame) := by
    rw [hs12h]
    apply Finmap.ext_lookup; intro x
    by_cases ho : x ∈ owned'
    · rw [Finmap.lookup_union_left ho, Finmap.lookup_union_right (fun m => hdisE_O' x m ho), Finmap.lookup_union_left ho]
    · rw [Finmap.lookup_union_right ho]
      by_cases he : x ∈ evRows
      · rw [Finmap.lookup_union_left he, Finmap.lookup_union_left he]
      · rw [Finmap.lookup_union_right he, Finmap.lookup_union_right he, Finmap.lookup_union_right ho]
  have hs12KeepS : ∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 14 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
      s12.reg (nR S k) = s.reg (nR S k) := fun k hk =>
    (hs12Keep k (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
      ((hs11Keep k (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        (hs10KeepS k (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)))
  -- Step 13 & 14: patch `evTail[2]` iff `nR 14 ≠ .nil`, then `nR 15 := nR 6`
  have hs12_19 : s12.reg (nR S 19) = .nil := (hs12KeepS 19 (by simp)).trans r19
  have hs12_14 : s12.reg (nR S 14) = s.reg (nR S 14) := hs12KeepS 14 (by simp)
  have hs12_16 : s12.reg (nR S 16) = s.reg (nR S 16) := hs12KeepS 16 (by simp)
  have hstep1314 : ∃ (t : Store (NavRegs S) 12) (evRows' : Rows 12),
      (Routine.seq (nR S 17)
        (Routine.branch (.equal (nR S 14) (nR S 19))
          ((ops [] : Script (NavRegs S) 12).code (nR S 17))
          ((ops [.read (nR S 6) 8 (nR S 0),
                 .write (nR S 14) 2 (nR S 0)] : Script (NavRegs S) 12).code (nR S 17)))
        ((assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).code (nR S 17))).Runs s12 t 8 s12.size ∧
      t.heap = evRows' ∪ (owned' ∪ frame) ∧
      evRows'.Disjoint owned' ∧ evRows'.Disjoint frame ∧
      evRows'.keys = evAddrs.toFinset ∧
      EventChain c' loExt' hiExt' evRows' (t.reg (nR S 16)) evs.reverse evAddrs ∧
      t.reg (nR S 5) = .ptr rRoot ∧ t.reg (nR S 15) = .ptr rRoot ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
    cases hevs : evs with
    | nil =>
      have hpendF : pend = false := by
        cases hp : pend with
        | false => rfl
        | true => exact absurd (hpendIff.mp hp) (by simp [hevs])
      subst hpendF; rw [hevs] at hevQ12
      rcases hevQ12 with ⟨_, rfl, h16, h14, _⟩ | ⟨_, _, _, _, _, hbad, _⟩
      · have hbr : (Comparison.equal (nR S 14) (nR S 19)).target s12 = some true := by
          simp [Comparison.target, hs12_14, h14, hs12_19]
        have step13a : ((ops [] : Script (NavRegs S) 12).code (nR S 17)).Runs s12 s12 0 s12.size :=
          ((ops [] : Script (NavRegs S) 12).sound (nR S 17) rfl).1
        let t := s12.put (nR S 15) (.ptr rRoot)
        have hev14 : (assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).exec s12 = some t := by
          simp [assign, Script.exec, Atom.exec, Assignment.eval, Store.put, hs12_6, t]
        have step14 := ((assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).sound (nR S 17) hev14).1
        have hcost14 : (assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).cost ≤ 2 := by simp [assign, Script.cost]
        have hrun := Routine.seq_runs (nR S 17) (Routine.branch_runs
          (Q := (ops [.read (nR S 6) 8 (nR S 0), .write (nR S 14) 2 (nR S 0)] :
            Script (NavRegs S) 12).code (nR S 17)) hbr step13a) step14
        refine ⟨t, evRows, hrun.mono (by omega) (by simp), hs12HeapEq, hdisE_O', hdisEF, hevKeys,
          by simp [t, Store.put, nR_eq_iff, hs12_16, h16, EventChain],
          by simp [t, Store.put, nR_eq_iff, hs12_5], by simp [t, Store.put],
          fun k hk => (Function.update_of_ne (nR_ne (by rcases hk with rfl | rfl | rfl | rfl <;> decide)) ..).trans
            (hs12KeepS k (by rcases hk with rfl | rfl | rfl | rfl <;> simp))⟩
      · simp at hbad
    | cons ev0 evRest =>
      have hpendT : pend = true := hpendIff.mpr (by simp [hevs])
      subst hpendT
      rcases hevQ12 with ⟨hbad, _⟩ | ⟨evsInit, evLast, addrsInit, pLast, rowLast, hevEq, haddrEq,
          htl, hrdLast, l0, l1, l2, l3, l4, l5, hnot, hch⟩
      · simp [hevs] at hbad
      · have hbr : (Comparison.equal (nR S 14) (nR S 19)).target s12 = some false := by
          simp [Comparison.target, hs12_14, htl, hs12_19]
        obtain ⟨rRootRow, hrRootRd, _, _, _, _, _, _, hrRoot8, _, _⟩ := hnodeRoot.hdr
        rw [Function.update_self] at hrRootRd
        have hrRootRd12 : s12.heap.lookup rRoot = some rRootRow := by
          rw [hs12h, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hrRootRd), hrRootRd]
        have hpLastRd12 : s12.heap.lookup pLast = some rowLast := by
          rw [hs12HeapEq, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hrdLast), hrdLast]
        let rowLast' : Fin 12 → Word := Function.update rowLast 2 (.ptr (c'.nodes.address (.head rootPar)))
        let s13 : Store (NavRegs S) 12 :=
          ⟨Function.update s12.reg (nR S 0) (.ptr (c'.nodes.address (.head rootPar))), s12.heap.insert pLast rowLast'⟩
        have hev13 : (ops [.read (nR S 6) 8 (nR S 0),
               .write (nR S 14) 2 (nR S 0)] : Script (NavRegs S) 12).exec s12 = some s13 := by
          simp [ops, Script.exec, Atom.exec, Store.put, hs12_6, hrRootRd12, hrRoot8, hs12_14, htl,
            hpLastRd12, nR_eq_iff, s13, rowLast']
        have step13 := ((ops _).sound (nR S 17) hev13).1
        have hcost13 : (ops [.read (nR S 6) 8 (nR S 0),
               .write (nR S 14) 2 (nR S 0)] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
        let t := s13.put (nR S 15) (.ptr rRoot)
        have hev14 : (assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).exec s13 = some t := by
          simp [assign, Script.exec, Atom.exec, Assignment.eval, Store.put, s13, nR_eq_iff, hs12_6, t]
        have step14 := ((assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).sound (nR S 17) hev14).1
        have hcost14 : (assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).cost ≤ 2 := by simp [assign, Script.cost]
        have hs13Sz : s13.size = s12.size := by
          show (s12.heap.insert pLast rowLast').keys.card = s12.heap.keys.card
          rw [rows_keys_insert, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hpLastRd12))]
        have hrun := Routine.seq_runs (nR S 17) (Routine.branch_runs (P := (ops [] : Script (NavRegs S) 12).code (nR S 17)) hbr step13) step14
        let evRows' := evRows.insert pLast rowLast'
        have hev'Keys : evRows'.keys = evAddrs.toFinset := by
          rw [rows_keys_insert, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hrdLast)), hevKeys]
        have hdisE'_O' : evRows'.Disjoint owned' := fun x h1 h2 =>
          hdisE_O' x (Finmap.mem_keys.mp (hevKeys.symm ▸ hev'Keys ▸ Finmap.mem_keys.mpr h1)) h2
        have hdisE'_F : evRows'.Disjoint frame := fun x h1 h2 =>
          hdisEF x (Finmap.mem_keys.mp (hevKeys.symm ▸ hev'Keys ▸ Finmap.mem_keys.mpr h1)) h2
        have htHeap : t.heap = evRows' ∪ (owned' ∪ frame) := by
          change s12.heap.insert pLast rowLast' = _; rw [hs12HeapEq, insert_union_left]
        have hevQ12_full : EventQueue c' loExt' hiExt' evRows true (s.reg (nR S 16)) (.ptr pLast) evs.reverse evAddrs :=
          .inr ⟨evsInit, evLast, addrsInit, pLast, rowLast, hevEq, haddrEq, rfl, hrdLast, l0, l1, l2, l3, l4, l5, hnot, hch⟩
        have hevCh' := hevQ12_full.patchRoot_toEventChain hrdLast (hevParLast rfl)
        refine ⟨t, evRows', hrun.mono (by omega) (by rw [hs13Sz]; simp), htHeap, hdisE'_O', hdisE'_F, hev'Keys,
          by simpa [t, s13, Store.put, nR_eq_iff, hs12_16, evRows', rowLast', hevs] using hevCh',
          by simp [t, s13, Store.put, nR_eq_iff, hs12_5], by simp [t, Store.put],
          fun k hk => by
            have h15 : k ≠ 15 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
            have h0 : k ≠ 0 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
            exact (Function.update_of_ne (nR_ne h15) ..).trans
              ((Function.update_of_ne (nR_ne h0) ..).trans
                (hs12KeepS k (by rcases hk with rfl | rfl | rfl | rfl <;> simp)))⟩
  obtain ⟨t, evRows', step1314, htHeap, hdisE'_O', hdisE'_F, hev'Keys, hevCh', ht5, ht15, htKeep⟩ := hstep1314
  have htot : (putRootFinishTwo S).Runs s t _ _ :=
    Routine.seq_runs (nR S 17) stepA
    (Routine.seq_runs (nR S 17) step11
    (Routine.seq_runs (nR S 17) run12 step1314))
  refine ⟨t, c', Registry.Native.moreExtra e (.head rootPar), addr', loExt', hiExt', pgSlot', owned', evRows',
    resSet', slot', .ptr rRoot, .ptr rRoot, rootPar :: nodeOrder, _,
    htot.mono le_rfl (by simp only [max_le_iff]; exact ⟨by omega, by omega, by omega, by omega⟩),
    by omega, htHeap, hdisE'_O', hdisE'_F, hdisO'_F, hev'Keys, hevCh', hnav', hlnkP, hvalP, hisoRoot,
    moreExtra_nil heNil _, hevsOk', hnf', hcap12, hcred12, ht5, ht15, htKeep⟩

theorem putRootFinish_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned evRows frame
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {hRoot rootPar : ℕ} {tRoot : RecordKeys.Tree hRoot}
    {b : RecordKeys.Batch hRoot} {ws : List RecordKeys.Site}
    {extents0 : ℕ → RecordKeys.Site} {evAddrs : List ℕ} {pend : Bool}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = evRows ∪ (owned ∪ frame))
    (hdisEO : evRows.Disjoint owned) (hdisEF : evRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hevKeys : evRows.keys = evAddrs.toFinset) (hevNd : evAddrs.Nodup)
    (hevQ : EventQueue c loExt hiExt evRows pend (s.reg (nR S 16)) (s.reg (nR S 14)) b.events.reverse evAddrs)
    (hevsOk : EventsOk liveNodes (growthNodes hRoot b.result) rootPar pend loExt hiExt tag tickets owned b.events.reverse)
    (hevParInit : ∀ ev ∈ (if pend then b.events.reverse.dropLast else b.events.reverse), ev.parent ∈ liveNodes)
    (hevParLast : pend = true → ∀ evLast, b.events.reverse.getLast? = some evLast → evLast.parent = rootPar)
    (hpendTwo : pend = true → (∃ a b2, b.result = .two a b2) ∧ b.events ≠ [])
    (hpendTopIff : (∃ a b2, b.result = .two a b2) → (pend = true ↔ b.events ≠ []))
    (hm : MidNavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
      (AscentPath.top (t := tRoot)) b (RecordKeys.publish extents0 ws))
    (hiso : PagesIsolated addr pgSlot owned resSet slot liveNodes)
    (heNil : ∀ k ref i, e k ref i = .nil)
    (r5 : s.reg (nR S 5) = nodeArW)
    (r1213 : match b.result with
     | .one a => s.reg (nR S 12) = .ptr (addr (nodeId hRoot a)) ∧ s.reg (nR S 13) = .nil
     | .two a b2 => s.reg (nR S 12) = .ptr (addr (nodeId hRoot a)) ∧ s.reg (nR S 13) = .ptr (addr (nodeId hRoot b2)))
    (r19 : s.reg (nR S 19) = .nil) :
    let (root', records') := match b.result with
      | .one a => (RecordKeys.Root.live hRoot a, ws)
      | .two a b2 => let p := RecordKeys.pair rootPar a b2; (RecordKeys.Root.live (hRoot + 1) p, RecordKeys.self (hRoot + 1) p :: ws)
    let stNew : RecordKeys.State := ⟨root', b.fresh, RecordKeys.publish extents0 records'⟩
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory) (e' : Registry.Native.Extra)
      (addr' loExt' hiExt' : ℕ → ℕ) (pgSlot' : ℕ → PageSlot) (owned' evRows' : Rows 12)
      (resSet' : Finset ℕ) (slot' : ℕ → Slot S) (rootW' nodeArW' : Word)
      (nodeOrder' : List ℕ) (work : ℕ),
      (putRootFinish S).Runs s t work (s.size + S.spaceC + 20) ∧
      work ≤ S.rate + 705 ∧
      t.heap = evRows' ∪ (owned' ∪ frame) ∧
      evRows'.Disjoint owned' ∧ evRows'.Disjoint frame ∧ owned'.Disjoint frame ∧
      evRows'.keys = evAddrs.toFinset ∧
      EventChain c' loExt' hiExt' evRows' (t.reg (nR S 16)) b.events.reverse evAddrs ∧
      NavRep S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet' lineSet slot' rootW' nodeArW' lineArW nodeOrder' lineOrder ⟨stNew, db, bounds⟩ ∧
      rootPageLinked stNew.root ∧
      (match stNew.root with | .empty => True | .live h t0 => treeValidKeys tag h t0) ∧
      PagesIsolated addr' pgSlot' owned' resSet' slot' (rootNodes stNew.root) ∧
      (∀ k ref i, e' k ref i = .nil) ∧
      (∀ ev ∈ b.events.reverse,
        ev.old ∈ rootNodes stNew.root ∧ ev.sibling ∈ rootNodes stNew.root ∧
        ev.parent ∈ rootNodes stNew.root ∧
        (∀ q ∈ ev.leftHigh.origin, q.Valid tag) ∧ (∀ q ∈ ev.rightLow.origin, q.Valid tag) ∧
        KeyOwned12 tickets owned' (hiExt' ev.old) ev.leftHigh ∧
        KeyOwned12 tickets owned' (loExt' ev.sibling) ev.rightLow) ∧
      nonFleet owned resSet slot ≤ nonFleet owned' resSet' slot' ∧
      fleetCap resSet slot ≤ fleetCap resSet' slot' ∧
      fleetCredit resSet' slot' = fleetCredit resSet slot ∧
      t.reg (nR S 5) = nodeArW' ∧ t.reg (nR S 15) = rootW' ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  cases hb : b with
  | mk bRes bEvs bFresh =>
    cases bRes with
    | one a =>
      simp only [hb] at hevQ hevsOk hevParInit hpendTwo hm r1213 ⊢
      have hpendF : pend = false := by
        cases hp : pend with
        | false => rfl
        | true => obtain ⟨⟨a0, b0, hbad⟩, _⟩ := hpendTwo hp; cases hbad
      subst hpendF
      have hbr : (Comparison.equal (nR S 13) (nR S 19)).target s = some true := by
        simp [Comparison.target, r1213.2, r19]
      let t := s.put (nR S 15) (.ptr (addr (nodeId hRoot a)))
      have hev1 : (assign (.copy (nR S 12) (nR S 15)) : Script (NavRegs S) 12).exec s = some t := by
        simp [assign, Script.exec, Atom.exec, Assignment.eval, Store.put, r1213.1, t]
      have step1 := ((assign (.copy (nR S 12) (nR S 15)) : Script (NavRegs S) 12).sound (nR S 17) hev1).1
      have hcost1 : (assign (.copy (nR S 12) (nR S 15)) : Script (NavRegs S) 12).cost ≤ 2 := by simp [assign, Script.cost]
      obtain ⟨hlnkA, hvalA, htA⟩ := hm.growthOk
      have hliveEqTop : liveNodes.toFinset = (rootNodes (.live hRoot a)).toFinset := by
        simpa [AscentPath.outsideNodes, growthNodes, rootNodes] using hm.liveEq
      have hnav' : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
          resSet lineSet slot (.ptr (addr (nodeId hRoot a))) nodeArW lineArW nodeOrder lineOrder
          ⟨⟨.live hRoot a, bFresh, RecordKeys.publish extents0 ws⟩, db, bounds⟩ :=
        hm.inv.toNavRep hliveEqTop ⟨rfl, htA⟩ hm.growthNd
          (fun u hu => (hm.liveFresh u (List.mem_toFinset.mp (hliveEqTop ▸ List.mem_toFinset.mpr hu))).1)
      have hiso' : PagesIsolated addr pgSlot owned resSet slot (rootNodes (.live hRoot a)) := fun v hv =>
        hiso v (List.mem_toFinset.mp (hliveEqTop ▸ List.mem_toFinset.mpr hv))
      have hevsOk' : ∀ ev ∈ bEvs.reverse,
          ev.old ∈ rootNodes (.live hRoot a) ∧ ev.sibling ∈ rootNodes (.live hRoot a) ∧
          ev.parent ∈ rootNodes (.live hRoot a) ∧
          (∀ q ∈ ev.leftHigh.origin, q.Valid tag) ∧ (∀ q ∈ ev.rightLow.origin, q.Valid tag) ∧
          KeyOwned12 tickets owned (hiExt ev.old) ev.leftHigh ∧
          KeyOwned12 tickets owned (loExt ev.sibling) ev.rightLow := fun ev hev => by
        obtain ⟨ho, hs, hp, vh, vl, kh, kl⟩ := hevsOk ev hev
        refine ⟨ho, hs, ?_, vh, vl, kh, kl⟩
        exact List.mem_toFinset.mp (hliveEqTop ▸ List.mem_toFinset.mpr (hp.elim id (fun h => by cases h.1)))
      refine ⟨t, c, e, addr, loExt, hiExt, pgSlot, owned, evRows, resSet, slot,
        .ptr (addr (nodeId hRoot a)), nodeArW, nodeOrder, _,
        (Routine.branch_runs hbr step1).mono le_rfl (by omega), by omega,
        hheap, hdisEO, hdisEF, hdisOF, hevKeys,
        by rw [show t.reg (nR S 16) = s.reg (nR S 16) from Function.update_of_ne (nR_ne (by decide : (16 : Fin 20) ≠ 15)) ..]
           exact hevQ.toEventChain_of_false,
        hnav', hlnkA, hvalA, hiso', heNil, hevsOk', le_rfl, le_rfl, rfl,
        (Function.update_of_ne (nR_ne (by decide : (5 : Fin 20) ≠ 15)) ..).trans r5,
        Function.update_self ..,
        fun k hk => Function.update_of_ne (nR_ne (by rcases hk with rfl | rfl | rfl | rfl <;> decide)) ..⟩
    | two a b2 =>
      simp only [hb] at hevQ hevsOk hevParInit hevParLast hpendTopIff hm r1213 ⊢
      have hbr : (Comparison.equal (nR S 13) (nR S 19)).target s = some false := by
        simp [Comparison.target, r1213.2, r19]
      obtain ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', evRows', resSet', slot', rootW', nodeArW',
          nodeOrder', w2, run2, hw2, htHeap, hdisEO', hdisEF', hdisOF', hevKeys', hevCh', hnav', hlnk', hval',
          hiso', heNil', hevsOk', hnf', hcap', hcred', ht5, ht15, htKeep⟩ :=
        putRootFinishTwo_runs S s hheap hdisEO hdisEF hdisOF hevKeys hevNd hevQ hevsOk hevParInit hevParLast
          (hpendTopIff ⟨a, b2, rfl⟩) hm hiso heNil r5 r1213.1 r1213.2 r19
      exact ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', evRows', resSet', slot', rootW', nodeArW',
        nodeOrder', _, (Routine.branch_runs hbr run2).mono le_rfl (by omega), by omega,
        htHeap, hdisEO', hdisEF', hdisOF', hevKeys', hevCh', hnav', hlnk', hval', hiso', heNil', hevsOk',
        by omega, by omega, hcred', ht5, ht15, htKeep⟩

end PutRootFinish

/-! ### 3. `polyNavPut S`: Complete `RecordKeys.put g x m.tree` -/

section PolyNavPut
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Complete 12-field B-tree insertion routine implementing `RecordKeys.put g x m.tree`.
Inputs: `nR 5 = nodeArW`, `nR 9 = g`, `nR 10 = aKey`, `nR 15 = rootW`, `nR 18 = uFb`, `nR 19 = .nil`.
Outputs: `nR 5 = nodeArW'`, `nR 15 = rootW'`, `nR 16 = evHeadW`, preserving `nR 9, 10, 18, 19`. -/
def polyNavPut (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .branch (.equal (nR S 15) (nR S 19))
    (putEmpty S)
    (.seq (nR S 17) (putDescend S)
    (.seq (nR S 17) (putLeaf S)
    (.seq (nR S 17) (putAscend S)
      (putRootFinish S))))

theorem polyNavPut_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m aKey uFb}
    {g : ℕ} {x : RecordKeys.Key} {fb : RecordKeys.Row}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = owned ∪ frame) (hdisOF : owned.Disjoint frame)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hlnk : rootPageLinked m.tree.root)
    (hval : match m.tree.root with | .empty => True | .live h t => treeValidKeys tag h t)
    (hiso : PagesIsolated addr pgSlot owned resSet slot (rootNodes m.tree.root))
    (heNil : ∀ k ref i, e k ref i = .nil)
    (hg1 : 1 ≤ g)
    (hx : KeyOwned12 tickets frame aKey x) (vx : ∀ r ∈ x.origin, r.Valid tag)
    (hfb : PointAt12 frame uFb fb) (hfbV : fb.Valid tag)
    (r5 : s.reg (nR S 5) = nodeArW)
    (r9 : s.reg (nR S 9) = .scalar (g : ℝ))
    (r10 : s.reg (nR S 10) = .ptr aKey)
    (r15 : s.reg (nR S 15) = rootW)
    (r18 : s.reg (nR S 18) = .ptr uFb)
    (r19 : s.reg (nR S 19) = .nil) :
    let z := RecordKeys.put g x m.tree
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory) (e' : Registry.Native.Extra)
      (addr' loExt' hiExt' : ℕ → ℕ) (pgSlot' : ℕ → PageSlot) (owned' evRows' : Rows 12)
      (evAddrs' : List ℕ) (resSet' : Finset ℕ) (slot' : ℕ → Slot S) (rootW' nodeArW' : Word)
      (nodeOrder' : List ℕ) (work : ℕ),
      (polyNavPut S).Runs s t work
        (frame.keys.card + 8 * nonFleet owned' resSet' slot' + fleetCap resSet' slot' + S.spaceC + 100) ∧
      work ≤ (S.rate + cmpClock12 + 1500) * z.time ∧
      t.heap = evRows' ∪ (owned' ∪ frame) ∧
      evRows'.Disjoint owned' ∧ evRows'.Disjoint frame ∧ owned'.Disjoint frame ∧
      evRows'.keys = evAddrs'.toFinset ∧ evAddrs'.Nodup ∧
      evAddrs'.length ≤ nonFleet owned' resSet' slot' ∧
      EventChain c' loExt' hiExt' evRows' (t.reg (nR S 16)) z.ret.events.reverse evAddrs' ∧
      NavRep S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet' lineSet slot' rootW' nodeArW' lineArW nodeOrder' lineOrder { m with tree := z.ret.state } ∧
      rootPageLinked z.ret.state.root ∧
      (match z.ret.state.root with | .empty => True | .live h t0 => treeValidKeys tag h t0) ∧
      PagesIsolated addr' pgSlot' owned' resSet' slot' (rootNodes z.ret.state.root) ∧
      (∀ k ref i, e' k ref i = .nil) ∧
      (∀ ev ∈ z.ret.events.reverse,
        ev.old ∈ rootNodes z.ret.state.root ∧ ev.sibling ∈ rootNodes z.ret.state.root ∧
        ev.parent ∈ rootNodes z.ret.state.root ∧
        (∀ q ∈ ev.leftHigh.origin, q.Valid tag) ∧ (∀ q ∈ ev.rightLow.origin, q.Valid tag) ∧
        KeyOwned12 tickets owned' (hiExt' ev.old) ev.leftHigh ∧
        KeyOwned12 tickets owned' (loExt' ev.sibling) ev.rightLow) ∧
      nonFleet owned resSet slot ≤ nonFleet owned' resSet' slot' ∧
      fleetCap resSet slot ≤ fleetCap resSet' slot' ∧
      fleetCap resSet' slot' ≤ fleetCap resSet slot + S.spaceC * nonFleet owned' resSet' slot' ∧
      fleetCredit resSet' slot' = fleetCredit resSet slot ∧
      t.reg (nR S 5) = nodeArW' ∧ t.reg (nR S 15) = rootW' ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  cases hrt : m.tree.root with
  | empty =>
    have hrootW : rootW = .nil := by have := hn.tree; rw [hrt] at this; exact this
    subst hrootW
    have hbr : (Comparison.equal (nR S 15) (nR S 19)).target s = some true := by
      simp [Comparison.target, r15, r19]
    obtain ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', resSet', slot', rootW', nodeArW',
        nodeOrder', wE, runE, hwE, htH, hdisO'F, hnav', hlnk', hval', hevCh', hiso', heNilFn,
        hnf', hcap', hcred', ht5, ht15, ht16, htKeep⟩ :=
      putEmpty_runs S s hheap hdisOF hn hrt hx vx r5 r10
    have hsSz : s.size + S.spaceC + 9 ≤ frame.keys.card + 8 * nonFleet owned' resSet' slot' + fleetCap resSet' slot' + S.spaceC + 100 := by
      show s.heap.keys.card + S.spaceC + 9 ≤ _
      rw [hheap, rows_union_card hdisOF]
      have h1 := hn.bkt.owned_card_le; omega
    have hzTime : (RecordKeys.put g x m.tree).time = 8 := by simp [RecordKeys.put, hrt]
    have hzEvs : (RecordKeys.put g x m.tree).ret.events = [] := by simp [RecordKeys.put, hrt]
    refine ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', ∅, [], resSet', slot', rootW', nodeArW',
      nodeOrder', _, (Routine.branch_runs hbr runE).mono le_rfl (by omega),
      by rw [hzTime]; omega,
      by rw [Finmap.empty_union]; exact htH,
      (fun _ h => by cases h), (fun _ h => by cases h), hdisO'F, by simp, List.nodup_nil, Nat.zero_le _,
      hevCh', hnav', hlnk', hval', hiso', heNilFn heNil,
      (by rw [hzEvs]; intro _ h; cases h),
      by omega, by omega, fleetCap_le_of_same_db hn hnav', hcred', ht5, ht15, htKeep⟩
  | live hRoot tRoot =>
    have hrtAt := hn.tree; rw [hrt] at hrtAt
    obtain ⟨hrootW, _⟩ := hrtAt
    have hbr : (Comparison.equal (nR S 15) (nR S 19)).target s = some false := by
      simp [Comparison.target, r15, hrootW, r19]
    rw [hrt] at hlnk hval
    -- Stage 1: `putDescend S`
    obtain ⟨s1, stkRows, w1, step1, hw1, hs1h, hdisSO, hdisSF, hastk1, hanc1, htLeaf, hvalLeaf, hs1_15, hs1Keep⟩ :=
      putDescend_runs S s hheap hdisOF hn hrt hlnk hval hx vx hfb hfbV r10 r15 r18 r19
    let d := (AscentPath.top (t := tRoot)).descend x hlnk
    -- Stage 2: `putLeaf S`
    have hrootNodesEq : rootNodes m.tree.root = treeNodes hRoot tRoot := by rw [hrt]; rfl
    obtain ⟨s2, c2, e2, addr2, loExt2, hiExt2, pgSlot2, owned2, resSet2, slot2, nodeArW2, nodeOrder2,
        liveNodes2, w2, step2, hw2, hs2h, hdisS_O2, hdisO2_F, hmid2, hastk2, _, hiso2, heNil2Fn,
        hnf2, hcap2, hcred2, hs2_5, hs2_11, hs2_1213, hs2_14, hs2_16, hs2Keep⟩ :=
      putLeaf_runs S (rootPar := m.tree.fresh) s1 hs1h hdisSO hdisSF hdisOF
        (hrootNodesEq ▸ navRep_toStructInv hn) (hrootNodesEq ▸ hiso)
        (hrootNodesEq ▸ hn.nodesNd) (hrootNodesEq ▸ hn.nodesFresh)
        htLeaf hvalLeaf hanc1 hastk1 hx vx hfb hfbV
        ((hs1Keep 5 (by simp)).trans r5) ((hs1Keep 10 (by simp)).trans r10) hs1_15
        ((hs1Keep 18 (by simp)).trans r18) ((hs1Keep 19 (by simp)).trans r19)
    let cmp := RecordKeys.test (.key x) (.key d.1.2)
    let lg0 := RecordKeys.initial x d.1 (m.tree.fresh + 1) cmp.ret
    have hlg0Evs : lg0.batch.events = [] := by
      dsimp only [lg0]; cases cmp.ret <;> rfl
    -- Stage 3: `putAscend S`
    obtain ⟨s3, c3, e3, addr3, loExt3, hiExt3, pgSlot3, owned3, evRows3, evAddrs3, pend3,
        resSet3, slot3, nodeArW3, nodeOrder3, liveNodes3, w3, step3, hw3, hs3h, hdisE3_O3, hdisE3_F,
        hdisO3_F, hevKeys3, hevNd3, hevLen3, hevQ3, hevsOk3, hevParInit3, hevParLast3, hpendTwo3,
        hpendTopIff3, hmid3, hiso3, heNil3, hnf3, hcap3, hcred3, hs3_5, hs3_1213, hs3Keep⟩ :=
      putAscend_runs S (g := g) (extents0 := m.tree.extents) s2 hs2h hdisS_O2 hdisSF hdisO2_F
        hlg0Evs hmid2 hiso2 hastk2 hg1 (heNil2Fn heNil)
        hs2_5 ((hs2Keep 9 (by simp)).trans ((hs1Keep 9 (by simp)).trans r9))
        hs2_1213 hs2_14 hs2_16 ((hs2Keep 19 (by simp)).trans ((hs1Keep 19 (by simp)).trans r19))
    -- Stage 4: `putRootFinish S`
    obtain ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', evRows', resSet', slot', rootW',
        nodeArW', nodeOrder', w4, step4, hw4, htH, hdisE'_O', hdisE'_F, hdisO'_F, hevKeys',
        hevCh', hnav', hlnk', hval', hiso', heNil', hevsOk', hnf4, hcap4, hcred4, ht5, ht15, htKeep⟩ :=
      putRootFinish_runs S s3 hs3h hdisE3_O3 hdisE3_F hdisO3_F hevKeys3 hevNd3 hevQ3 hevsOk3
        hevParInit3 hevParLast3 hpendTwo3 hpendTopIff3 hmid3 hiso3 heNil3 hs3_5 hs3_1213
        ((hs3Keep 19 (by simp)).trans ((hs2Keep 19 (by simp)).trans ((hs1Keep 19 (by simp)).trans r19)))
    -- Connect `d.2.1.replay g m.tree.fresh lg0.batch lg0.writes` to `RecordKeys.growWrites` and `RecordKeys.put`!
    obtain ⟨hrepRet, hrepTime⟩ := growWrites_eq_descent_replay g m.tree.fresh (m.tree.fresh + 1) x hlnk
    let gz := RecordKeys.growWrites g x m.tree.fresh (m.tree.fresh + 1) hRoot tRoot
    have hrep1Eq : (d.2.1.replay g m.tree.fresh lg0.batch lg0.writes).ret.1 = gz.ret.batch := congrArg Prod.fst hrepRet
    have hrep2Eq : (d.2.1.replay g m.tree.fresh lg0.batch lg0.writes).ret.2 = gz.ret.writes := congrArg Prod.snd hrepRet
    have hputStateEq : (RecordKeys.put g x m.tree).ret.state =
        (let r := match (d.2.1.replay g m.tree.fresh lg0.batch lg0.writes).ret.1.result with
          | .one a => (RecordKeys.Root.live hRoot a, (d.2.1.replay g m.tree.fresh lg0.batch lg0.writes).ret.2)
          | .two a b2 =>
            let p := RecordKeys.pair m.tree.fresh a b2
            (RecordKeys.Root.live (hRoot + 1) p, RecordKeys.self (hRoot + 1) p :: (d.2.1.replay g m.tree.fresh lg0.batch lg0.writes).ret.2)
         ⟨r.1, (d.2.1.replay g m.tree.fresh lg0.batch lg0.writes).ret.1.fresh, RecordKeys.publish m.tree.extents r.2⟩) := by
      simp only [RecordKeys.put, hrt, hrep1Eq, hrep2Eq]
      cases gz.ret.batch.result <;> rfl
    have hputEvsEq : (RecordKeys.put g x m.tree).ret.events =
        (d.2.1.replay g m.tree.fresh lg0.batch lg0.writes).ret.1.events := by
      simp only [RecordKeys.put, hrt, hrep1Eq]
      cases gz.ret.batch.result <;> rfl
    have hputTimeGe : d.2.2 + (d.2.1.replay g m.tree.fresh lg0.batch lg0.writes).time + 10 ≤
        (RecordKeys.put g x m.tree).time := by
      simp only [RecordKeys.put, hrt]
      have h1 := hrepTime
      change d.2.2 + cmp.time + lg0.clock + (d.2.1.replay g m.tree.fresh lg0.batch lg0.writes).time =
        (RecordKeys.growWrites g x m.tree.fresh (m.tree.fresh + 1) hRoot tRoot).time at h1
      cases (RecordKeys.growWrites g x m.tree.fresh (m.tree.fresh + 1) hRoot tRoot).ret.batch.result <;>
        (dsimp only; clear * - h1; omega)
    -- Assemble routine run, space peak, and work bound
    have htot : (polyNavPut S).Runs s t _ _ :=
      Routine.branch_runs hbr
        (Routine.seq_runs (nR S 17) step1
        (Routine.seq_runs (nR S 17) step2
        (Routine.seq_runs (nR S 17) step3 step4)))
    have hs0Sz : s.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot := by
      show s.heap.keys.card ≤ _
      rw [hheap, rows_union_card hdisOF]
      have h1 := hn.bkt.owned_card_le; omega
    have hs1Sz : s1.size ≤ frame.keys.card + 2 * nonFleet owned resSet slot + fleetCap resSet slot + 2 :=
      step1.output_size
    have hs3Sz : s3.size ≤ frame.keys.card + 2 * nonFleet owned3 resSet3 slot3 + fleetCap resSet3 slot3 := by
      show s3.heap.keys.card ≤ _
      rw [hs3h, rows_union_card (rows_disj_union_right.mpr ⟨hdisE3_O3, hdisE3_F⟩), rows_union_card hdisO3_F]
      have h1 : evRows3.keys.card = evAddrs3.length := by rw [hevKeys3, List.toFinset_card_of_nodup hevNd3]
      have h2 := hmid3.inv.bkt.owned_card_le; omega
    have hnavFinal : NavRep S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet' lineSet slot' rootW' nodeArW' lineArW nodeOrder' lineOrder { m with tree := (RecordKeys.put g x m.tree).ret.state } := by
      rw [hputStateEq]; exact hnav'
    refine ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', evRows', evAddrs3, resSet', slot', rootW',
      nodeArW', nodeOrder', _,
      htot.mono le_rfl (by clear * - hs0Sz hs1Sz hs3Sz hnf2 hnf3 hnf4 hcap2 hcap3 hcap4; omega),
      ?_, htH, hdisE'_O', hdisE'_F, hdisO'_F, hevKeys', hevNd3, by omega,
      by rw [hputEvsEq]; exact hevCh', hnavFinal,
      by rw [hputStateEq]; exact hlnk',
      by rw [hputStateEq]; exact hval',
      by rw [hputStateEq]; exact hiso',
      heNil',
      by rw [hputEvsEq, hputStateEq]; exact hevsOk',
      by omega, by omega, fleetCap_le_of_same_db hn hnavFinal,
      hcred4.trans (hcred3.trans hcred2), ht5, ht15,
      fun k hk => (htKeep k hk).trans ((hs3Keep k hk).trans ((hs2Keep k hk).trans
        (hs1Keep k (by rcases hk with rfl | rfl | rfl | rfl <;> simp))))⟩
    · have hm1 : (cmpClock12 + 100) * d.2.2 ≤ (S.rate + cmpClock12 + 1500) * d.2.2 :=
        Nat.mul_le_mul_right _ (by omega)
      have hm2 : (S.rate + 1420) * (d.2.1.replay g m.tree.fresh lg0.batch lg0.writes).time ≤
          (S.rate + cmpClock12 + 1500) * (d.2.1.replay g m.tree.fresh lg0.batch lg0.writes).time :=
        Nat.mul_le_mul_right _ (by omega)
      have hm3 : 2 * S.rate + cmpClock12 + 1000 ≤ (S.rate + cmpClock12 + 1500) * 10 := by clear * -; omega
      have hsum := Nat.mul_le_mul_left (S.rate + cmpClock12 + 1500) hputTimeGe
      rw [Nat.mul_add, Nat.mul_add] at hsum
      dsimp only [d, lg0, cmp] at hw1 hw2 hw3 hm1 hm2 hsum
      clear * - hw1 hw2 hw3 hw4 hm1 hm2 hm3 hsum; omega

end PolyNavPut

/-! ### 4. `polyNavInsertKey S`: Complete `RecordKeys.insertKey` -/

section PolyNavInsertKey
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Embedding of `NavRegs S` into `NavRegs S + 4` (with 4 extra save registers for preserving
`nodeArW'`, `g`, `aKey`, `rootW'` across `polyNavSplits S`). -/
abbrev embNav (S : PhysSecondary hp X) : Fin (NavRegs S) ↪ Fin (NavRegs S + 4) := Fin.castAddEmb 4

abbrev svReg (S : PhysSecondary hp X) (k : Fin 4) : Fin (NavRegs S + 4) := Fin.natAdd (NavRegs S) k

theorem embNav_ne_svReg (S : PhysSecondary hp X) (j : Fin (NavRegs S)) (k : Fin 4) :
    Fin.castAdd 4 j ≠ svReg S k := fun h => by
  have := congrArg Fin.val h; simp [svReg] at this; omega

/-- Complete 12-field `RecordKeys.insertKey` routine: runs `polyNavPut S`, saves `nR 5, 9, 10, 15`,
runs `polyNavSplits S` (releasing 100% of `evRows`), and restores `nR 5, 9, 10, 15`. -/
def polyNavInsertKey (S : PhysSecondary hp X) : Routine (NavRegs S + 4) 12 :=
  .seq (embNav S (nR S 17)) (RegisterMap.program (polyNavPut S) (embNav S))
  (.seq (embNav S (nR S 17))
    ((ops [.assignment (.copy (embNav S (nR S 5)) (svReg S 0)),
           .assignment (.copy (embNav S (nR S 9)) (svReg S 1)),
           .assignment (.copy (embNav S (nR S 10)) (svReg S 2)),
           .assignment (.copy (embNav S (nR S 15)) (svReg S 3))] : Script (NavRegs S + 4) 12).code (embNav S (nR S 17)))
  (.seq (embNav S (nR S 17)) (RegisterMap.program (polyNavSplits S) (embNav S))
    ((ops [.assignment (.copy (svReg S 0) (embNav S (nR S 5))),
           .assignment (.copy (svReg S 1) (embNav S (nR S 9))),
           .assignment (.copy (svReg S 2) (embNav S (nR S 10))),
           .assignment (.copy (svReg S 3) (embNav S (nR S 15)))] : Script (NavRegs S + 4) 12).code (embNav S (nR S 17)))))

/-- Polymorphic rate constant for `polyNavInsertKey S`. -/
def insertKeyRate (S : PhysSecondary hp X) : ℕ :=
  polyNavRate S + S.rate + cmpClock12 + 1600

/-- The balanced capacity estimate charges new nodes once across a sequence of insertions. -/
theorem polyNavInsertKey_balance_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m aKey uFb}
    {g : ℕ} {x : RecordKeys.Key} {fb : RecordKeys.Row}
    (s : Store (NavRegs S + 4) 12)
    (hheap : s.heap = owned ∪ frame) (hdisOF : owned.Disjoint frame)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hvalDB : BucketMemory.Valid hp.toVerticalHeap point m.db)
    (hlnk : rootPageLinked m.tree.root)
    (hval : match m.tree.root with | .empty => True | .live h t => treeValidKeys tag h t)
    (hiso : PagesIsolated addr pgSlot owned resSet slot (rootNodes m.tree.root))
    (heNil : ∀ k ref i, e k ref i = .nil)
    (vbnd : ∀ i ∈ lineSet,
      (∀ q ∈ (m.bounds i).1.origin, q.Valid tag) ∧ (∀ q ∈ (m.bounds i).2.origin, q.Valid tag))
    (hg1 : 1 ≤ g)
    (hx : KeyOwned12 tickets frame aKey x) (vx : ∀ r ∈ x.origin, r.Valid tag)
    (hfb : PointAt12 frame uFb fb) (hfbV : fb.Valid tag)
    (r5 : s.reg (embNav S (nR S 5)) = nodeArW)
    (r9 : s.reg (embNav S (nR S 9)) = .scalar (g : ℝ))
    (r10 : s.reg (embNav S (nR S 10)) = .ptr aKey)
    (r15 : s.reg (embNav S (nR S 15)) = rootW)
    (r18 : s.reg (embNav S (nR S 18)) = .ptr uFb)
    (r19 : s.reg (embNav S (nR S 19)) = .nil) :
    let z := RecordKeys.insertKey hp.toVerticalHeap point g m x
    let zC := RecordKeys.insertKey (costHeap D) point g ⟨m.tree, shadowDB m.db, m.bounds⟩ x
    ∃ (t : Store (NavRegs S + 4) 12) (c' : Registry.Native.Directory) (e' : Registry.Native.Extra)
      (addr' loExt' hiExt' : ℕ → ℕ) (pgSlot' : ℕ → PageSlot) (owned' : Rows 12)
      (resSet' : Finset ℕ) (slot' : ℕ → Slot S) (rootW' nodeArW' : Word)
      (nodeOrder' : List ℕ) (work : ℕ),
      (polyNavInsertKey S).Runs s t work
        (frame.keys.card + (S.spaceC + 9) * nonFleet owned' resSet' slot' +
          fleetCap resSet slot + lineSet.card + S.spaceC + 100) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      NavRep S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet' lineSet slot' rootW' nodeArW' lineArW nodeOrder' lineOrder z.ret.data ∧
      rootPageLinked z.ret.data.tree.root ∧
      (match z.ret.data.tree.root with | .empty => True | .live h t0 => treeValidKeys tag h t0) ∧
      PagesIsolated addr' pgSlot' owned' resSet' slot' (rootNodes z.ret.data.tree.root) ∧
      (∀ k ref i, e' k ref i = .nil) ∧
      nonFleet owned resSet slot ≤ nonFleet owned' resSet' slot' ∧
      fleetCap resSet' slot' ≤ fleetCap resSet slot + S.spaceC * nonFleet owned' resSet' slot' ∧
      fleetCap resSet' slot' + S.spaceC * (rootNodes m.tree.root).toFinset.card ≤
        fleetCap resSet slot + S.spaceC * (rootNodes z.ret.data.tree.root).toFinset.card ∧
      work + fleetCredit resSet' slot' ≤ fleetCredit resSet slot + insertKeyRate S * zC.time ∧
      t.reg (embNav S (nR S 5)) = nodeArW' ∧ t.reg (embNav S (nR S 15)) = rootW' ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 →
        t.reg (embNav S (nR S k)) = s.reg (embNav S (nR S k))) := by
  -- Step 1: `polyNavPut S` via `embNav S`
  obtain ⟨t1Sub, c', e', addr', loExt', hiExt', pgSlot', owned1, evRows1, evAddrs1, resSet', slot1,
      rootW', nodeArW', nodeOrder', w1, run1Sub, hw1, ht1h, hdisE1_O1, hdisE1_F, hdisO1_F,
      hevKeys1, hevNd1, hevLen1, hevCh1, hnav1, hlnk1, hval1, hiso1, heNil', hevsOk1,
      hnf1, hcap1, hcap1Up, hcred1, ht1_5, ht1_15, ht1Keep⟩ :=
    polyNavPut_runs S ⟨s.reg ∘ embNav S, s.heap⟩ hheap hdisOF hn hlnk hval hiso heNil hg1 hx vx hfb hfbV
      r5 r9 r10 r15 r18 r19
  obtain ⟨s1, step1, hs1h, hs1Emb, _⟩ := regMap_emb_runs (polyNavPut S) (embNav S) s run1Sub
  -- Step 2: save `nR 5, 9, 10, 15` into `svReg 0..3`
  let s2 := (((s1.put (svReg S 0) nodeArW').put (svReg S 1) (.scalar (g : ℝ))).put
    (svReg S 2) (.ptr aKey)).put (svReg S 3) rootW'
  have hs1_5 : s1.reg (Fin.castAdd 4 (nR S 5)) = nodeArW' := (hs1Emb _).trans ht1_5
  have hs1_9 : s1.reg (Fin.castAdd 4 (nR S 9)) = .scalar (g : ℝ) := (hs1Emb _).trans ((ht1Keep 9 (by simp)).trans r9)
  have hs1_10 : s1.reg (Fin.castAdd 4 (nR S 10)) = .ptr aKey := (hs1Emb _).trans ((ht1Keep 10 (by simp)).trans r10)
  have hs1_15 : s1.reg (Fin.castAdd 4 (nR S 15)) = rootW' := (hs1Emb _).trans ht1_15
  have hs1_18 : s1.reg (embNav S (nR S 18)) = .ptr uFb := (hs1Emb _).trans ((ht1Keep 18 (by simp)).trans r18)
  have hs1_19 : s1.reg (embNav S (nR S 19)) = .nil := (hs1Emb _).trans ((ht1Keep 19 (by simp)).trans r19)
  have hev2 : (ops [.assignment (.copy (embNav S (nR S 5)) (svReg S 0)),
           .assignment (.copy (embNav S (nR S 9)) (svReg S 1)),
           .assignment (.copy (embNav S (nR S 10)) (svReg S 2)),
           .assignment (.copy (embNav S (nR S 15)) (svReg S 3))] : Script (NavRegs S + 4) 12).exec s1 = some s2 := by
    have hneES : ∀ (j : Fin (NavRegs S)) k, Fin.castAdd 4 j ≠ svReg S k := embNav_ne_svReg S
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs1_5, hs1_9, hs1_10, hs1_15, hneES, s2]
  have step2 := ((ops _).sound (embNav S (nR S 17)) hev2).1
  have hcost2 : (ops [.assignment (.copy (embNav S (nR S 5)) (svReg S 0)),
           .assignment (.copy (embNav S (nR S 9)) (svReg S 1)),
           .assignment (.copy (embNav S (nR S 10)) (svReg S 2)),
           .assignment (.copy (embNav S (nR S 15)) (svReg S 3))] : Script (NavRegs S + 4) 12).cost ≤ 8 := by simp [ops, Script.cost]
  -- Step 3: `polyNavSplits S` via `embNav S`
  have hs2Emb : ∀ j : Fin (NavRegs S), s2.reg (embNav S j) = s1.reg (embNav S j) := fun j => by
    have hneES : ∀ (j : Fin (NavRegs S)) k, Fin.castAdd 4 j ≠ svReg S k := embNav_ne_svReg S
    simp [s2, Store.put, hneES]
  have hrevRev : (RecordKeys.put g x m.tree).ret.events.reverse.reverse = (RecordKeys.put g x m.tree).ret.events :=
    List.reverse_reverse _
  obtain ⟨t3Sub, owned', slot', w3, run3Sub, ht3h, hdisO'_F, hnav3, hnf3, hkept3, hcap3, hcred3, ht3Keep⟩ :=
    polyNavSplits_runs S (RecordKeys.put g x m.tree).ret.events.reverse evAddrs1
      ⟨s2.reg ∘ embNav S, s2.heap⟩ (hs1h.trans ht1h) hdisE1_O1 hdisE1_F hdisO1_F hevKeys1 hevNd1
      (by change EventChain c' loExt' hiExt' evRows1 (s2.reg (embNav S (nR S 16))) _ _
          rw [hs2Emb, hs1Emb]; exact hevCh1)
      hnav1 hvalDB hevsOk1 vbnd hfbV hfb ((hs2Emb _).trans hs1_18) ((hs2Emb _).trans hs1_19)
  obtain ⟨s3, step3, hs3h, hs3Emb, hs3Out⟩ := regMap_emb_runs (polyNavSplits S) (embNav S) s2 run3Sub
  have hs3Sv : ∀ k : Fin 4, s3.reg (svReg S k) = s2.reg (svReg S k) := fun k =>
    hs3Out (svReg S k) (fun ⟨j, hj⟩ => embNav_ne_svReg S j k hj)
  -- Step 4: restore `nR 5, 9, 10, 15`
  let t := (((s3.put (embNav S (nR S 5)) nodeArW').put (embNav S (nR S 9)) (.scalar (g : ℝ))).put
    (embNav S (nR S 10)) (.ptr aKey)).put (embNav S (nR S 15)) rootW'
  have hneSv : ∀ a b : Fin 4, a ≠ b → svReg S a ≠ svReg S b := fun a b h eq => h (by
    have := congrArg Fin.val eq; simp [svReg] at this; exact Fin.ext this)
  have hev4 : (ops [.assignment (.copy (svReg S 0) (embNav S (nR S 5))),
           .assignment (.copy (svReg S 1) (embNav S (nR S 9))),
           .assignment (.copy (svReg S 2) (embNav S (nR S 10))),
           .assignment (.copy (svReg S 3) (embNav S (nR S 15)))] : Script (NavRegs S + 4) 12).exec s3 = some t := by
    have h0 : s3.reg (svReg S 0) = nodeArW' := by rw [hs3Sv 0]; simp [s2, Store.put, hneSv 0 1 (by decide), hneSv 0 2 (by decide), hneSv 0 3 (by decide)]
    have h1 : s3.reg (svReg S 1) = .scalar (g : ℝ) := by rw [hs3Sv 1]; simp [s2, Store.put, hneSv 1 2 (by decide), hneSv 1 3 (by decide)]
    have h2 : s3.reg (svReg S 2) = .ptr aKey := by rw [hs3Sv 2]; simp [s2, Store.put, hneSv 2 3 (by decide)]
    have h3 : s3.reg (svReg S 3) = rootW' := by rw [hs3Sv 3]; simp [s2, Store.put]
    have hneSE : ∀ k j, svReg S k ≠ Fin.castAdd 4 j := fun k j => (embNav_ne_svReg S j k).symm
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, h0, h1, h2, h3, hneSE, t]
  have step4 := ((ops _).sound (embNav S (nR S 17)) hev4).1
  have hcost4 : (ops [.assignment (.copy (svReg S 0) (embNav S (nR S 5))),
           .assignment (.copy (svReg S 1) (embNav S (nR S 9))),
           .assignment (.copy (svReg S 2) (embNav S (nR S 10))),
           .assignment (.copy (svReg S 3) (embNav S (nR S 15)))] : Script (NavRegs S + 4) 12).cost ≤ 8 := by simp [ops, Script.cost]
  have htot : (polyNavInsertKey S).Runs s t _ _ :=
    Routine.seq_runs (embNav S (nR S 17)) step1
    (Routine.seq_runs (embNav S (nR S 17)) step2
    (Routine.seq_runs (embNav S (nR S 17)) step3 step4))
  -- Preserve `PagesIsolated` via `PagesIsolated.of_nonFleetKept`
  have hiso' : PagesIsolated addr' pgSlot' owned' resSet' slot' (rootNodes (RecordKeys.put g x m.tree).ret.state.root) :=
    PagesIsolated.of_nonFleetKept (navRep_toStructInv hnav1) hnav3.bkt hkept3 heNil' hiso1
  -- Sizes and work
  have hs1Sz : s1.size ≤ frame.keys.card + 8 * nonFleet owned1 resSet' slot1 + fleetCap resSet' slot1 + S.spaceC + 100 :=
    step1.output_size
  have hs3Sz : s3.size ≤ frame.keys.card + nonFleet owned1 resSet' slot1 + fleetCap resSet' slot1 + evAddrs1.length + lineSet.card + 3 :=
    step3.output_size
  have hnfEq : nonFleet owned' resSet' slot' = nonFleet owned1 resSet' slot1 := hnf3
  have hzDataEq : (RecordKeys.insertKey hp.toVerticalHeap point g m x).ret.data =
      { { m with tree := (RecordKeys.put g x m.tree).ret.state } with
        db := (RecordKeys.splits hp.toVerticalHeap point m.bounds m.db (RecordKeys.put g x m.tree).ret.events.reverse.reverse).ret.data } := by
    rw [hrevRev]; rfl
  have hzCTime : (RecordKeys.insertKey (costHeap D) point g ⟨m.tree, shadowDB m.db, m.bounds⟩ x).time =
      (RecordKeys.put g x m.tree).time +
      (RecordKeys.splits (costHeap D) point m.bounds (shadowDB m.db) (RecordKeys.put g x m.tree).ret.events.reverse.reverse).time + 1 := by
    rw [hrevRev]; rfl
  refine ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', resSet', slot', rootW', nodeArW', nodeOrder', _,
    htot.mono le_rfl (by
      simp only [max_le_iff]
      have hcapBound : fleetCap resSet' slot1 ≤ fleetCap resSet slot + S.spaceC * nonFleet owned' resSet' slot' := by
        rw [hnfEq]; exact hcap1Up
      have hmul : 8 * nonFleet owned' resSet' slot' + S.spaceC * nonFleet owned' resSet' slot' ≤
          (S.spaceC + 9) * nonFleet owned' resSet' slot' := by
        rw [Nat.add_mul]; clear * -; omega
      clear * - hs1Sz hs3Sz hevLen1 hnfEq hcapBound hmul; omega),
    hs3h.trans ht3h, hdisO'_F,
    by rw [hzDataEq]; exact hnav3, hlnk1, hval1, hiso', heNil',
    by omega, by rw [hnfEq]; exact hcap3.trans hcap1Up,
    (Nat.add_le_add_right hcap3 _).trans (fleetCap_balance_of_same_db hn hnav1), ?_,
    by simp [t, Store.put, nR_eq_iff],
    by simp [t, Store.put],
    fun k hk => ?_⟩
  · rw [hzCTime]
    have hR1 : S.rate + cmpClock12 + 1500 ≤ insertKeyRate S := by dsimp [insertKeyRate]; omega
    have hR2 : polyNavRate S + 30 ≤ insertKeyRate S := by dsimp [insertKeyRate]; omega
    have hR3 : 25 ≤ insertKeyRate S := by dsimp [insertKeyRate]; omega
    have hm1 := Nat.mul_le_mul_right (RecordKeys.put g x m.tree).time hR1
    have hm2 := Nat.mul_le_mul_right
      (RecordKeys.splits (costHeap D) point m.bounds (shadowDB m.db) (RecordKeys.put g x m.tree).ret.events.reverse.reverse).time hR2
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    dsimp only at hcred3
    clear * - hw1 hcost2 hcost4 hcred1 hcred3 hm1 hm2 hR3; omega
  · rcases hk with rfl | rfl | rfl | rfl
    · simp [t, Store.put, nR_eq_iff]; exact r9.symm
    · simp [t, Store.put, nR_eq_iff]; exact r10.symm
    · simp [t, Store.put, nR_eq_iff]
      exact ((hs3Emb _).trans ((ht3Keep 18 (.inl rfl)).trans ((hs2Emb _).trans hs1_18))).trans r18.symm
    · simp [t, Store.put, nR_eq_iff]
      exact ((hs3Emb _).trans ((ht3Keep 19 (.inr rfl)).trans ((hs2Emb _).trans hs1_19))).trans r19.symm

/-- Single-insertion interface with the capacity charge bounded by the final structural size. -/
theorem polyNavInsertKey_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m aKey uFb}
    {g : ℕ} {x : RecordKeys.Key} {fb : RecordKeys.Row}
    (s : Store (NavRegs S + 4) 12)
    (hheap : s.heap = owned ∪ frame) (hdisOF : owned.Disjoint frame)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hvalDB : BucketMemory.Valid hp.toVerticalHeap point m.db)
    (hlnk : rootPageLinked m.tree.root)
    (hval : match m.tree.root with | .empty => True | .live h t => treeValidKeys tag h t)
    (hiso : PagesIsolated addr pgSlot owned resSet slot (rootNodes m.tree.root))
    (heNil : ∀ k ref i, e k ref i = .nil)
    (vbnd : ∀ i ∈ lineSet,
      (∀ q ∈ (m.bounds i).1.origin, q.Valid tag) ∧ (∀ q ∈ (m.bounds i).2.origin, q.Valid tag))
    (hg1 : 1 ≤ g)
    (hx : KeyOwned12 tickets frame aKey x) (vx : ∀ r ∈ x.origin, r.Valid tag)
    (hfb : PointAt12 frame uFb fb) (hfbV : fb.Valid tag)
    (r5 : s.reg (embNav S (nR S 5)) = nodeArW)
    (r9 : s.reg (embNav S (nR S 9)) = .scalar (g : ℝ))
    (r10 : s.reg (embNav S (nR S 10)) = .ptr aKey)
    (r15 : s.reg (embNav S (nR S 15)) = rootW)
    (r18 : s.reg (embNav S (nR S 18)) = .ptr uFb)
    (r19 : s.reg (embNav S (nR S 19)) = .nil) :
    let z := RecordKeys.insertKey hp.toVerticalHeap point g m x
    let zC := RecordKeys.insertKey (costHeap D) point g ⟨m.tree, shadowDB m.db, m.bounds⟩ x
    ∃ (t : Store (NavRegs S + 4) 12) (c' : Registry.Native.Directory) (e' : Registry.Native.Extra)
      (addr' loExt' hiExt' : ℕ → ℕ) (pgSlot' : ℕ → PageSlot) (owned' : Rows 12)
      (resSet' : Finset ℕ) (slot' : ℕ → Slot S) (rootW' nodeArW' : Word)
      (nodeOrder' : List ℕ) (work : ℕ),
      (polyNavInsertKey S).Runs s t work
        (frame.keys.card + (S.spaceC + 9) * nonFleet owned' resSet' slot' +
          fleetCap resSet slot + lineSet.card + S.spaceC + 100) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      NavRep S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet' lineSet slot' rootW' nodeArW' lineArW nodeOrder' lineOrder z.ret.data ∧
      rootPageLinked z.ret.data.tree.root ∧
      (match z.ret.data.tree.root with | .empty => True | .live h t0 => treeValidKeys tag h t0) ∧
      PagesIsolated addr' pgSlot' owned' resSet' slot' (rootNodes z.ret.data.tree.root) ∧
      (∀ k ref i, e' k ref i = .nil) ∧
      nonFleet owned resSet slot ≤ nonFleet owned' resSet' slot' ∧
      fleetCap resSet' slot' ≤ fleetCap resSet slot + S.spaceC * nonFleet owned' resSet' slot' ∧
      work + fleetCredit resSet' slot' ≤ fleetCredit resSet slot + insertKeyRate S * zC.time ∧
      t.reg (embNav S (nR S 5)) = nodeArW' ∧ t.reg (embNav S (nR S 15)) = rootW' ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 →
        t.reg (embNav S (nR S k)) = s.reg (embNav S (nR S k))) := by
  obtain ⟨t, c', e', addr', lo', hi', pg', o, res, sl, root, nodes, ord, w, run, he, hd,
    nav, link, valid, iso, en, nf, cap, _, tail⟩ :=
    polyNavInsertKey_balance_runs S s hheap hdisOF hn hvalDB hlnk hval hiso heNil vbnd hg1
      hx vx hfb hfbV r5 r9 r10 r15 r18 r19
  exact ⟨t, c', e', addr', lo', hi', pg', o, res, sl, root, nodes, ord, w, run, he, hd,
    nav, link, valid, iso, en, nf, cap, tail⟩

end PolyNavInsertKey

end DCH.Unified.Bootstrap.PolyNav
