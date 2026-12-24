module

public import DCH.Unified.Bootstrap.Functor.NavRoot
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


theorem safe_polyNavPut_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m aKey uFb}
    {g : ℕ} {x : RecordKeys.Key} {fb : RecordKeys.Row}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = owned ∪ frame) (hdisOF : owned.Disjoint frame)
    (hn : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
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
      SafeNav S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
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
      safe_putEmpty_runs S s hheap hdisOF hn hrt hx vx r5 r10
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
      by omega, by omega, safe_fleetCap_le_of_same_db hn hnav', hcred', ht5, ht15, htKeep⟩
  | live hRoot tRoot =>
    have hrtAt := hn.tree; rw [hrt] at hrtAt
    obtain ⟨hrootW, _⟩ := hrtAt
    have hbr : (Comparison.equal (nR S 15) (nR S 19)).target s = some false := by
      simp [Comparison.target, r15, hrootW, r19]
    rw [hrt] at hlnk hval
    obtain ⟨s1, stkRows, w1, step1, hw1, hs1h, hdisSO, hdisSF, hastk1, hanc1, htLeaf, hvalLeaf, hs1_15, hs1Keep⟩ :=
      putDescend_runs S s hheap hdisOF hn.forget hrt hlnk hval hx vx hfb hfbV r10 r15 r18 r19
    let d := (AscentPath.top (t := tRoot)).descend x hlnk
    have hrootNodesEq : rootNodes m.tree.root = treeNodes hRoot tRoot := by rw [hrt]; rfl
    obtain ⟨s2, c2, e2, addr2, loExt2, hiExt2, pgSlot2, owned2, resSet2, slot2, nodeArW2, nodeOrder2,
        liveNodes2, w2, step2, hw2, hs2h, hdisS_O2, hdisO2_F, hmid2, hastk2, _, hiso2, heNil2Fn,
        hnf2, hcap2, hcred2, hs2_5, hs2_11, hs2_1213, hs2_14, hs2_16, hs2Keep⟩ :=
      safe_putLeaf_runs S (rootPar := m.tree.fresh) s1 hs1h hdisSO hdisSF hdisOF
        (hrootNodesEq ▸ safe_navRep_toStructInv hn) (hrootNodesEq ▸ hiso)
        (hrootNodesEq ▸ hn.nodesNd) (hrootNodesEq ▸ hn.nodesFresh)
        htLeaf hvalLeaf hanc1 hastk1 hx vx hfb hfbV
        ((hs1Keep 5 (by simp)).trans r5) ((hs1Keep 10 (by simp)).trans r10) hs1_15
        ((hs1Keep 18 (by simp)).trans r18) ((hs1Keep 19 (by simp)).trans r19)
    let cmp := RecordKeys.test (.key x) (.key d.1.2)
    let lg0 := RecordKeys.initial x d.1 (m.tree.fresh + 1) cmp.ret
    have hlg0Evs : lg0.batch.events = [] := by
      dsimp only [lg0]; cases cmp.ret <;> rfl
    obtain ⟨s3, c3, e3, addr3, loExt3, hiExt3, pgSlot3, owned3, evRows3, evAddrs3, pend3,
        resSet3, slot3, nodeArW3, nodeOrder3, liveNodes3, w3, step3, hw3, hs3h, hdisE3_O3, hdisE3_F,
        hdisO3_F, hevKeys3, hevNd3, hevLen3, hevQ3, hevsOk3, hevParInit3, hevParLast3, hpendTwo3,
        hpendTopIff3, hmid3, hiso3, heNil3, hnf3, hcap3, hcred3, hs3_5, hs3_1213, hs3Keep⟩ :=
      safe_putAscend_runs S (g := g) (extents0 := m.tree.extents) s2 hs2h hdisS_O2 hdisSF hdisO2_F
        hlg0Evs hmid2 hiso2 hastk2 hg1 (heNil2Fn heNil)
        hs2_5 ((hs2Keep 9 (by simp)).trans ((hs1Keep 9 (by simp)).trans r9))
        hs2_1213 hs2_14 hs2_16 ((hs2Keep 19 (by simp)).trans ((hs1Keep 19 (by simp)).trans r19))
    obtain ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', evRows', resSet', slot', rootW',
        nodeArW', nodeOrder', w4, step4, hw4, htH, hdisE'_O', hdisE'_F, hdisO'_F, hevKeys',
        hevCh', hnav', hlnk', hval', hiso', heNil', hevsOk', hnf4, hcap4, hcred4, ht5, ht15, htKeep⟩ :=
      safe_putRootFinish_runs S s3 hs3h hdisE3_O3 hdisE3_F hdisO3_F hevKeys3 hevNd3 hevQ3 hevsOk3
        hevParInit3 hevParLast3 hpendTwo3 hpendTopIff3 hmid3 hiso3 heNil3 hs3_5 hs3_1213
        ((hs3Keep 19 (by simp)).trans ((hs2Keep 19 (by simp)).trans ((hs1Keep 19 (by simp)).trans r19)))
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
    have hnavFinal : SafeNav S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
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
      by omega, by omega, safe_fleetCap_le_of_same_db hn hnavFinal,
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

theorem safe_polyNavInsertKey_balance_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m aKey uFb}
    {g : ℕ} {x : RecordKeys.Key} {fb : RecordKeys.Row}
    (s : Store (NavRegs S + 4) 12)
    (hheap : s.heap = owned ∪ frame) (hdisOF : owned.Disjoint frame)
    (hn : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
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
      SafeNav S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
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
  obtain ⟨t1Sub, c', e', addr', loExt', hiExt', pgSlot', owned1, evRows1, evAddrs1, resSet', slot1,
      rootW', nodeArW', nodeOrder', w1, run1Sub, hw1, ht1h, hdisE1_O1, hdisE1_F, hdisO1_F,
      hevKeys1, hevNd1, hevLen1, hevCh1, hnav1, hlnk1, hval1, hiso1, heNil', hevsOk1,
      hnf1, hcap1, hcap1Up, hcred1, ht1_5, ht1_15, ht1Keep⟩ :=
    safe_polyNavPut_runs S ⟨s.reg ∘ embNav S, s.heap⟩ hheap hdisOF hn hlnk hval hiso heNil hg1 hx vx hfb hfbV
      r5 r9 r10 r15 r18 r19
  obtain ⟨s1, step1, hs1h, hs1Emb, _⟩ := regMap_emb_runs (polyNavPut S) (embNav S) s run1Sub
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
  have hs2Emb : ∀ j : Fin (NavRegs S), s2.reg (embNav S j) = s1.reg (embNav S j) := fun j => by
    have hneES : ∀ (j : Fin (NavRegs S)) k, Fin.castAdd 4 j ≠ svReg S k := embNav_ne_svReg S
    simp [s2, Store.put, hneES]
  have hrevRev : (RecordKeys.put g x m.tree).ret.events.reverse.reverse = (RecordKeys.put g x m.tree).ret.events :=
    List.reverse_reverse _
  obtain ⟨t3Sub, owned', slot', w3, run3Sub, ht3h, hdisO'_F, hnav3, hnf3, hkept3, hcap3, hcred3, ht3Keep⟩ :=
    safe_polyNavSplits_runs S (RecordKeys.put g x m.tree).ret.events.reverse evAddrs1
      ⟨s2.reg ∘ embNav S, s2.heap⟩ (hs1h.trans ht1h) hdisE1_O1 hdisE1_F hdisO1_F hevKeys1 hevNd1
      (by change EventChain c' loExt' hiExt' evRows1 (s2.reg (embNav S (nR S 16))) _ _
          rw [hs2Emb, hs1Emb]; exact hevCh1)
      hnav1 hvalDB hevsOk1 vbnd hfbV hfb ((hs2Emb _).trans hs1_18) ((hs2Emb _).trans hs1_19)
  obtain ⟨s3, step3, hs3h, hs3Emb, hs3Out⟩ := regMap_emb_runs (polyNavSplits S) (embNav S) s2 run3Sub
  have hs3Sv : ∀ k : Fin 4, s3.reg (svReg S k) = s2.reg (svReg S k) := fun k =>
    hs3Out (svReg S k) (fun ⟨j, hj⟩ => embNav_ne_svReg S j k hj)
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
  have hiso' : PagesIsolated addr' pgSlot' owned' resSet' slot' (rootNodes (RecordKeys.put g x m.tree).ret.state.root) :=
    PagesIsolated.safe_of_nonFleetKept (safe_navRep_toStructInv hnav1) hnav3.bkt hkept3 heNil' hiso1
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
    (Nat.add_le_add_right hcap3 _).trans (safe_fleetCap_balance_of_same_db hn hnav1), ?_,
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

end DCH.Unified.Bootstrap.PolyNav
