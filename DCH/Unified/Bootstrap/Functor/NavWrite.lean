module

public import DCH.Unified.Bootstrap.Functor.NavPrepare
public import DCH.Unified.Bootstrap.PolyNavRun
import all DCH.Unified.Bootstrap.PolyNavRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyNav
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open IntervalTree.Sentinels.Symbolic RecordKeys
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (nodeId)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open CostShadow PolyFleet PolyPage PolyPageOps PolyPageEdit PolyPageRepair
open PolyNavSplit PolyNavAlloc PolyNavZipper PolyNavPutStep PrimaryCallList
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}


theorem safe_isolated_key {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      rootW nodeArW lineArW nodeOrder lineOrder m} {o : Rows 12} {j r k}
    (hn : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (h : PagesIsolated addr pgSlot o resSet slot (rootNodes m.tree.root))
    (hk : KeyOwned12 tickets (o.insert j r) j k) :
    PagesIsolated addr pgSlot (o.insert j r) resSet slot (rootNodes m.tree.root) := by
  intro u hu x row rd nf np na f a ha
  by_cases hx : x = j
  · subst x
    have hm := hk.ptrs row rd (Fin.castAdd 4 f) a ha
    intro hp
    exact Finset.disjoint_left.mp hn.ticketsDisjStruct hm
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hu, Finset.mem_union_right _ hp⟩)))
  · rw [Finmap.lookup_insert_of_ne _ hx] at rd
    exact h u hu x row rd nf np na f a ha

theorem safe_writeOwned_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m i}
    {d : Option RecordKeys.Target} {fb : RecordKeys.Row} {uALo uAHi uCLo uCHi uFb : ℕ}
    (s : Store (NavRegs S) 12) (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hn : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hval : BucketMemory.Valid hp.toVerticalHeap point m.db)
    (iso : PagesIsolated addr pgSlot owned resSet slot (rootNodes m.tree.root))
    (en : ∀ k ref i, e k ref i = .nil)
    (hiMem : i ∈ lineSet)
    (hfbV : fb.Valid tag) (hfb : PointAt12 s.heap uFb fb)
    (vexts : ∀ u ∈ rootNodes m.tree.root,
      (∀ r ∈ (m.tree.extents u).lo.origin, r.Valid tag) ∧
      (∀ r ∈ (m.tree.extents u).hi.origin, r.Valid tag))
    (hd : match d with
      | none => True
      | some tg =>
        tg.placement.node ∈ rootNodes m.tree.root ∧
        (∀ r ∈ tg.placement.lo.origin, r.Valid tag) ∧
        (∀ r ∈ tg.placement.hi.origin, r.Valid tag) ∧
        KeyAt12 s.heap uALo tg.placement.lo ∧ KeyAt12 s.heap uAHi tg.placement.hi ∧
        KeyOwned12 tickets frame uCLo tg.chunk.1 ∧ KeyOwned12 tickets frame uCHi tg.chunk.2)
    (r0 : s.reg (nR S 0) = .ptr (c.nodes.address (.line i)))
    (r1 : s.reg (nR S 1) = d.elim .nil (fun tg => .ptr (addr tg.placement.node)))
    (r2 : ∀ tg, d = some tg → s.reg (nR S 2) = .ptr uALo)
    (r3 : ∀ tg, d = some tg → s.reg (nR S 3) = .ptr uAHi)
    (r4 : ∀ tg, d = some tg → s.reg (nR S 4) = .ptr uCLo)
    (r5 : ∀ tg, d = some tg → s.reg (nR S 5) = .ptr uCHi)
    (r18 : s.reg (nR S 18) = .ptr uFb) (r19 : s.reg (nR S 19) = .nil) :
    let z := RecordKeys.write hp.toVerticalHeap point m i d
    ∃ t owned' slot' work,
      (polyNavWrite S).Runs s t work
        (frame.keys.card + nonFleet owned resSet slot + max (fleetCap resSet slot) (fleetCap resSet slot') +
          S.spaceC + (m.db.links.actual.owner i).elim 0 (fun u => m.db.links.actual.count u) + 6) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
        resSet lineSet slot' rootW nodeArW lineArW nodeOrder lineOrder z.ret.data ∧
      nonFleet owned' resSet slot' = nonFleet owned resSet slot ∧
      WritesKept c loBnd hiBnd lineSet resSet slot slot' owned owned' ∧
      PagesIsolated addr pgSlot owned' resSet slot' (rootNodes m.tree.root) ∧
      work + fleetCredit resSet slot' ≤
        fleetCredit resSet slot +
          polyNavRate S * (RecordKeys.write (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ i d).time ∧
      (∀ k : Fin 20, (11 ≤ k.val ∧ k.val ≤ 16) ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  have hdNode : ∀ tg, d = some tg → tg.placement.node ∈ rootNodes m.tree.root := fun tg htg => by
    subst htg; exact hd.1
  obtain ⟨s1, run1, hs1h, hs1_6, hs1_7, hs1keep⟩ :=
    writeLoadOwners_runs S s hheap hn.forget hiMem hdNode r0 r1 r19
  have hs1Sz : s1.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot := by
    change s1.heap.keys.card ≤ _
    rw [hs1h, hheap, Finmap.keys_union, Finset.card_union_of_disjoint]
    · have := hn.bkt.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro x h1 h2; exact hdis x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)
  have hs1_0 : s1.reg (nR S 0) = .ptr (c.nodes.address (.line i)) := (hs1keep 0 (by decide) (by decide) (by decide)).trans r0
  have hs1_1 : s1.reg (nR S 1) = d.elim .nil (fun tg => .ptr (addr tg.placement.node)) :=
    (hs1keep 1 (by decide) (by decide) (by decide)).trans r1
  have hs1_18 : s1.reg (nR S 18) = .ptr uFb := (hs1keep 18 (by decide) (by decide) (by decide)).trans r18
  have hs1_19 : s1.reg (nR S 19) = .nil := (hs1keep 19 (by decide) (by decide) (by decide)).trans r19
  let adj := RecordKeys.adjust hp.toVerticalHeap point m.tree m.db i (d.map RecordKeys.Target.placement)
  let adjC := RecordKeys.adjust (costHeap D) point m.tree (shadowDB m.db) i (d.map RecordKeys.Target.placement)
  have hshAdj : shadowDB adj.ret.data = adjC.ret.data := by
    cases d with
    | none => rfl
    | some tg =>
      cases hown : m.db.links.actual.owner i with
      | none =>
        simp only [adj, adjC, Option.map_some, RecordKeys.adjust, shadowDB, hown, BucketMemory.place]
        congr 1; funext v
        by_cases hvu : v = tg.placement.node
        · subst hvu; simpa using shadowStore_put hp.toVerticalHeap (m.db.heaps tg.placement.node) (hval.2.1 tg.placement.node).1 (point i)
        · simp [hvu]
      | some u =>
        simp only [adj, adjC, Option.map_some, RecordKeys.adjust, shadowDB, hown]
        split
        · rfl
        · have hshEr : shadowDB (BucketMemory.erase hp.toVerticalHeap point m.db i).ret =
              (BucketMemory.erase (costHeap D) point (shadowDB m.db) i).ret := by
            simp only [BucketMemory.erase, shadowDB, hown]
            congr 1; funext v
            by_cases hvu : v = u
            · rw [hvu]
              have hmemP : point i ∈ Columns.Dictionary.contents (m.db.heaps u).members :=
                (hval.2.2 (point i) u).mpr ⟨i, hown, rfl⟩
              simpa using shadowStore_erase hp.toVerticalHeap (m.db.heaps u) (hval.2.1 u) (point i) hmemP
            · simp [hvu]
          have hvalEr := (BucketMemory.erase_ok hp.toVerticalHeap point m.db hval hn.bkt.distinct i).1
          change shadowDB (BucketMemory.place hp.toVerticalHeap point
            (BucketMemory.erase hp.toVerticalHeap point m.db i).ret i (some tg.placement.node)).ret =
            (BucketMemory.place (costHeap D) point
              (BucketMemory.erase (costHeap D) point (shadowDB m.db) i).ret i (some tg.placement.node)).ret
          rw [← hshEr]
          dsimp only [BucketMemory.place, shadowDB]
          congr 1; funext v
          by_cases hvu : v = tg.placement.node
          · subst hvu
            simpa using shadowStore_put hp.toVerticalHeap
              ((BucketMemory.erase hp.toVerticalHeap point m.db i).ret.heaps tg.placement.node)
              (hvalEr.2.1 tg.placement.node).1 (point i)
          · simp [hvu]
  have hadjRun : ∃ s2 owned2 slot2 wAdj,
      (writeAdjust S).Runs s1 s2 wAdj
        (frame.keys.card + nonFleet owned resSet slot + max (fleetCap resSet slot) (fleetCap resSet slot2) +
          (m.db.links.actual.owner i).elim 0 (fun u => m.db.links.actual.count u) + 2) ∧
      s2.heap = owned2 ∪ frame ∧ owned2.Disjoint frame ∧
      SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned2
        resSet lineSet slot2 rootW nodeArW lineArW nodeOrder lineOrder { m with db := adj.ret.data } ∧
      nonFleet owned2 resSet slot2 = nonFleet owned resSet slot ∧
      NonFleetKept c resSet slot slot2 owned owned2 ∧
      fleetCap resSet slot2 ≤ fleetCap resSet slot + S.spaceC ∧
      wAdj + fleetCredit resSet slot2 ≤ fleetCredit resSet slot + (polyRate S + 2 * cmpClock12 + 120) * adjC.time ∧
      (∀ k : Fin 20, k ≠ 8 → k ≠ 9 → k ≠ 10 → k ≠ 17 → s2.reg (nR S k) = s1.reg (nR S k)) := by
    cases d with
    | none =>
      have hbr : (Comparison.equal (nR S 1) (nR S 19)).target s1 = some true := by
        simp [Comparison.target, hs1_1, hs1_19]
      refine ⟨s1, owned, slot, 1,
        (Routine.branch_runs hbr (Routine.skip_runs s1)).mono le_rfl (by omega),
        hs1h.trans hheap, hdis, hn, rfl, NonFleetKept.refl .., by omega, by simp [adjC, RecordKeys.adjust]; omega, fun _ _ _ _ _ => rfl⟩
    | some tg =>
      obtain ⟨huTgt, vALo, vAHi, hALoF, hAHiF, _, _⟩ := hd
      have huTgtLive : Incidence.Ref.head tg.placement.node ∈ c.nodes.live := (hn.liveHeads _).mpr huTgt
      have hbr1 : (Comparison.equal (nR S 1) (nR S 19)).target s1 = some false := by
        simp [Comparison.target, hs1_1, hs1_19]
      cases hown : m.db.links.actual.owner i with
      | none =>
        have hbr2 : (Comparison.equal (nR S 6) (nR S 19)).target s1 = some true := by
          simp [Comparison.target, hs1_6, hown, Registry.Native.page, Incidence.Native.ownerWord, hs1_19]
        let s1a := (s1.put (embFl S (hi S 0)) (.ptr (c.nodes.address (.line i)))).put
          (embFl S (hi S 1)) (.ptr (c.nodes.address (.head tg.placement.node)))
        have hev1a : (ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
               .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).exec s1 = some s1a := by
          simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
            hs1_0, hs1_7, Registry.Native.page, Incidence.Native.ownerWord, nR_ne_embFl, s1a]
        have step1a := ((ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
               .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).sound (nR S 17) hev1a).1
        have hhi01 : embFl S (hi S 0) ≠ embFl S (hi S 1) := by
          intro eq; have := congrArg Fin.val ((embFl S).injective eq); simp [PolyFleet.hi] at this
        obtain ⟨tPl, owned2, slot2, wPl, runPl, htPlh, hdis2, hbkt2, hnf2, hkept2, hcap2, hcred2, _⟩ :=
          safe_polyPlace_runs S (RegisterMap.gather (embFl S) s1a) (hs1h.trans hheap) hdis hn.bkt hval hown
            ((hn.liveLines i).mpr hiMem) huTgtLive
            (by simp [RegisterMap.gather, s1a, Store.put, hhi01])
            (by simp [RegisterMap.gather, s1a, Store.put])
        have runPlL := RegisterMap.runs (polyPlace S) (embFl S) s1a.reg runPl
        rw [RegisterMap.store_gather] at runPlL
        let s2 := RegisterMap.store (embFl S) s1a.reg tPl
        have hrun : (writeAdjust S).Runs s1 s2 _ _ :=
          Routine.branch_runs (P := Routine.skip (NavRegs S) 12) hbr1
            (Routine.branch_runs hbr2 (Routine.seq_runs (nR S 17) step1a runPlL))
        have hfresh2 : ∀ u, u ∉ rootNodes m.tree.root →
            (BucketMemory.place hp.toVerticalHeap point m.db i (some tg.placement.node)).ret.heaps u =
              SecondaryStore.empty hp.toVerticalHeap :=
          db_freshEmpty_of_active hn.liveHeads hn.freshEmpty huTgtLive _
        have hn2 := hn.after_fleet hbkt2 hkept2 hfresh2
        have hcapUp2 : fleetCap resSet slot2 ≤ fleetCap resSet slot + S.spaceC := by
          have hsum : ∀ (st1 st2 : BucketMemory.State V) (sl1 sl2 : ℕ → Slot S),
              SafeBuckets S c e addr point owned resSet sl1 st1 →
              SafeBuckets S c e addr point owned2 resSet sl2 st2 →
              (∀ v ∈ rootNodes m.tree.root, (st2.heaps v).epoch.history ≤ (st1.heaps v).epoch.history +
                if v = tg.placement.node then 1 else 0) →
              fleetCap resSet sl2 ≤ fleetCap resSet sl1 + S.spaceC := by
            intro st1 st2 sl1 sl2 hb1 hb2 hle
            unfold fleetCap
            have h1 : ∑ r ∈ resSet, S.spaceC * (1 + S.history (sl2 r).state) ≤
                ∑ r ∈ resSet, (S.spaceC * (1 + S.history (sl1 r).state) +
                  if r = addr tg.placement.node then S.spaceC else 0) := by
              refine Finset.sum_le_sum fun r hr => ?_
              rw [hn.resEq] at hr
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
              have hvL : Incidence.Ref.head v ∈ c.nodes.live := (hn.liveHeads v).mpr (List.mem_toFinset.mp hv)
              have hh1 := (hb1.pages v hvL).2.2.2.2
              have hh2 := (hb2.pages v hvL).2.2.2.2
              have hvle := hle v (List.mem_toFinset.mp hv)
              rw [hh1, hh2]
              by_cases hvEq : v = tg.placement.node
              · subst hvEq; simp only [ite_true] at hvle ⊢
                have h1' := Nat.mul_le_mul_left S.spaceC (show 1 + (st2.heaps tg.placement.node).epoch.history ≤ (1 + (st1.heaps tg.placement.node).epoch.history) + 1 by omega)
                calc S.spaceC * (1 + (st2.heaps tg.placement.node).epoch.history)
                    ≤ S.spaceC * ((1 + (st1.heaps tg.placement.node).epoch.history) + 1) := h1'
                  _ = S.spaceC * (1 + (st1.heaps tg.placement.node).epoch.history) + S.spaceC := by rw [Nat.mul_add, Nat.mul_one]
              · have hrNe : addr v ≠ addr tg.placement.node := fun eq => hvEq (hb1.pageInj v tg.placement.node hvL huTgtLive eq)
                simp only [hvEq, hrNe, ite_false, Nat.add_zero] at hvle ⊢
                exact Nat.mul_le_mul_left S.spaceC (by omega)
            rw [Finset.sum_add_distrib] at h1
            have h2 : (∑ r ∈ resSet, if r = addr tg.placement.node then S.spaceC else 0) ≤ S.spaceC := by
              rw [Finset.sum_ite_eq']; split <;> omega
            omega
          refine hsum m.db (BucketMemory.place hp.toVerticalHeap point m.db i (some tg.placement.node)).ret slot slot2 hn.bkt hbkt2 ?_
          intro v _
          by_cases hv : v = tg.placement.node
          · subst hv; simp only [ite_true, BucketMemory.place, Function.update_self, SecondaryStore.put]
            split
            · dsimp only; omega
            · dsimp only [SecondaryStore.insert, Rebuild.Epoch.insert]; omega
          · simp [BucketMemory.place, hv]
        refine ⟨s2, owned2, slot2, _,
          hrun.mono le_rfl (by
            have hs1aSz : s1a.size = s1.size := rfl
            have hs1aSz' : (RegisterMap.gather (embFl S) s1a).size = s1.size := rfl
            omega),
          htPlh, hdis2, by simpa [adj, RecordKeys.adjust, hown] using hn2, hnf2, hkept2, hcapUp2, ?_, ?_⟩
        · have hadjC : adjC.time = (BucketMemory.place (costHeap D) point (shadowDB m.db) i (some tg.placement.node)).time + 2 := by
            simp [adjC, RecordKeys.adjust, shadowDB, hown]
          have hcost1a : (ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
                 .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
          have hrate : S.rate + 180 ≤ polyRate S + 2 * cmpClock12 + 120 := by dsimp [polyRate]; omega
          have hmul := Nat.mul_le_mul_right (BucketMemory.place (costHeap D) point (shadowDB m.db) i (some tg.placement.node)).time hrate
          rw [hadjC, Nat.mul_add]
          have hpos : 1 ≤ polyRate S + 2 * cmpClock12 + 120 := by omega
          nlinarith only [hcred2, hcost1a, hmul, hpos]
        · intro k _ _ _ _
          have h1' : s2.reg (nR S k) = s1a.reg (nR S k) :=
            RegisterMap.outside (embFl S) s1a.reg tPl.reg (fun j => (nR_ne_embFl S k j).symm)
          rw [h1']; simp [s1a, Store.put, nR_ne_embFl]
      | some u =>
        have huLive : Incidence.Ref.head u ∈ c.nodes.live := hn.bkt.reg.room .actual i u hown
        have huMem : u ∈ rootNodes m.tree.root := (hn.liveHeads u).mp huLive
        have hbr2 : (Comparison.equal (nR S 6) (nR S 19)).target s1 = some false := by
          simp [Comparison.target, hs1_6, hown, Registry.Native.page, Incidence.Native.ownerWord, hs1_19]
        have hs1_6u : s1.reg (nR S 6) = .ptr (c.nodes.address (.head u)) := by
          simpa [hown, Registry.Native.page, Incidence.Native.ownerWord] using hs1_6
        obtain ⟨s1f, runF, hs1fh, hs1f_8, hs1f_9, hs1f_10, hs1fkeep⟩ :=
          writeTestFits_runs S s1 (hs1h.trans hheap) hn.forget hfbV vALo vAHi (vexts u huMem).1 (vexts u huMem).2
            huMem (hs1h.symm ▸ hALoF) (hs1h.symm ▸ hAHiF) (hs1h.symm ▸ hfb)
            ((hs1keep 2 (by decide) (by decide) (by decide)).trans (r2 tg rfl))
            ((hs1keep 3 (by decide) (by decide) (by decide)).trans (r3 tg rfl))
            hs1_6u hs1_18 hs1_19
        have hltL : (Comparison.less (nR S 9) (nR S 8)).target s1f =
            some (decide ((RecordKeys.test (.key tg.placement.lo) (.key (m.tree.extents u).lo)).ret = .lt)) := by
          cases ho : (RecordKeys.test (.key tg.placement.lo) (.key (m.tree.extents u).lo)).ret <;>
            simp [Comparison.target, hs1f_9, hs1f_8, ho, Perturb.Sparse.Physical.encode]
        have hltR : (Comparison.less (nR S 10) (nR S 8)).target s1f =
            some (decide ((RecordKeys.test (.key (m.tree.extents u).hi) (.key tg.placement.hi)).ret = .lt)) := by
          cases ho : (RecordKeys.test (.key (m.tree.extents u).hi) (.key tg.placement.hi)).ret <;>
            simp [Comparison.target, hs1f_10, hs1f_8, ho, Perturb.Sparse.Physical.encode]
        have hs1fSz : s1f.size = s1.size := congrArg (fun h : Rows 12 => h.keys.card) hs1fh
        by_cases hfits : ((m.tree.extents u).fits tg.placement.lo tg.placement.hi).ret = true
        · have hnotL : (RecordKeys.test (.key tg.placement.lo) (.key (m.tree.extents u).lo)).ret ≠ .lt := by
            simp [RecordKeys.Site.fits] at hfits; exact hfits.1
          have hnotR : (RecordKeys.test (.key (m.tree.extents u).hi) (.key tg.placement.hi)).ret ≠ .lt := by
            simp [RecordKeys.Site.fits] at hfits; exact hfits.2
          have hbrL : (Comparison.less (nR S 9) (nR S 8)).target s1f = some false := by simpa [hnotL] using hltL
          have hbrR : (Comparison.less (nR S 10) (nR S 8)).target s1f = some false := by simpa [hnotR] using hltR
          have hrun : (writeAdjust S).Runs s1 s1f _ _ :=
            Routine.branch_runs (P := Routine.skip (NavRegs S) 12) hbr1
              (Routine.branch_runs (P := navCallPlace S) hbr2
                (Routine.seq_runs (nR S 17) runF
                  (Routine.branch_runs hbrL (Routine.branch_runs hbrR (Routine.skip_runs s1f)))))
          refine ⟨s1f, owned, slot, _, hrun.mono le_rfl (by omega),
            hs1fh.trans (hs1h.trans hheap), hdis,
            by simpa [adj, RecordKeys.adjust, hown, hfits] using hn, rfl, NonFleetKept.refl .., by omega, ?_, hs1fkeep⟩
          have hadjC : adjC.time ≥ 5 := by simp [adjC, RecordKeys.adjust, shadowDB, hown, hfits]
          have h1 : 2 * cmpClock12 + 90 ≤ (polyRate S + 2 * cmpClock12 + 120) * 5 := by omega
          have h2 := Nat.mul_le_mul_left (polyRate S + 2 * cmpClock12 + 120) hadjC
          omega
        · -- `fits = false` → run `navCallErase` then `navCallPlace`!
          have hfitsF : ((m.tree.extents u).fits tg.placement.lo tg.placement.hi).ret = false :=
            Bool.eq_false_iff.mpr hfits
          have horLt : (RecordKeys.test (.key tg.placement.lo) (.key (m.tree.extents u).lo)).ret = .lt ∨
              (RecordKeys.test (.key (m.tree.extents u).hi) (.key tg.placement.hi)).ret = .lt := by
            simp only [RecordKeys.Site.fits, decide_eq_true_eq, not_and_or, not_not] at hfits; exact hfits
          have hs1f_0 : s1f.reg (nR S 0) = .ptr (c.nodes.address (.line i)) :=
            (hs1fkeep 0 (by decide) (by decide) (by decide) (by decide)).trans hs1_0
          have hs1f_7 : s1f.reg (nR S 7) = .ptr (c.nodes.address (.head tg.placement.node)) := by
            simpa [Registry.Native.page, Incidence.Native.ownerWord] using
              (hs1fkeep 7 (by decide) (by decide) (by decide) (by decide)).trans hs1_7
          let sEr0 := s1f.put (embFl S (hi S 0)) (.ptr (c.nodes.address (.line i)))
          have hevEr0 : (assign (.copy (nR S 0) (embFl S (hi S 0))) : Script (NavRegs S) 12).exec s1f = some sEr0 := by
            simp [assign, Script.exec, Atom.exec, Assignment.eval, hs1f_0, sEr0]
          have stepEr0 := ((assign (.copy (nR S 0) (embFl S (hi S 0))) : Script (NavRegs S) 12).sound (nR S 17) hevEr0).1
          obtain ⟨tEr, ownedEr, slotEr, wEr, runEr, htErh, hdisEr, hbktEr, hnfEr, hkeptEr, hcapEr, hcredEr, _⟩ :=
            safe_polyErase_runs S (RegisterMap.gather (embFl S) sEr0) (hs1fh.trans (hs1h.trans hheap)) hdis
              hn.bkt hval ((hn.liveLines i).mpr hiMem) (by simp [RegisterMap.gather, sEr0, Store.put])
          have runErL := RegisterMap.runs (polyErase S) (embFl S) sEr0.reg runEr
          rw [RegisterMap.store_gather] at runErL
          let sEr := RegisterMap.store (embFl S) sEr0.reg tEr
          have hsErnR : ∀ k : Fin 20, sEr.reg (nR S k) = s1f.reg (nR S k) := fun k => by
            have h1' : sEr.reg (nR S k) = sEr0.reg (nR S k) :=
              RegisterMap.outside (embFl S) sEr0.reg tEr.reg (fun j => (nR_ne_embFl S k j).symm)
            rw [h1']; simp [sEr0, Store.put, nR_ne_embFl]
          have hfreshEr : ∀ v, v ∉ rootNodes m.tree.root →
              (BucketMemory.erase hp.toVerticalHeap point m.db i).ret.heaps v =
                SecondaryStore.empty hp.toVerticalHeap := by
            intro v hv; simp only [BucketMemory.erase, hown]
            exact db_freshEmpty_of_active hn.liveHeads hn.freshEmpty huLive _ v hv
          have hnEr := hn.after_fleet hbktEr hkeptEr hfreshEr
          have hvalEr := BucketMemory.erase_ok hp.toVerticalHeap point m.db hval hn.bkt.distinct i
          let sPl0 := (sEr.put (embFl S (hi S 0)) (.ptr (c.nodes.address (.line i)))).put
            (embFl S (hi S 1)) (.ptr (c.nodes.address (.head tg.placement.node)))
          have hevPl0 : (ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
                 .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).exec sEr = some sPl0 := by
            simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hsErnR, hs1f_0, hs1f_7, nR_ne_embFl, sPl0]
          have stepPl0 := ((ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
                 .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).sound (nR S 17) hevPl0).1
          have hhi01 : embFl S (hi S 0) ≠ embFl S (hi S 1) := by
            intro eq; have := congrArg Fin.val ((embFl S).injective eq); simp [PolyFleet.hi] at this
          obtain ⟨tPl, owned2, slot2, wPl, runPl, htPlh, hdis2, hbkt2, hnf2, hkept2, hcap2, hcred2, _⟩ :=
            safe_polyPlace_runs S (RegisterMap.gather (embFl S) sPl0) htErh hdisEr hbktEr hvalEr.1
              (by rw [hvalEr.2.2.2.1, Function.update_self])
              ((hn.liveLines i).mpr hiMem) huTgtLive
              (by simp [RegisterMap.gather, sPl0, Store.put, hhi01])
              (by simp [RegisterMap.gather, sPl0, Store.put])
          have runPlL := RegisterMap.runs (polyPlace S) (embFl S) sPl0.reg runPl
          rw [RegisterMap.store_gather] at runPlL
          let s2 := RegisterMap.store (embFl S) sPl0.reg tPl
          have hfresh2 : ∀ v, v ∉ rootNodes m.tree.root →
              (BucketMemory.place hp.toVerticalHeap point (BucketMemory.erase hp.toVerticalHeap point m.db i).ret i
                (some tg.placement.node)).ret.heaps v = SecondaryStore.empty hp.toVerticalHeap :=
            db_freshEmpty_of_active (m := { m with db := (BucketMemory.erase hp.toVerticalHeap point m.db i).ret })
              hn.liveHeads hfreshEr huTgtLive _
          have hn2 := hnEr.after_fleet hbkt2 hkept2 hfresh2
          have hseqEP := Routine.seq_runs (nR S 17)
            (Routine.seq_runs (nR S 17) stepEr0 runErL)
            (Routine.seq_runs (nR S 17) stepPl0 runPlL)
          have hbrEP : ∃ wB,
              (Routine.branch (.less (nR S 9) (nR S 8))
                (.seq (nR S 17) (navCallErase S) (navCallPlace S))
                (.branch (.less (nR S 10) (nR S 8))
                  (.seq (nR S 17) (navCallErase S) (navCallPlace S))
                  (Routine.skip (NavRegs S) 12))).Runs s1f s2 wB
                (frame.keys.card + nonFleet owned resSet slot + max (fleetCap resSet slot) (fleetCap resSet slot2) +
                  m.db.links.actual.count u + 2) ∧
              wB ≤ wEr + wPl + 14 := by
            have hsErSz : sEr.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot := by
              change tEr.heap.keys.card ≤ _
              rw [htErh, Finmap.keys_union, Finset.card_union_of_disjoint]
              · have := hbktEr.owned_card_le; omega
              · rw [Finset.disjoint_left]; intro x h1 h2; exact hdisEr x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)
            have hpk : max (max s1f.size (frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot +
                  (m.db.links.actual.owner i).elim 0 (fun v => m.db.links.actual.count v) + 1))
                (max sEr.size (frame.keys.card + nonFleet ownedEr resSet slotEr + fleetCap resSet slot2 + 1)) ≤
                frame.keys.card + nonFleet owned resSet slot + max (fleetCap resSet slot) (fleetCap resSet slot2) +
                  m.db.links.actual.count u + 2 := by
              simp only [hown, Option.elim_some, hnfEr]; omega
            have hcostEr0 : (assign (.copy (nR S 0) (embFl S (hi S 0))) : Script (NavRegs S) 12).cost ≤ 2 := by simp [assign, Script.cost]
            have hcostPl0 : (ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
                   .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
            have hsEr0Sz : (RegisterMap.gather (embFl S) sEr0).size = s1f.size := rfl
            have hsEr0Sz' : sEr0.size = s1f.size := rfl
            have hsPl0Sz : (RegisterMap.gather (embFl S) sPl0).size = sEr.size := rfl
            have hsPl0Sz' : sPl0.size = sEr.size := rfl
            by_cases hL : (RecordKeys.test (.key tg.placement.lo) (.key (m.tree.extents u).lo)).ret = .lt
            · have hbrL : (Comparison.less (nR S 9) (nR S 8)).target s1f = some true := by simpa [hL] using hltL
              exact ⟨_, (Routine.branch_runs hbrL hseqEP).mono le_rfl (by omega), by omega⟩
            · have hR : (RecordKeys.test (.key (m.tree.extents u).hi) (.key tg.placement.hi)).ret = .lt :=
                horLt.elim (fun h => (hL h).elim) id
              have hbrL : (Comparison.less (nR S 9) (nR S 8)).target s1f = some false := by simpa [hL] using hltL
              have hbrR : (Comparison.less (nR S 10) (nR S 8)).target s1f = some true := by simpa [hR] using hltR
              exact ⟨_, (Routine.branch_runs hbrL (Routine.branch_runs hbrR hseqEP)).mono le_rfl (by omega), by omega⟩
          obtain ⟨wB, runB, hwB⟩ := hbrEP
          have hrun := Routine.branch_runs (P := Routine.skip (NavRegs S) 12) hbr1
            (Routine.branch_runs (P := navCallPlace S) hbr2 (Routine.seq_runs (nR S 17) runF runB))
          have hshEr : shadowDB (BucketMemory.erase hp.toVerticalHeap point m.db i).ret =
              (BucketMemory.erase (costHeap D) point (shadowDB m.db) i).ret := by
            simp only [BucketMemory.erase, shadowDB, hown]
            congr 1; funext v
            by_cases hvu : v = u
            · subst hvu
              have hmemP : point i ∈ Columns.Dictionary.contents (m.db.heaps v).members :=
                (hval.2.2 (point i) v).mpr ⟨i, hown, rfl⟩
              simpa using shadowStore_erase hp.toVerticalHeap (m.db.heaps v) (hval.2.1 v) (point i) hmemP
            · simp [hvu]
          have hcapUp2 : fleetCap resSet slot2 ≤ fleetCap resSet slot + S.spaceC := by
            have hcapPl : fleetCap resSet slot2 ≤ fleetCap resSet slotEr + S.spaceC := by
              unfold fleetCap
              have h1 : ∑ r ∈ resSet, S.spaceC * (1 + S.history (slot2 r).state) ≤
                  ∑ r ∈ resSet, (S.spaceC * (1 + S.history (slotEr r).state) +
                    if r = addr tg.placement.node then S.spaceC else 0) := by
                refine Finset.sum_le_sum fun r hr => ?_
                rw [hn.resEq] at hr
                obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
                have hvL : Incidence.Ref.head v ∈ c.nodes.live := (hn.liveHeads v).mpr (List.mem_toFinset.mp hv)
                have hh1 := (hbktEr.pages v hvL).2.2.2.2
                have hh2 := (hbkt2.pages v hvL).2.2.2.2
                rw [hh1, hh2]
                by_cases hvEq : v = tg.placement.node
                · subst hvEq; simp only [ite_true, BucketMemory.place, Function.update_self, SecondaryStore.put]
                  split
                  · dsimp only; omega
                  · dsimp only [SecondaryStore.insert, Rebuild.Epoch.insert]
                    have hEq : 1 + (((BucketMemory.erase hp.toVerticalHeap point m.db i).ret.heaps tg.placement.node).epoch.history + 1) =
                        (1 + ((BucketMemory.erase hp.toVerticalHeap point m.db i).ret.heaps tg.placement.node).epoch.history) + 1 := by omega
                    rw [hEq, Nat.mul_add, Nat.mul_one]
                · have hrNe : addr v ≠ addr tg.placement.node := fun eq => hvEq (hbktEr.pageInj v tg.placement.node hvL huTgtLive eq)
                  simp [hvEq, hrNe, BucketMemory.place]
              rw [Finset.sum_add_distrib] at h1
              have h2 : (∑ r ∈ resSet, if r = addr tg.placement.node then S.spaceC else 0) ≤ S.spaceC := by
                rw [Finset.sum_ite_eq']; split <;> omega
              omega
            omega
          refine ⟨s2, owned2, slot2, _,
            hrun.mono le_rfl (by simp only [Option.elim_some]; omega),
            htPlh, hdis2, by simpa [adj, RecordKeys.adjust, hown, hfitsF] using hn2,
            hnf2.trans hnfEr, hkeptEr.trans hkept2, hcapUp2, ?_, ?_⟩
          · have hadjC : adjC.time = (BucketMemory.erase (costHeap D) point (shadowDB m.db) i).time +
                (BucketMemory.place (costHeap D) point (BucketMemory.erase (costHeap D) point (shadowDB m.db) i).ret i
                  (some tg.placement.node)).time + ((m.tree.extents u).fits tg.placement.lo tg.placement.hi).time + 5 := by
              simp [adjC, RecordKeys.adjust, shadowDB, hown, hfitsF]
            rw [← hshEr] at hadjC
            have hR1 : polyRate S ≤ polyRate S + 2 * cmpClock12 + 120 := by omega
            have hR2 : S.rate + 180 ≤ polyRate S + 2 * cmpClock12 + 120 := by dsimp [polyRate]; omega
            have hm1 := Nat.mul_le_mul_right (BucketMemory.erase (costHeap D) point (shadowDB m.db) i).time hR1
            have hm2 := Nat.mul_le_mul_right (BucketMemory.place (costHeap D) point
              (shadowDB (BucketMemory.erase hp.toVerticalHeap point m.db i).ret) i (some tg.placement.node)).time hR2
            rw [hadjC, Nat.mul_add, Nat.mul_add, Nat.mul_add]
            omega
          · intro k hk8 hk9 hk10 hk17
            have h1' : s2.reg (nR S k) = sPl0.reg (nR S k) :=
              RegisterMap.outside (embFl S) sPl0.reg tPl.reg (fun j => (nR_ne_embFl S k j).symm)
            rw [h1']; simp only [sPl0, Store.put, Function.update_of_ne (nR_ne_embFl S k _)]
            exact (hsErnR k).trans (hs1fkeep k hk8 hk9 hk10 hk17)
  obtain ⟨s2, owned2, slot2, wAdj, run2, hs2h, hdis2, hn2, hnf2, hkept2, hcapUp2, hcred2, hs2keep⟩ := hadjRun
  have hs2_0 : s2.reg (nR S 0) = .ptr (c.nodes.address (.line i)) :=
    (hs2keep 0 (by decide) (by decide) (by decide) (by decide)).trans hs1_0
  have hs2_1 : s2.reg (nR S 1) = d.elim .nil (fun tg => .ptr (addr tg.placement.node)) :=
    (hs2keep 1 (by decide) (by decide) (by decide) (by decide)).trans hs1_1
  have hs2_6 : s2.reg (nR S 6) = Registry.Native.page c (m.db.links.actual.owner i) :=
    (hs2keep 6 (by decide) (by decide) (by decide) (by decide)).trans hs1_6
  have hs2_7 : s2.reg (nR S 7) = Registry.Native.page c ((d.map RecordKeys.Target.placement).map RecordKeys.Placement.node) :=
    (hs2keep 7 (by decide) (by decide) (by decide) (by decide)).trans hs1_7
  have hs2_19 : s2.reg (nR S 19) = .nil :=
    (hs2keep 19 (by decide) (by decide) (by decide) (by decide)).trans hs1_19
  let destOpt := (d.map RecordKeys.Target.placement).map RecordKeys.Placement.node
  have hroomDest : Registry.Native.Room c destOpt := by
    intro v hv; cases d with
    | none => simp [destOpt] at hv
    | some tg => simp [destOpt] at hv; subst hv; exact (hn.liveHeads _).mpr hd.1
  let s2a := (s2.put (embFl S (hi S 0)) (.ptr (c.nodes.address (.line i)))).put
    (embFl S (hi S 1)) (Registry.Native.page c destOpt)
  have hev3a : (ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
         .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).exec s2 = some s2a := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2_0, hs2_7, destOpt, nR_ne_embFl, s2a]
  have step3a := ((ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
         .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).sound (nR S 17) hev3a).1
  have hhi01 : embFl S (hi S 0) ≠ embFl S (hi S 1) := by
    intro eq; have := congrArg Fin.val ((embFl S).injective eq); simp [PolyFleet.hi] at this
  obtain ⟨tEh, owned3, runEh, htEhh, hdis3, hbkt3, hnf3, hkept3, _⟩ :=
    safe_polyEditHome_runs S (RegisterMap.gather (embFl S) s2a) hs2h hdis2 hn2.bkt ((hn.liveLines i).mpr hiMem)
      hroomDest (by simp [RegisterMap.gather, s2a, Store.put, hhi01]) (by simp [RegisterMap.gather, s2a, Store.put])
  have runEhL := RegisterMap.runs (polyEditHome S) (embFl S) s2a.reg runEh
  rw [RegisterMap.store_gather] at runEhL
  let s3 := RegisterMap.store (embFl S) s2a.reg tEh
  have run3 := Routine.seq_runs (nR S 17) step3a runEhL
  have hn3 := hn2.after_fleet hbkt3 hkept3 hn2.freshEmpty
  have hs3nR : ∀ k : Fin 20, s3.reg (nR S k) = s2.reg (nR S k) := fun k => by
    have h1' : s3.reg (nR S k) = s2a.reg (nR S k) :=
      RegisterMap.outside (embFl S) s2a.reg tEh.reg (fun j => (nR_ne_embFl S k j).symm)
    rw [h1']; simp [s2a, Store.put, nR_ne_embFl]
  have hs2Sz : s2.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot2 := by
    change s2.heap.keys.card ≤ _
    rw [hs2h, Finmap.keys_union, Finset.card_union_of_disjoint]
    · have := hn2.bkt.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro x h1 h2; exact hdis2 x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)
  have hs3Sz : s3.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot2 := by
    change tEh.heap.keys.card ≤ _
    rw [htEhh, Finmap.keys_union, Finset.card_union_of_disjoint]
    · have := hbkt3.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro x h1 h2; exact hdis3 x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)
  have hvalAdj : BucketMemory.Valid hp.toVerticalHeap point adj.ret.data := by
    cases d with
    | none => exact hval
    | some tg =>
      cases hown : m.db.links.actual.owner i with
      | none =>
        simp only [adj, Option.map_some, RecordKeys.adjust, hown]
        exact (BucketMemory.place_ok hp.toVerticalHeap point m.db hval i hown (some tg.placement.node)).1
      | some u =>
        simp only [adj, Option.map_some, RecordKeys.adjust, hown]
        split
        · exact hval
        · have h1 := BucketMemory.erase_ok hp.toVerticalHeap point m.db hval hn.bkt.distinct i
          exact (BucketMemory.place_ok hp.toVerticalHeap point _ h1.1 i
            (by rw [h1.2.2.2.1, Function.update_self]) (some tg.placement.node)).1
  have hval3 : BucketMemory.Valid hp.toVerticalHeap point (BucketMemory.editHome adj.ret.data i destOpt).ret :=
    (BucketMemory.editHome_ok hp.toVerticalHeap point adj.ret.data hvalAdj i destOpt).1
  let dbHome := (BucketMemory.editHome adj.ret.data i destOpt).ret
  let dbTidy := (BucketMemory.tidy hp.toVerticalHeap point dbHome (m.db.links.actual.owner i)).ret
  let tidyC := BucketMemory.tidy (costHeap D) point (shadowDB dbHome) (m.db.links.actual.owner i)
  have htidyRun : ∃ s4 owned4 slot4 wTidy,
      (Routine.branch (.equal (nR S 6) (nR S 19)) (Routine.skip (NavRegs S) 12) (navCallRepair S)).Runs s3 s4 wTidy
        (frame.keys.card + nonFleet owned resSet slot + max (fleetCap resSet slot2) (fleetCap resSet slot4) +
          (m.db.links.actual.owner i).elim 0 (fun u => m.db.links.actual.count u) + 2) ∧
      s4.heap = owned4 ∪ frame ∧ owned4.Disjoint frame ∧
      SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned4
        resSet lineSet slot4 rootW nodeArW lineArW nodeOrder lineOrder { m with db := dbTidy } ∧
      nonFleet owned4 resSet slot4 = nonFleet owned resSet slot ∧
      NonFleetKept c resSet slot slot4 owned owned4 ∧
      wTidy + fleetCredit resSet slot4 ≤ fleetCredit resSet slot2 + polyRate S * tidyC.time + 10 ∧
      (∀ k : Fin 20, s4.reg (nR S k) = s3.reg (nR S k)) := by
    cases hown : m.db.links.actual.owner i with
    | none =>
      have hbr : (Comparison.equal (nR S 6) (nR S 19)).target s3 = some true := by
        simp [Comparison.target, hs3nR, hs2_6, hs2_19, hown, Registry.Native.page, Incidence.Native.ownerWord]
      refine ⟨s3, owned3, slot2, 1,
        (Routine.branch_runs hbr (Routine.skip_runs s3)).mono le_rfl (by omega),
        htEhh, hdis3, by simpa [dbTidy, BucketMemory.tidy, hown] using hn3,
        hnf3.trans hnf2, hkept2.trans hkept3, by simp [tidyC, BucketMemory.tidy, hown]; omega, fun _ => rfl⟩
    | some u =>
      have huLive : Incidence.Ref.head u ∈ c.nodes.live := hn.bkt.reg.room .actual i u hown
      have hbr : (Comparison.equal (nR S 6) (nR S 19)).target s3 = some false := by
        simp [Comparison.target, hs3nR, hs2_6, hs2_19, hown, Registry.Native.page, Incidence.Native.ownerWord]
      have hs3_6u : s3.reg (nR S 6) = .ptr (c.nodes.address (.head u)) := by
        simpa [hown, Registry.Native.page, Incidence.Native.ownerWord] using (hs3nR 6).trans hs2_6
      let s3a := s3.put (embFl S (hi S 1)) (.ptr (c.nodes.address (.head u)))
      have hev3r : (assign (.copy (nR S 6) (embFl S (hi S 1))) : Script (NavRegs S) 12).exec s3 = some s3a := by
        simp [assign, Script.exec, Atom.exec, Assignment.eval, hs3_6u, s3a]
      have step3r := ((assign (.copy (nR S 6) (embFl S (hi S 1))) : Script (NavRegs S) 12).sound (nR S 17) hev3r).1
      obtain ⟨tRp, owned4, slot4, wRp, runRp, htRph, hdis4, hbkt4, hnf4, hkept4, hcred4, _⟩ :=
        safe_polyRepair_runs S (RegisterMap.gather (embFl S) s3a) htEhh hdis3 hbkt3 hval3 huLive
          (by simp [RegisterMap.gather, s3a, Store.put])
      have runRpL := RegisterMap.runs (polyRepair S) (embFl S) s3a.reg runRp
      rw [RegisterMap.store_gather] at runRpL
      let s4 := RegisterMap.store (embFl S) s3a.reg tRp
      have hcntLe : dbHome.links.actual.count u ≤ m.db.links.actual.count u := by
        have h1 : dbHome.links.actual = adj.ret.data.links.actual := rfl
        rw [h1]
        cases d with
        | none => exact le_rfl
        | some tg =>
          simp only [adj, Option.map_some, RecordKeys.adjust, hown]
          split
          · exact le_rfl
          · have hErOk := BucketMemory.erase_ok hp.toVerticalHeap point m.db hval hn.bkt.distinct i
            have hPlOk := BucketMemory.place_ok hp.toVerticalHeap point
              (BucketMemory.erase hp.toVerticalHeap point m.db i).ret hErOk.1 i
              (by rw [hErOk.2.2.2.1, Function.update_self]) (some tg.placement.node)
            obtain ⟨hnd2, hlen2, hmem2, _⟩ := Registry.counts hPlOk.1.1 u
            obtain ⟨hnd0, hlen0, hmem0, _⟩ := Registry.counts hval.1 u
            rw [← hlen2, ← hlen0, ← List.toFinset_card_of_nodup hnd2, ← List.toFinset_card_of_nodup hnd0]
            refine Finset.card_le_card fun j hj => List.mem_toFinset.mpr ((hmem0 j).mpr ?_)
            have hj2 := (hmem2 j).mp (List.mem_toFinset.mp hj)
            rw [hPlOk.2.2.1] at hj2
            by_cases hji : j = i
            · subst hji; exact hown
            · rw [Function.update_of_ne hji, hErOk.2.2.2.1, Function.update_of_ne hji] at hj2
              exact hj2
      have hfresh4 : ∀ v, v ∉ rootNodes m.tree.root →
          (BucketMemory.repair hp.toVerticalHeap point dbHome u).ret.heaps v =
            SecondaryStore.empty hp.toVerticalHeap := by
        intro v hv
        simp only [BucketMemory.repair]
        split
        · have hcl := BucketMemory.clean_ok hp.toVerticalHeap point dbHome hval3 u
          have hno : ∀ w, Incidence.Ref.head w ∈ c.nodes.live → w ≠ v := fun w hw eq => hv (eq ▸ (hn.liveHeads w).mp hw)
          have auxRep : ∀ (db0 : BucketMemory.State V) (is : List ℕ),
              (∀ w, w ∉ rootNodes m.tree.root → db0.heaps w = SecondaryStore.empty hp.toVerticalHeap) →
              (∀ j ∈ is, ∀ w, db0.links.canonical.owner j = some w → Incidence.Ref.head w ∈ c.nodes.live) →
              (BucketMemory.replenish hp.toVerticalHeap point db0 is).ret.heaps v = SecondaryStore.empty hp.toVerticalHeap := by
            intro db0 is
            induction is generalizing db0 with
            | nil => intro hf _; exact hf v hv
            | cons j js ih =>
              intro hf hcan
              simp only [BucketMemory.replenish]
              have hcanEq : (BucketMemory.place hp.toVerticalHeap point db0 j (db0.links.canonical.owner j)).ret.links.canonical =
                  db0.links.canonical := by
                cases db0.links.canonical.owner j <;> rfl
              refine ih _ (fun w hw => ?_) (fun x hx y hy => hcan x (.tail _ hx) y (hcanEq ▸ hy))
              cases hc0 : db0.links.canonical.owner j with
              | none => exact hf w hw
              | some u0 =>
                simp only [BucketMemory.place]
                have hne : w ≠ u0 := fun eq => hw (eq ▸ (hn.liveHeads u0).mp (hcan j (.head _) u0 hc0))
                rw [Function.update_of_ne hne]; exact hf w hw
          simp only [BucketMemory.clean]
          have hclrFr : ∀ w, w ∉ rootNodes m.tree.root →
              (BucketMemory.clear hp.toVerticalHeap dbHome u).ret.1.heaps w = SecondaryStore.empty hp.toVerticalHeap := by
            intro w hw; simp only [BucketMemory.clear]
            by_cases hwu : w = u
            · subst hwu; simp
            · rw [Function.update_of_ne hwu]; exact hn3.freshEmpty w hw
          have hremCan : ∀ (st : Registry.State) (xs : List ℕ),
              (BucketMemory.removeLinks st xs).ret.canonical = st.canonical := fun st xs => by
            induction xs generalizing st with
            | nil => rfl
            | cons x xs ih => exact (ih _).trans (by simp [Registry.edit])
          refine auxRep _ _ hclrFr (fun j _ w hw => hbkt3.reg.room .canonical j w ?_)
          simp only [BucketMemory.clear, hremCan] at hw
          exact hw
        · exact hn3.freshEmpty v hv
      have hn4 := hn3.after_fleet hbkt4 hkept4 hfresh4
      have hrun := Routine.branch_runs (P := Routine.skip (NavRegs S) 12) hbr (Routine.seq_runs (nR S 17) step3r runRpL)
      refine ⟨s4, owned4, slot4, _,
        hrun.mono le_rfl (by
          have hs3aSz : (RegisterMap.gather (embFl S) s3a).size = s3.size := rfl
          have hs3aSz' : s3a.size = s3.size := rfl
          dsimp only [dbHome] at hcntLe
          simp only [Option.elim_some, hnf3, hnf2]; omega),
        htRph, hdis4, by simpa [dbTidy, BucketMemory.tidy, hown] using hn4,
        hnf4.trans (hnf3.trans hnf2), (hkept2.trans hkept3).trans hkept4, ?_, fun k => by
          have h1' : s4.reg (nR S k) = s3a.reg (nR S k) :=
            RegisterMap.outside (embFl S) s3a.reg tRp.reg (fun j => (nR_ne_embFl S k j).symm)
          rw [h1']; simp [s3a, Store.put, nR_ne_embFl]⟩
      have hcost3r : (assign (.copy (nR S 6) (embFl S (hi S 1))) : Script (NavRegs S) 12).cost ≤ 2 := by
        simp [assign, Script.cost]
      dsimp only [tidyC, dbHome]
      simp only [BucketMemory.tidy, hown] at hcred4 ⊢
      omega
  obtain ⟨s4, owned4, slot4, wTidy, run4, hs4h, hdis4, hn4, hnf4, kept, hcred4, hs4nR⟩ := htidyRun
  obtain ⟨⟨lRow4, lRd4, l6_4, l7_4⟩, hloB4, hhiB4, _, _⟩ := hn4.lineBounds i hiMem
  have hs4_0 : s4.reg (nR S 0) = .ptr (c.nodes.address (.line i)) := (hs4nR 0).trans ((hs3nR 0).trans hs2_0)
  have hs4_1 : s4.reg (nR S 1) = d.elim .nil (fun tg => .ptr (addr tg.placement.node)) :=
    (hs4nR 1).trans ((hs3nR 1).trans hs2_1)
  have hs4_19 : s4.reg (nR S 19) = .nil := (hs4nR 19).trans ((hs3nR 19).trans hs2_19)
  have hlkL4 : s4.heap.lookup (c.nodes.address (.line i)) = some lRow4 := by
    rw [hs4h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some lRd4)), lRd4]
  let s4a := (s4.put (nR S 9) (.ptr (loBnd i))).put (nR S 10) (.ptr (hiBnd i))
  have hev5a : (ops [.read (nR S 0) 6 (nR S 9), .read (nR S 0) 7 (nR S 10)] : Script (NavRegs S) 12).exec s4 = some s4a := by
    simp [ops, Script.exec, Atom.exec, Store.put, hs4_0, hlkL4, l6_4, l7_4,
      nR_ne (by decide : (0 : Fin 20) ≠ 9), s4a]
  have step5a := ((ops [.read (nR S 0) 6 (nR S 9), .read (nR S 0) 7 (nR S 10)] : Script (NavRegs S) 12).sound (nR S 17) hev5a).1
  have hcost5a : (ops [.read (nR S 0) 6 (nR S 9), .read (nR S 0) 7 (nR S 10)] : Script (NavRegs S) 12).cost ≤ 4 := by
    simp [ops, Script.cost]
  have hs4aSz : s4a.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot4 := by
    change s4.heap.keys.card ≤ _
    rw [hs4h, Finmap.keys_union, Finset.card_union_of_disjoint]
    · have := hn4.bkt.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro x h1 h2; exact hdis4 x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)
  obtain ⟨rowLo4, rdLo4, _, dLo3, _, _, dLo6, dLo7, dLo8, dLo9, dLo11, _⟩ := hloB4
  obtain ⟨rowHi4, rdHi4, _, dHi3, _, _, dHi6, dHi7, dHi8, dHi9, dHi11, _⟩ := hhiB4
  have hlkLo4 : s4a.heap.lookup (loBnd i) = some rowLo4 := by
    change s4.heap.lookup (loBnd i) = some rowLo4
    rw [hs4h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rdLo4)), rdLo4]
  have hinsUnion : ∀ {a : ℕ} {r : Fin 12 → Word} {o : Rows 12},
      a ∈ o.keys → o.Disjoint frame →
      (o ∪ frame).insert a r = (o.insert a r) ∪ frame ∧ (o.insert a r).Disjoint frame := by
    intro a r o ha hd
    have hneF : a ∉ frame := fun hm => hd a (Finmap.mem_keys.mp ha) hm
    constructor
    · apply Finmap.ext_lookup; intro x
      by_cases hx : x = a
      · subst hx; simp [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl))]
      · by_cases hxo : x ∈ o
        · rw [Finmap.lookup_insert_of_ne _ hx, Finmap.lookup_union_left hxo,
            Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hxo)), Finmap.lookup_insert_of_ne _ hx]
        · have hxno : x ∉ o.insert a r := fun m => (Finmap.mem_insert.mp m).elim hx hxo
          rw [Finmap.lookup_insert_of_ne _ hx, Finmap.lookup_union_right hxo, Finmap.lookup_union_right hxno]
    · intro x hx1 hx2
      rcases Finmap.mem_insert.mp hx1 with rfl | hxo
      · exact hneF hx2
      · exact hd x hxo hx2
  let bNew : RecordKeys.Bounds := fun j => if j = i then d.elim (.zero, .zero) RecordKeys.Target.chunk else m.bounds j
  have iso4 := PagesIsolated.safe_of_nonFleetKept (safe_navRep_toStructInv hn) hn4.bkt kept en iso
  have hstep5 : ∃ t owned5 wBnd,
      (writeUpdateBounds S).Runs s4 t wBnd s4.size ∧
      t.heap = owned5 ∪ frame ∧ owned5.Disjoint frame ∧
      SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned5
        resSet lineSet slot4 rootW nodeArW lineArW nodeOrder lineOrder { m with db := dbTidy, bounds := bNew } ∧
      nonFleet owned5 resSet slot4 = nonFleet owned resSet slot ∧
      WritesKept c loBnd hiBnd lineSet resSet slot slot4 owned owned5 ∧
      PagesIsolated addr pgSlot owned5 resSet slot4 (rootNodes m.tree.root) ∧
      wBnd ≤ 60 ∧
      (∀ k : Fin 20, k ≠ 8 → k ≠ 9 → k ≠ 10 → k ≠ 17 → t.reg (nR S k) = s4.reg (nR S k)) := by
    cases d with
    | none =>
      have hbr : (Comparison.equal (nR S 1) (nR S 19)).target s4a = some true := by
        simp [Comparison.target, s4a, Store.put, nR_ne (by decide : (1 : Fin 20) ≠ 10),
          nR_ne (by decide : (1 : Fin 20) ≠ 9), nR_ne (by decide : (19 : Fin 20) ≠ 10),
          nR_ne (by decide : (19 : Fin 20) ≠ 9), hs4_1, hs4_19]
      obtain ⟨rLoN, hevLo, hkLoN, hLo10, _⟩ :=
        writeZeroKey_exec S (nR S 9) (nR S 8) (nR_ne (by decide)) s4a (tickets := tickets)
          (by simp [s4a, Store.put, nR_ne (by decide : (9 : Fin 20) ≠ 10)]) hlkLo4 dLo3 dLo6 dLo7 dLo8 dLo9 dLo11
      let s4b : Store (NavRegs S) 12 := ⟨Function.update s4a.reg (nR S 8) (.scalar 1), s4a.heap.insert (loBnd i) rLoN⟩
      have stepLo := ((writeZeroKey S (nR S 9) (nR S 8)).sound (nR S 17) hevLo).1
      obtain ⟨huLo, hdLo⟩ := hinsUnion (Finmap.mem_of_lookup_eq_some rdLo4) hdis4 (r := rLoN)
      have hs4bh : s4b.heap = (owned4.insert (loBnd i) rLoN) ∪ frame := by
        change s4.heap.insert (loBnd i) rLoN = _; rw [hs4h]; exact huLo
      have hkLoOwn : KeyOwned12 tickets (owned4.insert (loBnd i) rLoN) (loBnd i) .zero := by
        refine hkLoN.mono ?_
        rw [show s4a.heap.insert (loBnd i) rLoN = (owned4.insert (loBnd i) rLoN) ∪ frame from hs4bh,
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl))]
      obtain ⟨hn4b, hkeys4b, hnf4b⟩ := hn4.after_updateBoundCell hiMem (isHi := false) hkLoOwn
        (fun oR oRd => by cases Option.some.inj (oRd.symm.trans rdLo4); exact hLo10)
      have hlkHi4b : s4b.heap.lookup (hiBnd i) = some rowHi4 := by
        rw [hs4bh, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rdHi4)))),
          Finmap.lookup_insert_of_ne _ (hn4.bndDistinct i hiMem).symm, rdHi4]
      obtain ⟨rHiN, hevHi, hkHiN, hHi10, _⟩ :=
        writeZeroKey_exec S (nR S 10) (nR S 8) (nR_ne (by decide)) s4b (tickets := tickets)
          (by simp [s4b, s4a, Store.put, nR_ne (by decide : (10 : Fin 20) ≠ 8)]) hlkHi4b dHi3 dHi6 dHi7 dHi8 dHi9 dHi11
      let t : Store (NavRegs S) 12 := ⟨Function.update s4b.reg (nR S 8) (.scalar 1), s4b.heap.insert (hiBnd i) rHiN⟩
      have stepHi := ((writeZeroKey S (nR S 10) (nR S 8)).sound (nR S 17) hevHi).1
      obtain ⟨huHi, hdHi⟩ := hinsUnion (by simp only [Bool.false_eq_true, ite_false] at hkeys4b; rw [hkeys4b]; exact Finmap.mem_of_lookup_eq_some rdHi4) hdLo (r := rHiN)
      have hth : t.heap = ((owned4.insert (loBnd i) rLoN).insert (hiBnd i) rHiN) ∪ frame := by
        change s4b.heap.insert (hiBnd i) rHiN = _; rw [hs4bh]; exact huHi
      have hkHiOwn : KeyOwned12 tickets ((owned4.insert (loBnd i) rLoN).insert (hiBnd i) rHiN) (hiBnd i) .zero := by
        refine hkHiN.mono ?_
        rw [show s4b.heap.insert (hiBnd i) rHiN = ((owned4.insert (loBnd i) rLoN).insert (hiBnd i) rHiN) ∪ frame from hth,
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl))]
      obtain ⟨hn5, hkeys5, hnf5⟩ := hn4b.after_updateBoundCell hiMem (isHi := true) hkHiOwn
        (fun oR oRd => by
          change Finmap.lookup (hiBnd i) (Finmap.insert (loBnd i) rLoN owned4) = some oR at oRd
          rw [Finmap.lookup_insert_of_ne _ (hn4.bndDistinct i hiMem).symm] at oRd
          cases Option.some.inj (oRd.symm.trans rdHi4); exact hHi10)
      have hbEq : Function.update m.bounds i (Key.zero, Key.zero) = bNew := by
        funext j; by_cases hj : j = i <;> simp [bNew, hj]
      have hwhole5 : (writeUpdateBounds S).Runs s4 t _ _ :=
        Routine.seq_runs (nR S 17) step5a (Routine.branch_runs hbr (Routine.seq_runs (nR S 17) stepLo stepHi))
      have hs4bSz : s4b.size = s4.size := by
        change s4b.heap.keys.card = s4.heap.keys.card
        rw [hs4bh, hs4h, Finmap.keys_union, Finmap.keys_union,
          Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; intro x h1 h2; exact hdLo x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)),
          Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; intro x h1 h2; exact hdis4 x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)),
          (show (owned4.insert (loBnd i) rLoN).keys = owned4.keys by simpa using hkeys4b)]
      have hcostZ : (writeZeroKey S (nR S 9) (nR S 8)).cost ≤ 18 := by simp [writeZeroKey, ops, Script.cost]
      have hcostZ2 : (writeZeroKey S (nR S 10) (nR S 8)).cost ≤ 18 := by simp [writeZeroKey, ops, Script.cost]
      have hs4aSz' : s4a.size = s4.size := rfl
      refine ⟨t, _, _, hwhole5.mono le_rfl (by omega),
        hth, hdHi, by simpa [hbEq] using hn5, hnf5.trans (hnf4b.trans hnf4),
        ⟨by
           have e1 : (owned4.insert (loBnd i) rLoN).keys = owned4.keys := hkeys4b
           have e2 : ((owned4.insert (loBnd i) rLoN).insert (hiBnd i) rHiN).keys =
               (owned4.insert (loBnd i) rLoN).keys := hkeys5
           rw [e2, e1, kept.keys_eq],
         kept.header_eq, fun j hj ha hb => by
           rw [Finmap.lookup_insert_of_ne _ (hb i hiMem).2,
             Finmap.lookup_insert_of_ne _ (hb i hiMem).1, kept.lookup_eq j hj ha]⟩,
        safe_isolated_key (m := { m with db := dbTidy }) hn4 (safe_isolated_key (m := { m with db := dbTidy }) hn4 iso4 hkLoOwn) hkHiOwn, by omega,
        fun k h8 h9 h10 _ => by simp [t, s4b, s4a, Store.put, nR_ne h8, nR_ne h10, nR_ne h9]⟩
    | some tg =>
      obtain ⟨_, _, _, _, _, hCLoF, hCHiF⟩ := hd
      have hbr : (Comparison.equal (nR S 1) (nR S 19)).target s4a = some false := by
        simp [Comparison.target, s4a, Store.put, nR_ne (by decide : (1 : Fin 20) ≠ 10),
          nR_ne (by decide : (1 : Fin 20) ≠ 9), nR_ne (by decide : (19 : Fin 20) ≠ 10),
          nR_ne (by decide : (19 : Fin 20) ≠ 9), hs4_1, hs4_19]
      have hs4_4 : s4.reg (nR S 4) = .ptr uCLo := (hs4nR 4).trans ((hs3nR 4).trans
        ((hs2keep 4 (by decide) (by decide) (by decide) (by decide)).trans
          ((hs1keep 4 (by decide) (by decide) (by decide)).trans (r4 tg rfl))))
      have hs4_5 : s4.reg (nR S 5) = .ptr uCHi := (hs4nR 5).trans ((hs3nR 5).trans
        ((hs2keep 5 (by decide) (by decide) (by decide) (by decide)).trans
          ((hs1keep 5 (by decide) (by decide) (by decide)).trans (r5 tg rfl))))
      have hCLoS : KeyOwned12 tickets s4a.heap uCLo tg.chunk.1 := by
        refine hCLoF.mono ?_
        obtain ⟨r0, rd0, _⟩ := hCLoF
        change s4.heap.lookup uCLo = frame.lookup uCLo
        rw [hs4h, Finmap.lookup_union_right (fun hm => hdis4 uCLo hm (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd0)))]
      have hneCLo : uCLo ≠ loBnd i := fun eq => by
        obtain ⟨r0, rd0, _⟩ := hCLoF
        exact hdis4 (loBnd i) (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rdLo4))
          (eq ▸ Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd0))
      obtain ⟨rLoN, hevLo, hkLoN, hLo10, _⟩ :=
        copyKeyFields_owned_exec S (nR S 4) (nR S 9) (nR S 8) (nR_ne (by decide)) (nR_ne (by decide)) s4a
          (by simp [s4a, Store.put, nR_ne (by decide : (4 : Fin 20) ≠ 10), nR_ne (by decide : (4 : Fin 20) ≠ 9), hs4_4])
          (by simp [s4a, Store.put, nR_ne (by decide : (9 : Fin 20) ≠ 10)])
          hCLoS hlkLo4 dLo3 dLo6 dLo7 dLo8 dLo9 dLo11 hneCLo
      let s4b : Store (NavRegs S) 12 := ⟨Function.update s4a.reg (nR S 8) (rLoN 5), s4a.heap.insert (loBnd i) rLoN⟩
      have stepLo := ((copyKeyFields S (nR S 4) (nR S 9) (nR S 8)).sound (nR S 17) hevLo).1
      obtain ⟨huLo, hdLo⟩ := hinsUnion (Finmap.mem_of_lookup_eq_some rdLo4) hdis4 (r := rLoN)
      have hs4bh : s4b.heap = (owned4.insert (loBnd i) rLoN) ∪ frame := by
        change s4.heap.insert (loBnd i) rLoN = _; rw [hs4h]; exact huLo
      have hkLoOwn : KeyOwned12 tickets (owned4.insert (loBnd i) rLoN) (loBnd i) tg.chunk.1 := by
        refine hkLoN.mono ?_
        rw [show s4a.heap.insert (loBnd i) rLoN = (owned4.insert (loBnd i) rLoN) ∪ frame from hs4bh,
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl))]
      obtain ⟨hn4b, hkeys4b, hnf4b⟩ := hn4.after_updateBoundCell hiMem (isHi := false) hkLoOwn
        (fun oR oRd => by cases Option.some.inj (oRd.symm.trans rdLo4); exact hLo10)
      have hCHiS : KeyOwned12 tickets s4b.heap uCHi tg.chunk.2 := by
        refine hCHiF.mono ?_
        obtain ⟨r0, rd0, _⟩ := hCHiF
        rw [hs4bh, Finmap.lookup_union_right (fun hm => hdLo uCHi hm (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd0)))]
      have hneCHi : uCHi ≠ hiBnd i := fun eq => by
        obtain ⟨r0, rd0, _⟩ := hCHiF
        exact hdis4 (hiBnd i) (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rdHi4))
          (eq ▸ Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd0))
      have hlkHi4b : s4b.heap.lookup (hiBnd i) = some rowHi4 := by
        rw [hs4bh, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rdHi4)))),
          Finmap.lookup_insert_of_ne _ (hn4.bndDistinct i hiMem).symm, rdHi4]
      obtain ⟨rHiN, hevHi, hkHiN, hHi10, _⟩ :=
        copyKeyFields_owned_exec S (nR S 5) (nR S 10) (nR S 8) (nR_ne (by decide)) (nR_ne (by decide)) s4b
          (by simp [s4b, s4a, Store.put, nR_ne (by decide : (5 : Fin 20) ≠ 8),
              nR_ne (by decide : (5 : Fin 20) ≠ 10), nR_ne (by decide : (5 : Fin 20) ≠ 9), hs4_5])
          (by simp [s4b, s4a, Store.put, nR_ne (by decide : (10 : Fin 20) ≠ 8)])
          hCHiS hlkHi4b dHi3 dHi6 dHi7 dHi8 dHi9 dHi11 hneCHi
      let t : Store (NavRegs S) 12 := ⟨Function.update s4b.reg (nR S 8) (rHiN 5), s4b.heap.insert (hiBnd i) rHiN⟩
      have stepHi := ((copyKeyFields S (nR S 5) (nR S 10) (nR S 8)).sound (nR S 17) hevHi).1
      obtain ⟨huHi, hdHi⟩ := hinsUnion (by simp only [Bool.false_eq_true, ite_false] at hkeys4b; rw [hkeys4b]; exact Finmap.mem_of_lookup_eq_some rdHi4) hdLo (r := rHiN)
      have hth : t.heap = ((owned4.insert (loBnd i) rLoN).insert (hiBnd i) rHiN) ∪ frame := by
        change s4b.heap.insert (hiBnd i) rHiN = _; rw [hs4bh]; exact huHi
      have hkHiOwn : KeyOwned12 tickets ((owned4.insert (loBnd i) rLoN).insert (hiBnd i) rHiN) (hiBnd i) tg.chunk.2 := by
        refine hkHiN.mono ?_
        rw [show s4b.heap.insert (hiBnd i) rHiN = ((owned4.insert (loBnd i) rLoN).insert (hiBnd i) rHiN) ∪ frame from hth,
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl))]
      obtain ⟨hn5, hkeys5, hnf5⟩ := hn4b.after_updateBoundCell hiMem (isHi := true) hkHiOwn
        (fun oR oRd => by
          change Finmap.lookup (hiBnd i) (Finmap.insert (loBnd i) rLoN owned4) = some oR at oRd
          rw [Finmap.lookup_insert_of_ne _ (hn4.bndDistinct i hiMem).symm] at oRd
          cases Option.some.inj (oRd.symm.trans rdHi4); exact hHi10)
      have hbEq : Function.update m.bounds i tg.chunk = bNew := by
        funext j; by_cases hj : j = i <;> simp [bNew, hj]
      have hwhole5 : (writeUpdateBounds S).Runs s4 t _ _ :=
        Routine.seq_runs (nR S 17) step5a (Routine.branch_runs hbr (Routine.seq_runs (nR S 17) stepLo stepHi))
      have hs4bSz : s4b.size = s4.size := by
        change s4b.heap.keys.card = s4.heap.keys.card
        rw [hs4bh, hs4h, Finmap.keys_union, Finmap.keys_union,
          Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; intro x h1 h2; exact hdLo x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)),
          Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; intro x h1 h2; exact hdis4 x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)),
          (show (owned4.insert (loBnd i) rLoN).keys = owned4.keys by simpa using hkeys4b)]
      have hcostC1 : (copyKeyFields S (nR S 4) (nR S 9) (nR S 8)).cost ≤ 20 := by simp [copyKeyFields, ops, Script.cost]
      have hcostC2 : (copyKeyFields S (nR S 5) (nR S 10) (nR S 8)).cost ≤ 20 := by simp [copyKeyFields, ops, Script.cost]
      have hs4aSz' : s4a.size = s4.size := rfl
      refine ⟨t, _, _, hwhole5.mono le_rfl (by omega),
        hth, hdHi, by simpa [hbEq] using hn5, hnf5.trans (hnf4b.trans hnf4),
        ⟨by
           have e1 : (owned4.insert (loBnd i) rLoN).keys = owned4.keys := hkeys4b
           have e2 : ((owned4.insert (loBnd i) rLoN).insert (hiBnd i) rHiN).keys =
               (owned4.insert (loBnd i) rLoN).keys := hkeys5
           rw [e2, e1, kept.keys_eq],
         kept.header_eq, fun j hj ha hb => by
           rw [Finmap.lookup_insert_of_ne _ (hb i hiMem).2,
             Finmap.lookup_insert_of_ne _ (hb i hiMem).1, kept.lookup_eq j hj ha]⟩,
        safe_isolated_key (m := { m with db := dbTidy }) hn4 (safe_isolated_key (m := { m with db := dbTidy }) hn4 iso4 hkLoOwn) hkHiOwn, by omega,
        fun k h8 h9 h10 _ => by simp [t, s4b, s4a, Store.put, nR_ne h8, nR_ne h10, nR_ne h9]⟩
  obtain ⟨t, owned5, wBnd, run5, hth, hdis5, hn5, hnf5, foot, iso5, hwBnd, htkeep⟩ := hstep5
  have hwhole := Routine.seq_runs (nR S 17) run1
    (Routine.seq_runs (nR S 17) run2
      (Routine.seq_runs (nR S 17) run3
        (Routine.seq_runs (nR S 17) run4 run5)))
  have hshHome : shadowDB dbHome = (BucketMemory.editHome adjC.ret.data i destOpt).ret := by
    simp only [dbHome, BucketMemory.editHome, shadowDB, ← hshAdj]
  have hwC_eq : (RecordKeys.write (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ i d).time =
      adjC.time + (BucketMemory.editHome adjC.ret.data i destOpt).time + (2 + tidyC.time + 2 + 2) := by
    simp only [RecordKeys.write, adjC, destOpt, tidyC, hshHome]; rfl
  have hcost3a : (ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
         .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).cost ≤ 4 := by
    simp [ops, Script.cost]
  have hposEh : 1 ≤ (BucketMemory.editHome adjC.ret.data i destOpt).time := by
    simp [BucketMemory.editHome, Registry.edit]
  have hs0Sz : s.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot := by
    change s.heap.keys.card ≤ _
    rw [hheap, Finmap.keys_union, Finset.card_union_of_disjoint]
    · have := hn.bkt.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro x h1 h2; exact hdis x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)
  have hs4Sz : s4.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot4 := hs4aSz
  refine ⟨t, owned5, slot4, _,
    hwhole.mono le_rfl (by
      have h2aSz : (RegisterMap.gather (embFl S) s2a).size = s2.size := rfl
      have h2aSz' : s2a.size = s2.size := rfl
      omega),
    hth, hdis5, by simpa [RecordKeys.write, adj, destOpt, dbHome, dbTidy, bNew] using hn5, hnf5, foot, iso5, ?_, ?_⟩
  · rw [hwC_eq, Nat.mul_add, Nat.mul_add]
    have hR1 : polyRate S + 2 * cmpClock12 + 120 ≤ polyNavRate S := by dsimp [polyNavRate]; omega
    have hR2 : polyRate S ≤ polyNavRate S := by dsimp [polyNavRate]; omega
    have hR3 : 1000 ≤ polyNavRate S := by dsimp [polyNavRate, polyRate]; omega
    have hm1 := Nat.mul_le_mul_right adjC.time hR1
    have hm2 := Nat.mul_le_mul_right tidyC.time hR2
    have hm3 : polyNavRate S * (2 + tidyC.time + 2 + 2) = polyNavRate S * tidyC.time + 6 * polyNavRate S := by ring
    rw [hm3]
    omega
  · intro k hk
    have h8 : k ≠ 8 := by rintro rfl; omega
    have h9 : k ≠ 9 := by rintro rfl; omega
    have h10 : k ≠ 10 := by rintro rfl; omega
    have h17 : k ≠ 17 := by rintro rfl; omega
    have h6 : k ≠ 6 := by rintro rfl; omega
    have h7 : k ≠ 7 := by rintro rfl; omega
    exact (htkeep k h8 h9 h10 h17).trans ((hs4nR k).trans ((hs3nR k).trans
      ((hs2keep k h8 h9 h10 h17).trans (hs1keep k h6 h7 h17))))

end DCH.Unified.Bootstrap.PolyNav
