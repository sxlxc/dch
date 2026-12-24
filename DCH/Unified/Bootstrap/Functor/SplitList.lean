module

public import DCH.Unified.Bootstrap.Functor.SplitNode
public import DCH.Unified.Bootstrap.PolyNavSplit
import all DCH.Unified.Bootstrap.PolyNavSplit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyNavSplit
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open IntervalTree.Sentinels.Symbolic RecordKeys
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (nodeId)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open DCH.Unified.Bootstrap.CostShadow
open DCH.Unified.Bootstrap.PolyFleet
open DCH.Unified.Bootstrap.PolyPage
open DCH.Unified.Bootstrap.PolyPageOps
open DCH.Unified.Bootstrap.PolyNav
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}


theorem safe_splitsLoop_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned evRows frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m uFb}
    {fb : RecordKeys.Row}
    (evs : List RecordKeys.Event) (evAddrs : List ℕ)
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = evRows ∪ (owned ∪ frame))
    (hevDisO : evRows.Disjoint owned) (hevDisF : evRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hevKeys : evRows.keys = evAddrs.toFinset) (hevNd : evAddrs.Nodup)
    (hevCh : EventChain c loExt hiExt evRows (s.reg (nR S 16)) evs evAddrs)
    (hn : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hval : BucketMemory.Valid hp.toVerticalHeap point m.db)
    (hevsOk : ∀ ev ∈ evs,
      ev.old ∈ rootNodes m.tree.root ∧ ev.sibling ∈ rootNodes m.tree.root ∧
      ev.parent ∈ rootNodes m.tree.root ∧
      (∀ q ∈ ev.leftHigh.origin, q.Valid tag) ∧ (∀ q ∈ ev.rightLow.origin, q.Valid tag) ∧
      KeyOwned12 tickets owned (hiExt ev.old) ev.leftHigh ∧
      KeyOwned12 tickets owned (loExt ev.sibling) ev.rightLow)
    (vbnd : ∀ i ∈ lineSet,
      (∀ q ∈ (m.bounds i).1.origin, q.Valid tag) ∧ (∀ q ∈ (m.bounds i).2.origin, q.Valid tag))
    (hfbV : fb.Valid tag) (hfb : PointAt12 frame uFb fb)
    (r10 : s.reg (nR S 10) = if s.reg (nR S 16) = .nil then .scalar 1 else .nil)
    (r18 : s.reg (nR S 18) = .ptr uFb)
    (r19 : s.reg (nR S 19) = .nil) :
    let z := RecordKeys.splits hp.toVerticalHeap point m.bounds m.db evs.reverse
    let zC := RecordKeys.splits (costHeap D) point m.bounds (shadowDB m.db) evs.reverse
    ∃ t owned' slot' work,
      (Routine.repeatWhile (.equal (nR S 10) (nR S 19)) (nR S 17) (splitsBody S)).Runs s t work
        (frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot + evAddrs.length + lineSet.card + 3) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
        resSet lineSet slot' rootW nodeArW lineArW nodeOrder lineOrder { m with db := z.ret.data } ∧
      nonFleet owned' resSet slot' = nonFleet owned resSet slot ∧
      NonFleetKept c resSet slot slot' owned owned' ∧
      fleetCap resSet slot' ≤ fleetCap resSet slot ∧
      work + fleetCredit resSet slot' ≤
        fleetCredit resSet slot + (polyNavRate S + 30) * zC.time + 2 ∧
      (∀ k : Fin 20, k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  induction evs generalizing s evRows evAddrs owned slot m with
  | nil =>
    cases evAddrs with
    | cons _ _ => exact hevCh.elim
    | nil =>
      have h16 : s.reg (nR S 16) = .nil := hevCh
      have hstop : (Comparison.equal (nR S 10) (nR S 19)).target s = some false := by
        simp [Comparison.target, r10, h16, r19]
      have hevE : evRows = ∅ := finmap_eq_empty_of_keys (by rw [hevKeys]; simp)
      have hsz : s.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot := by
        change s.heap.keys.card ≤ _
        rw [hheap, hevE, Finmap.empty_union, union_card_of_disjoint hdisOF]
        have := hn.bkt.owned_card_le; omega
      exact ⟨s, owned, slot, 1, (Routine.while_done hstop).mono le_rfl (by omega),
        by simpa [hevE] using hheap, hdisOF, hn, rfl, NonFleetKept.refl .., le_rfl,
        by simp [RecordKeys.splits]; omega, fun _ _ => rfl⟩
  | cons ev evs' ih =>
    cases evAddrs with
    | nil => exact hevCh.elim
    | cons p ps =>
      obtain ⟨pRow, nextW, h16, hpRd, r0, r1, r2, r3, r4, r5, hchTail⟩ := hevCh
      obtain ⟨hpNot, hnd'⟩ := List.nodup_cons.mp hevNd
      have hgo : (Comparison.equal (nR S 10) (nR S 19)).target s = some true := by
        simp [Comparison.target, r10, h16, r19]
      have hpInEv : p ∈ evRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hpRd)
      have hlkP : s.heap.lookup p = some pRow := by
        rw [hheap, Finmap.lookup_union_left hpInEv, hpRd]
      let s1 := (((((s.put (nR S 11) (.ptr (c.nodes.address (.head ev.old)))).put
        (nR S 12) (.ptr (c.nodes.address (.head ev.sibling)))).put
        (nR S 13) (.ptr (c.nodes.address (.head ev.parent)))).put
        (nR S 0) nextW).put (nR S 14) (.ptr (hiExt ev.old))).put (nR S 15) (.ptr (loExt ev.sibling))
      have hev1 : (ops [.read (nR S 16) 0 (nR S 11),
             .read (nR S 16) 1 (nR S 12),
             .read (nR S 16) 2 (nR S 13),
             .read (nR S 16) 3 (nR S 0),
             .read (nR S 16) 4 (nR S 14),
             .read (nR S 16) 5 (nR S 15)] : Script (NavRegs S) 12).exec s = some s1 := by
        simp [ops, Script.exec, Atom.exec, Store.put, h16, hlkP, r0, r1, r2, r3, r4, r5,
          nR_ne (by decide : (16 : Fin 20) ≠ 11), nR_ne (by decide : (16 : Fin 20) ≠ 12),
          nR_ne (by decide : (16 : Fin 20) ≠ 13), nR_ne (by decide : (16 : Fin 20) ≠ 0),
          nR_ne (by decide : (16 : Fin 20) ≠ 14), s1]
      have step1 := ((ops [.read (nR S 16) 0 (nR S 11),
             .read (nR S 16) 1 (nR S 12),
             .read (nR S 16) 2 (nR S 13),
             .read (nR S 16) 3 (nR S 0),
             .read (nR S 16) 4 (nR S 14),
             .read (nR S 16) 5 (nR S 15)] : Script (NavRegs S) 12).sound (nR S 17) hev1).1
      have hcost1 : (ops [.read (nR S 16) 0 (nR S 11),
             .read (nR S 16) 1 (nR S 12),
             .read (nR S 16) 2 (nR S 13),
             .read (nR S 16) 3 (nR S 0),
             .read (nR S 16) 4 (nR S 14),
             .read (nR S 16) 5 (nR S 15)] : Script (NavRegs S) 12).cost ≤ 12 := by simp [ops, Script.cost]
      have hs1_16 : s1.reg (nR S 16) = .ptr p := by
        simp [s1, Store.put, nR_ne (by decide : (16 : Fin 20) ≠ 15), nR_ne (by decide : (16 : Fin 20) ≠ 14),
          nR_ne (by decide : (16 : Fin 20) ≠ 0), nR_ne (by decide : (16 : Fin 20) ≠ 13),
          nR_ne (by decide : (16 : Fin 20) ≠ 12), nR_ne (by decide : (16 : Fin 20) ≠ 11), h16]
      have hpLiveS1 : p ∈ s1.heap := by
        change p ∈ s.heap; rw [hheap]; exact Finmap.mem_union.mpr (.inl hpInEv)
      have stepFree := Barrier.freeReg_runs s1 (nR S 16) hs1_16 hpLiveS1
      let s2 : Store (NavRegs S) 12 := ⟨s1.reg, s1.heap.erase p⟩
      let evRows' := evRows.erase p
      have hevKeys' : evRows'.keys = ps.toFinset := by
        rw [Finmap.keys_erase, hevKeys, List.toFinset_cons, Finset.erase_insert (by simpa [List.mem_toFinset] using hpNot)]
      have hevDisO' : evRows'.Disjoint owned := fun a h1 h2 => hevDisO a (mem_of_mem_erase h1) h2
      have hevDisF' : evRows'.Disjoint frame := fun a h1 h2 => hevDisF a (mem_of_mem_erase h1) h2
      have hevDisOF : evRows.Disjoint (owned ∪ frame) := fun a h1 h2 =>
        (Finmap.mem_union.mp h2).elim (hevDisO a h1) (hevDisF a h1)
      have hs2h : s2.heap = owned ∪ (evRows' ∪ frame) := by
        have h1' : s2.heap = evRows' ∪ (owned ∪ frame) := by
          change s.heap.erase p = _; rw [hheap]; exact erase_union_left hpInEv hevDisOF
        rw [h1']; apply Finmap.ext_lookup; intro a
        by_cases haO : a ∈ owned
        · have haE : a ∉ evRows' := fun h => hevDisO' a h haO
          rw [Finmap.lookup_union_right haE, Finmap.lookup_union_left haO, Finmap.lookup_union_left haO]
        · rw [Finmap.lookup_union_right haO]
          by_cases haE : a ∈ evRows'
          · rw [Finmap.lookup_union_left haE, Finmap.lookup_union_left haE]
          · rw [Finmap.lookup_union_right haE, Finmap.lookup_union_right haO, Finmap.lookup_union_right haE]
      have hdisO_EF : owned.Disjoint (evRows' ∪ frame) := fun a haO haEF =>
        (Finmap.mem_union.mp haEF).elim (fun h => hevDisO' a h haO) (hdisOF a haO)
      let s3 := s2.put (nR S 16) nextW
      have hev3 : (assign (.copy (nR S 0) (nR S 16)) : Script (NavRegs S) 12).exec s2 = some s3 := by
        simp [assign, Script.exec, Atom.exec, Assignment.eval, s2, s1, Store.put,
          nR_ne (by decide : (0 : Fin 20) ≠ 15), nR_ne (by decide : (0 : Fin 20) ≠ 14), s3]
      have step3 := ((assign (.copy (nR S 0) (nR S 16)) : Script (NavRegs S) 12).sound (nR S 17) hev3).1
      obtain ⟨hevOld, hevSib, hevPar, vLHi, vRLo, hLHi, hRLo⟩ := hevsOk ev (.head _)
      have hnotArea : ∀ u ∈ rootNodes m.tree.root, ∀ x ∈ nodeOwnKeys addr loExt hiExt pgSlot u,
          x ∉ c.areaAll ∧ x ∉ fleetKeys resSet slot := by
        intro u hu x hx
        constructor
        · intro hm
          simp only [Registry.Native.Directory.areaAll, Registry.Native.Directory.area,
            Finset.mem_union, Finset.mem_image] at hm
          rcases hm with (⟨ref, href, rfl⟩ | ⟨ref, href, rfl⟩) | ⟨ref, href, rfl⟩
          · exact hn.nodeDisjReg u hu (some .actual) ref href hx
          · exact hn.nodeDisjReg u hu (some .canonical) ref href hx
          · exact hn.nodeDisjReg u hu (some .settled) ref href hx
        · intro hm
          have hst : x ∈ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet :=
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hu, hx⟩))
          exact Finset.disjoint_left.mp hn.structDisjFleet hst hm
      have hLHiNA := hnotArea ev.old hevOld (hiExt ev.old) (by simp [nodeOwnKeys])
      have hRLoNA := hnotArea ev.sibling hevSib (loExt ev.sibling) (by simp [nodeOwnKeys])
      have hfbEF : PointAt12 (evRows' ∪ frame) uFb fb := by
        have ⟨r0, rd0, _⟩ := hfb
        refine hfb.mono ?_
        rw [Finmap.lookup_union_right (fun hm => hevDisF' uFb hm (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd0)))]
      obtain ⟨s4, owned1, slot1, wSp, runSp, hs4h, hdis1_EF, hn1, hnf1, hkept1, hcap1, hcred1, hs4keep⟩ :=
        safe_polyNavSplit_runs S s3 hs2h hdisO_EF hn hval hevOld hevSib hevPar vbnd vLHi vRLo hLHi hRLo
          hLHiNA.1 hRLoNA.1 hLHiNA.2 hRLoNA.2 hfbV hfbEF
          (by simp [s3, s2, s1, Store.put, nR_ne (by decide : (11 : Fin 20) ≠ 16),
              nR_ne (by decide : (11 : Fin 20) ≠ 15), nR_ne (by decide : (11 : Fin 20) ≠ 14),
              nR_ne (by decide : (11 : Fin 20) ≠ 0), nR_ne (by decide : (11 : Fin 20) ≠ 13),
              nR_ne (by decide : (11 : Fin 20) ≠ 12)])
          (by simp [s3, s2, s1, Store.put, nR_ne (by decide : (12 : Fin 20) ≠ 16),
              nR_ne (by decide : (12 : Fin 20) ≠ 15), nR_ne (by decide : (12 : Fin 20) ≠ 14),
              nR_ne (by decide : (12 : Fin 20) ≠ 0), nR_ne (by decide : (12 : Fin 20) ≠ 13)])
          (by simp [s3, s2, s1, Store.put, nR_ne (by decide : (13 : Fin 20) ≠ 16),
              nR_ne (by decide : (13 : Fin 20) ≠ 15), nR_ne (by decide : (13 : Fin 20) ≠ 14),
              nR_ne (by decide : (13 : Fin 20) ≠ 0)])
          (by simp [s3, s2, s1, Store.put, nR_ne (by decide : (14 : Fin 20) ≠ 16),
              nR_ne (by decide : (14 : Fin 20) ≠ 15)])
          (by simp [s3, s2, s1, Store.put, nR_ne (by decide : (15 : Fin 20) ≠ 16)])
          (by simp [s3, s2, s1, Store.put, nR_ne (by decide : (18 : Fin 20) ≠ 16),
              nR_ne (by decide : (18 : Fin 20) ≠ 15), nR_ne (by decide : (18 : Fin 20) ≠ 14),
              nR_ne (by decide : (18 : Fin 20) ≠ 0), nR_ne (by decide : (18 : Fin 20) ≠ 13),
              nR_ne (by decide : (18 : Fin 20) ≠ 12), nR_ne (by decide : (18 : Fin 20) ≠ 11), r18])
          (by simp [s3, s2, s1, Store.put, nR_ne (by decide : (19 : Fin 20) ≠ 16),
              nR_ne (by decide : (19 : Fin 20) ≠ 15), nR_ne (by decide : (19 : Fin 20) ≠ 14),
              nR_ne (by decide : (19 : Fin 20) ≠ 0), nR_ne (by decide : (19 : Fin 20) ≠ 13),
              nR_ne (by decide : (19 : Fin 20) ≠ 12), nR_ne (by decide : (19 : Fin 20) ≠ 11), r19])
      have hs4_19 : s4.reg (nR S 19) = .nil :=
        (hs4keep 19 (.inr (.inr rfl))).trans (by
          simp [s3, s2, s1, Store.put, nR_ne (by decide : (19 : Fin 20) ≠ 16),
            nR_ne (by decide : (19 : Fin 20) ≠ 15), nR_ne (by decide : (19 : Fin 20) ≠ 14),
            nR_ne (by decide : (19 : Fin 20) ≠ 0), nR_ne (by decide : (19 : Fin 20) ≠ 13),
            nR_ne (by decide : (19 : Fin 20) ≠ 12), nR_ne (by decide : (19 : Fin 20) ≠ 11), r19])
      have hs4_18 : s4.reg (nR S 18) = .ptr uFb :=
        (hs4keep 18 (.inr (.inl rfl))).trans (by
          simp [s3, s2, s1, Store.put, nR_ne (by decide : (18 : Fin 20) ≠ 16),
            nR_ne (by decide : (18 : Fin 20) ≠ 15), nR_ne (by decide : (18 : Fin 20) ≠ 14),
            nR_ne (by decide : (18 : Fin 20) ≠ 0), nR_ne (by decide : (18 : Fin 20) ≠ 13),
            nR_ne (by decide : (18 : Fin 20) ≠ 12), nR_ne (by decide : (18 : Fin 20) ≠ 11), r18])
      have hs4_16 : s4.reg (nR S 16) = nextW :=
        (hs4keep 16 (.inl rfl)).trans (by simp [s3, Store.put])
      have step5 := setFlag_runs S (nR S 16) (nR S 19) (nR S 10) s4 hs4_19
      let s5 := s4.put (nR S 10) (if s4.reg (nR S 16) = .nil then .scalar 1 else .nil)
      have hbody := Routine.seq_runs (nR S 17) step1
        (Routine.seq_runs (nR S 17) stepFree
          (Routine.seq_runs (nR S 17) step3 (Routine.seq_runs (nR S 17) runSp step5)))
      have hdis1F : owned1.Disjoint frame := fun a haO haF => hdis1_EF a haO (Finmap.mem_union.mpr (.inr haF))
      have hevDisO1 : evRows'.Disjoint owned1 := fun a haE haO => hdis1_EF a haO (Finmap.mem_union.mpr (.inl haE))
      have hs5h : s5.heap = evRows' ∪ (owned1 ∪ frame) := by
        change s4.heap = _; rw [hs4h]
        apply Finmap.ext_lookup; intro a
        by_cases haE : a ∈ evRows'
        · have haO : a ∉ owned1 := fun h => hevDisO1 a haE h
          rw [Finmap.lookup_union_right haO, Finmap.lookup_union_left haE, Finmap.lookup_union_left haE]
        · rw [Finmap.lookup_union_right haE]
          by_cases haO : a ∈ owned1
          · rw [Finmap.lookup_union_left haO, Finmap.lookup_union_left haO]
          · rw [Finmap.lookup_union_right haO, Finmap.lookup_union_right haE, Finmap.lookup_union_right haO]
      have hevsOk1 : ∀ ev' ∈ evs',
          ev'.old ∈ rootNodes m.tree.root ∧ ev'.sibling ∈ rootNodes m.tree.root ∧
          ev'.parent ∈ rootNodes m.tree.root ∧
          (∀ q ∈ ev'.leftHigh.origin, q.Valid tag) ∧ (∀ q ∈ ev'.rightLow.origin, q.Valid tag) ∧
          KeyOwned12 tickets owned1 (hiExt ev'.old) ev'.leftHigh ∧
          KeyOwned12 tickets owned1 (loExt ev'.sibling) ev'.rightLow := by
        intro ev' hev'
        obtain ⟨hO, hS, hP, v1, v2, hk1, hk2⟩ := hevsOk ev' (.tail _ hev')
        have hNA1 := hnotArea ev'.old hO (hiExt ev'.old) (by simp [nodeOwnKeys])
        have hNA2 := hnotArea ev'.sibling hS (loExt ev'.sibling) (by simp [nodeOwnKeys])
        refine ⟨hO, hS, hP, v1, v2, ?_, ?_⟩
        · have ⟨r0', rd0', _⟩ := hk1
          exact hk1.mono (hkept1.lookup_eq _ (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd0', hNA1.2⟩) hNA1.1)
        · have ⟨r0', rd0', _⟩ := hk2
          exact hk2.mono (hkept1.lookup_eq _ (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd0', hNA2.2⟩) hNA2.1)
      have hs5_16 : s5.reg (nR S 16) = nextW :=
        (Function.update_of_ne (nR_ne (by decide : (16 : Fin 20) ≠ 10)) ..).trans hs4_16
      have hval1 : BucketMemory.Valid hp.toVerticalHeap point (RecordKeys.split hp.toVerticalHeap point m.bounds m.db ev).ret.data :=
        split_valid_db point m.bounds m.db hval ev
      obtain ⟨t, owned', slot', wRest, runRest, hth, hdis', hn', hnf', hkept', hcap', hcred', htkeep⟩ :=
        ih ps s5 hs5h hevDisO1 hevDisF' hdis1F hevKeys' hnd' (hs5_16.symm ▸ eventChain_erase hchTail hpNot)
          hn1 hval1 hevsOk1 vbnd (by rw [hs5_16]; simp [s5, Store.put, hs4_16])
          ((Function.update_of_ne (nR_ne (by decide : (18 : Fin 20) ≠ 10)) ..).trans hs4_18)
          ((Function.update_of_ne (nR_ne (by decide : (19 : Fin 20) ≠ 10)) ..).trans hs4_19)
      have htot := Routine.while_step hgo hbody runRest
      have hs0Sz : s.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot + ps.length + 1 := by
        change s.heap.keys.card ≤ _
        rw [hheap, union_card_of_disjoint hevDisOF, union_card_of_disjoint hdisOF, hevKeys,
          List.toFinset_card_of_nodup hevNd, List.length_cons]
        have := hn.bkt.owned_card_le; omega
      have hs2Sz : s2.size + 1 = s.size := by
        change (s.heap.erase p).keys.card + 1 = s.heap.keys.card
        rw [Finmap.keys_erase, Finset.card_erase_add_one (Finmap.mem_keys.mpr (show p ∈ s.heap from hpLiveS1))]
      have hEFcard : (evRows' ∪ frame).keys.card = ps.length + frame.keys.card := by
        rw [union_card_of_disjoint hevDisF', hevKeys', List.toFinset_card_of_nodup hnd']
      have hs4Sz : s4.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot + ps.length := by
        change s4.heap.keys.card ≤ _
        rw [hs4h, union_card_of_disjoint hdis1_EF, hEFcard]
        have := hn1.bkt.owned_card_le; omega
      have hcost3 : (assign (.copy (nR S 0) (nR S 16)) : Script (NavRegs S) 12).cost ≤ 2 := by simp [assign, Script.cost]
      have hsh1 := shadowDB_split point m.bounds m.db hval ev
      have hrev := splits_append_singleton (hp0 := hp.toVerticalHeap) point m.bounds m.db evs'.reverse ev
      have hrevC := splits_append_singleton (hp0 := costHeap D) point m.bounds (shadowDB m.db) evs'.reverse ev
      have hspPos : 1 ≤ (RecordKeys.split (costHeap D) point m.bounds (shadowDB m.db) ev).time := by
        simp [RecordKeys.split]
      have hsz1 : s1.size = s.size := rfl
      have hsz3 : s3.size = s2.size := rfl
      have hsz5 : (s4.put (nR S 10) (if s4.reg (nR S 16) = .nil then .scalar 1 else .nil)).size = s4.size := rfl
      refine ⟨t, owned', slot', _,
        htot.mono le_rfl (by dsimp only [List.length_cons]; rw [hEFcard, hnf1]; omega),
        hth, hdis', by rw [List.reverse_cons, hrev.1]; exact hn',
        hnf'.trans hnf1, hkept1.trans hkept', hcap'.trans hcap1, ?_, fun k hk => by
          refine (htkeep k hk).trans ?_
          rcases hk with rfl | rfl
          · exact ((Function.update_of_ne (nR_ne (by decide : (18 : Fin 20) ≠ 10)) ..).trans hs4_18).trans r18.symm
          · exact ((Function.update_of_ne (nR_ne (by decide : (19 : Fin 20) ≠ 10)) ..).trans hs4_19).trans r19.symm⟩
      simp only [List.reverse_cons]
      have hrevC2 : (RecordKeys.splits (costHeap D) point m.bounds (shadowDB m.db) (evs'.reverse ++ [ev])).time =
          (RecordKeys.split (costHeap D) point m.bounds (shadowDB m.db) ev).time +
          (RecordKeys.splits (costHeap D) point m.bounds (shadowDB (RecordKeys.split hp.toVerticalHeap point m.bounds m.db ev).ret.data) evs'.reverse).time + 1 := by
        rw [hrevC.2, hsh1]
      rw [hrevC2, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      have hmulSp : polyNavRate S * (RecordKeys.split (costHeap D) point m.bounds (shadowDB m.db) ev).time + 25 ≤
          (polyNavRate S + 30) * (RecordKeys.split (costHeap D) point m.bounds (shadowDB m.db) ev).time := by
        rw [Nat.add_mul]
        have : 30 ≤ 30 * (RecordKeys.split (costHeap D) point m.bounds (shadowDB m.db) ev).time := by omega
        omega
      dsimp only at hcred'
      omega

theorem safe_polyNavSplits_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned evRows frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m uFb}
    {fb : RecordKeys.Row}
    (evs : List RecordKeys.Event) (evAddrs : List ℕ)
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = evRows ∪ (owned ∪ frame))
    (hevDisO : evRows.Disjoint owned) (hevDisF : evRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hevKeys : evRows.keys = evAddrs.toFinset) (hevNd : evAddrs.Nodup)
    (hevCh : EventChain c loExt hiExt evRows (s.reg (nR S 16)) evs evAddrs)
    (hn : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hval : BucketMemory.Valid hp.toVerticalHeap point m.db)
    (hevsOk : ∀ ev ∈ evs,
      ev.old ∈ rootNodes m.tree.root ∧ ev.sibling ∈ rootNodes m.tree.root ∧
      ev.parent ∈ rootNodes m.tree.root ∧
      (∀ q ∈ ev.leftHigh.origin, q.Valid tag) ∧ (∀ q ∈ ev.rightLow.origin, q.Valid tag) ∧
      KeyOwned12 tickets owned (hiExt ev.old) ev.leftHigh ∧
      KeyOwned12 tickets owned (loExt ev.sibling) ev.rightLow)
    (vbnd : ∀ i ∈ lineSet,
      (∀ q ∈ (m.bounds i).1.origin, q.Valid tag) ∧ (∀ q ∈ (m.bounds i).2.origin, q.Valid tag))
    (hfbV : fb.Valid tag) (hfb : PointAt12 frame uFb fb)
    (r18 : s.reg (nR S 18) = .ptr uFb)
    (r19 : s.reg (nR S 19) = .nil) :
    let z := RecordKeys.splits hp.toVerticalHeap point m.bounds m.db evs.reverse
    let zC := RecordKeys.splits (costHeap D) point m.bounds (shadowDB m.db) evs.reverse
    ∃ t owned' slot' work,
      (polyNavSplits S).Runs s t work
        (frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot + evAddrs.length + lineSet.card + 3) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
        resSet lineSet slot' rootW nodeArW lineArW nodeOrder lineOrder { m with db := z.ret.data } ∧
      nonFleet owned' resSet slot' = nonFleet owned resSet slot ∧
      NonFleetKept c resSet slot slot' owned owned' ∧
      fleetCap resSet slot' ≤ fleetCap resSet slot ∧
      work + fleetCredit resSet slot' ≤
        fleetCredit resSet slot + (polyNavRate S + 30) * zC.time + 6 ∧
      (∀ k : Fin 20, k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  have step1 := setFlag_runs S (nR S 16) (nR S 19) (nR S 10) s r19
  let s1 := s.put (nR S 10) (if s.reg (nR S 16) = .nil then .scalar 1 else .nil)
  have hs1_16 : s1.reg (nR S 16) = s.reg (nR S 16) := Function.update_of_ne (nR_ne (by decide : (16 : Fin 20) ≠ 10)) ..
  have hs1_18 : s1.reg (nR S 18) = .ptr uFb := (Function.update_of_ne (nR_ne (by decide : (18 : Fin 20) ≠ 10)) ..).trans r18
  have hs1_19 : s1.reg (nR S 19) = .nil := (Function.update_of_ne (nR_ne (by decide : (19 : Fin 20) ≠ 10)) ..).trans r19
  obtain ⟨t, owned', slot', wL, runL, hth, hdis', hn', hnf', hkept', hcap', hcred', htkeep⟩ :=
    safe_splitsLoop_runs S evs evAddrs s1 hheap hevDisO hevDisF hdisOF hevKeys hevNd
      (hs1_16.symm ▸ hevCh) hn hval hevsOk vbnd hfbV hfb (by rw [hs1_16]; simp [s1, Store.put]) hs1_18 hs1_19
  have htot := Routine.seq_runs (nR S 17) step1 runL
  have hs0Sz : s.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot + evAddrs.length := by
    have hevDisOF : evRows.Disjoint (owned ∪ frame) := fun a h1 h2 =>
      (Finmap.mem_union.mp h2).elim (hevDisO a h1) (hevDisF a h1)
    change s.heap.keys.card ≤ _
    rw [hheap, union_card_of_disjoint hevDisOF, union_card_of_disjoint hdisOF, hevKeys, List.toFinset_card_of_nodup hevNd]
    have := hn.bkt.owned_card_le; omega
  refine ⟨t, owned', slot', _, htot.mono le_rfl (by omega), hth, hdis', hn', hnf', hkept', hcap',
    by omega, fun k hk => (htkeep k hk).trans (Function.update_of_ne (nR_ne (by rcases hk with rfl|rfl <;> decide)) ..)⟩

end DCH.Unified.Bootstrap.PolyNavSplit
