module

public import DCH.Unified.Bootstrap.Functor.FleetClear
import all DCH.Unified.Bootstrap.PolyFleet
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyFleet
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open Merger.Physical.BridgeCode (Script Atom ops assign)
open CostShadow
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}


theorem safe_repLoop_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e page point owned frame pktRows resSet m db}
    (xs : List Registry.Native.Entry) (is : List ℕ)
    (hheap : s.heap = pktRows ∪ (owned ∪ frame))
    (hpktDisO : pktRows.Disjoint owned) (hpktDisF : pktRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hpktKeys : pktRows.keys = (xs.map Registry.Native.Entry.address).toFinset)
    (hxsNd : (xs.map Registry.Native.Entry.address).Nodup)
    (hrep : SafeBuckets S c e page point owned resSet m db)
    (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (hxs : xs.map Registry.Native.Entry.site = is.map Incidence.Ref.line)
    (hisNd : is.Nodup)
    (hfresh : ∀ i ∈ is, db.links.actual.owner i = none)
    (hlive : ∀ i ∈ is, Incidence.Ref.line i ∈ c.nodes.live)
    (hpktCh : PktChain pktRows c (s.reg (hi S 2)) xs)
    (h4 : s.reg (hi S 4) = .nil)
    (h14 : s.reg (hi S 14) = (if s.reg (hi S 2) = .nil then .scalar 1 else .nil)) :
    let z := BucketMemory.replenish hp.toVerticalHeap point db is
    let zC := BucketMemory.replenish (costHeap D) point (shadowDB db) is
    ∃ t owned' m' work,
      (Routine.repeatWhile (.equal (hi S 14) (hi S 4)) (hi S 15) (repBody S)).Runs s t work
        (frame.keys.card + nonFleet owned resSet m + fleetCap resSet m' + xs.length + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      SafeBuckets S c e page point owned' resSet m' z.ret ∧
      nonFleet owned' resSet m' = nonFleet owned resSet m ∧
      NonFleetKept c resSet m m' owned owned' ∧
      fleetCap resSet m ≤ fleetCap resSet m' ∧
      work + fleetCredit resSet m' ≤ fleetCredit resSet m + (S.rate + 250) * zC.time ∧
      (∀ k : Fin 16, 5 ≤ k.val ∧ k.val ≤ 13 → t.reg (hi S k) = s.reg (hi S k)) := by
  induction xs generalizing s pktRows owned m db is with
  | nil =>
    cases is with
    | cons _ _ => simp at hxs
    | nil =>
      have h2 : s.reg (hi S 2) = .nil := hpktCh
      have hstop : (Comparison.equal (hi S 14) (hi S 4)).target s = some false := by
        simp [Comparison.target, h14, h2, h4]
      have hpktEmpty : pktRows = ∅ := finmap_eq_empty_of_keys (by rw [hpktKeys]; simp)
      have hsz : s.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + 0 + 1 := by
        change s.heap.keys.card ≤ _
        rw [hheap, hpktEmpty, Finmap.empty_union, Finmap.keys_union, Finset.card_union_of_disjoint]
        · have := hrep.owned_card_le; omega
        · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdisOF a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
      exact ⟨s, owned, m, 1, (Routine.while_done hstop).mono le_rfl hsz,
        by simpa [hpktEmpty] using hheap, hdisOF, hrep, rfl, NonFleetKept.refl .., le_rfl,
        by simp [BucketMemory.replenish]; omega, fun _ _ => rfl⟩
  | cons x xs' ih =>
    cases is with
    | nil => simp at hxs
    | cons i is' =>
      simp only [List.map_cons, List.cons.injEq] at hxs
      obtain ⟨hxSite, hxs'⟩ := hxs
      obtain ⟨hxNot, hnd'⟩ := List.nodup_cons.mp hxsNd
      obtain ⟨hiNotIs, hisNd'⟩ := List.nodup_cons.mp hisNd
      obtain ⟨h2, ⟨pRow, pRd, p0, p1⟩, hpktTail⟩ := hpktCh
      have hgo : (Comparison.equal (hi S 14) (hi S 4)).target s = some true := by
        simp [Comparison.target, h14, h2, h4]
      have hp0_eq : pRow 0 = .ptr (c.nodes.address (.line i)) := by simpa [hxSite] using p0
      have hxInPkt : x.address ∈ pktRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some pRd)
      have hlkP : s.heap.lookup x.address = some pRow := by
        rw [hheap, Finmap.lookup_union_left hxInPkt, pRd]
      let nxtW := Arena.front (xs'.map Registry.Native.Entry.address) .nil
      let s1 := (s.put (hi S 0) (.ptr (c.nodes.address (.line i)))).put (hi S 3) nxtW
      have hev1 : (repPop S).exec s = some s1 := by
        simp [repPop, ops, Script.exec, Atom.exec, Store.put,
          Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 0)),
          h2, hlkP, hp0_eq, p1, s1, nxtW]
      have step1 := ((repPop S).sound (hi S 15) hev1).1
      have hcost1 : (repPop S).cost ≤ 4 := by simp [repPop, ops, Script.cost]
      have hs1_2 : s1.reg (hi S 2) = .ptr x.address := by
        simp [s1, Store.put, Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 3)),
          Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 0)), h2]
      have hxLiveS1 : x.address ∈ s1.heap := by
        change x.address ∈ s.heap; rw [hheap]; exact Finmap.mem_union.mpr (.inl hxInPkt)
      have stepFree := Barrier.freeReg_runs s1 (hi S 2) hs1_2 hxLiveS1
      let s2 : Store (R S) 12 := ⟨s1.reg, s1.heap.erase x.address⟩
      let pkt' := pktRows.erase x.address
      have hpktKeys' : pkt'.keys = (xs'.map Registry.Native.Entry.address).toFinset := by
        rw [Finmap.keys_erase, hpktKeys, List.map_cons, List.toFinset_cons, Finset.erase_insert]
        simpa [List.mem_toFinset] using hxNot
      have hpktDisO' : pkt'.Disjoint owned := fun a h1a h2a =>
        hpktDisO a (mem_of_mem_erase h1a) h2a
      have hpktDisF' : pkt'.Disjoint frame := fun a h1a h2a =>
        hpktDisF a (mem_of_mem_erase h1a) h2a
      have hs2h : s2.heap = pkt' ∪ (owned ∪ frame) := by
        change s.heap.erase x.address = _
        rw [hheap]
        apply Finmap.ext_lookup
        intro a
        by_cases ha : a = x.address
        · rcases ha with rfl
          have hnoP : x.address ∉ pkt' := fun h => (Finmap.mem_erase.mp h).1 rfl
          have hnoOF : x.address ∉ owned ∪ frame := by
            intro hm; rw [Finmap.mem_union] at hm
            rcases hm with h1 | h2
            · exact hpktDisO _ hxInPkt h1
            · exact hpktDisF _ hxInPkt h2
          rw [Finmap.lookup_erase, Finmap.lookup_union_right hnoP, Finmap.lookup_eq_none.mpr hnoOF]
        · rw [Finmap.lookup_erase_ne ha]
          by_cases hp : a ∈ pktRows
          · have hp' : a ∈ pkt' := Finmap.mem_erase.mpr ⟨ha, hp⟩
            rw [Finmap.lookup_union_left hp, Finmap.lookup_union_left hp', Finmap.lookup_erase_ne ha]
          · have hp' : a ∉ pkt' := fun h => hp (mem_of_mem_erase h)
            rw [Finmap.lookup_union_right hp, Finmap.lookup_union_right hp']
      have hs2h_own : s2.heap = owned ∪ (pkt' ∪ frame) := by
        rw [hs2h]
        apply Finmap.ext_lookup
        intro a
        by_cases hp : a ∈ pkt'
        · have hno : a ∉ owned := fun h => hpktDisO' a hp h
          rw [Finmap.lookup_union_left hp, Finmap.lookup_union_right hno, Finmap.lookup_union_left hp]
        · by_cases ho : a ∈ owned
          · rw [Finmap.lookup_union_right hp, Finmap.lookup_union_left ho, Finmap.lookup_union_left ho]
          · rw [Finmap.lookup_union_right hp, Finmap.lookup_union_right ho, Finmap.lookup_union_right ho,
              Finmap.lookup_union_right hp]
      have hdisOPF' : owned.Disjoint (pkt' ∪ frame) := fun a h1a h2a => by
        rw [Finmap.mem_union] at h2a
        rcases h2a with h2p | h2f
        · exact hpktDisO' a h2p h1a
        · exact hdisOF a h1a h2f
      let s2b := s2.put (hi S 2) nxtW
      have hs2b_0 : s2b.reg (hi S 0) = .ptr (c.nodes.address (.line i)) := by
        simp [s2b, s2, s1, Store.put, Function.update_of_ne (hi_ne (by decide : (0 : Fin 16) ≠ 2)),
          Function.update_of_ne (hi_ne (by decide : (0 : Fin 16) ≠ 3))]
      obtain ⟨s3, hevRead, hs3h, hs3_1, hs3keep⟩ :=
        readOwner12_exec S .canonical s2b hs2h_own hrep.reg (hlive i (.head _)) hs2b_0
      have hev3 : (repAfterFree S).exec s2 = some s3 := by
        have ha : (Atom.assignment (.copy (hi S 3) (hi S 2)) : Atom (R S) 12).exec s2 = some s2b := by
          simp [Atom.exec, Assignment.eval, s2b, s2, s1, Store.put]
        simp only [repAfterFree, Script.exec, ha, Option.bind_some, hevRead]
      have step3 := ((repAfterFree S).sound (hi S 15) hev3).1
      have hcost3 : (repAfterFree S).cost ≤ 12 := by simp [repAfterFree, readOwner12, ops, Script.cost]
      have hs3_4 : s3.reg (hi S 4) = .nil := by
        refine (hs3keep (hi S 4) (hi_ne (by decide)) (hi_ne (by decide)) (hi_ne (by decide))).trans ?_
        simp [s2b, s2, s1, Store.put, Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 2)),
          Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 3)),
          Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 0)), h4]
      have hs3_2 : s3.reg (hi S 2) = nxtW := by
        refine (hs3keep (hi S 2) (hi_ne (by decide)) (hi_ne (by decide)) (hi_ne (by decide))).trans ?_
        exact Function.update_self ..
      have hs3_0 : s3.reg (hi S 0) = .ptr (c.nodes.address (.line i)) := by
        refine (hs3keep (hi S 0) (hi_ne (by decide)) (hi_ne (by decide)) (hi_ne (by decide))).trans hs2b_0
      have hs3_hi513 : ∀ k : Fin 16, 5 ≤ k.val ∧ k.val ≤ 13 → s3.reg (hi S k) = s.reg (hi S k) := by
        intro k ⟨hlo, hhi⟩
        refine (hs3keep (hi S k) (hi_ne (by intro eq; subst eq; omega)) (hi_ne (by intro eq; subst eq; omega))
          (hi_ne (by intro eq; subst eq; omega))).trans ?_
        simp [s2b, s2, s1, Store.put,
          Function.update_of_ne (hi_ne (show k ≠ 2 by intro eq; subst eq; omega)),
          Function.update_of_ne (hi_ne (show k ≠ 3 by intro eq; subst eq; omega)),
          Function.update_of_ne (hi_ne (show k ≠ 0 by intro eq; subst eq; omega))]
      let db1 := (BucketMemory.place hp.toVerticalHeap point db i (db.links.canonical.owner i)).ret
      let pC := BucketMemory.place (costHeap D) point (shadowDB db) i (db.links.canonical.owner i)
      have hbranch : ∃ s4 owned1 m1 wPlace,
          (Routine.branch (.equal (hi S 1) (hi S 4)) (Routine.skip (R S) 12) (polyPlace S)).Runs s3 s4 wPlace
            ((pkt' ∪ frame).keys.card + nonFleet owned resSet m + fleetCap resSet m1 + 1) ∧
          s4.heap = owned1 ∪ (pkt' ∪ frame) ∧ owned1.Disjoint (pkt' ∪ frame) ∧
          SafeBuckets S c e page point owned1 resSet m1 db1 ∧
          nonFleet owned1 resSet m1 = nonFleet owned resSet m ∧
          NonFleetKept c resSet m m1 owned owned1 ∧
          fleetCap resSet m ≤ fleetCap resSet m1 ∧
          wPlace + fleetCredit resSet m1 ≤ fleetCredit resSet m + (S.rate + 185) * pC.time ∧
          s4.reg (hi S 2) = nxtW ∧ s4.reg (hi S 4) = .nil ∧
          (∀ k : Fin 16, 5 ≤ k.val ∧ k.val ≤ 13 → s4.reg (hi S k) = s.reg (hi S k)) := by
        cases hcan : db.links.canonical.owner i with
        | none =>
          have hbr : (Comparison.equal (hi S 1) (hi S 4)).target s3 = some true := by
            simp [Comparison.target, hs3_1, Registry.Native.Lane.get, hcan, Registry.Native.page,
              Incidence.Native.ownerWord, hs3_4]
          have hsz3 : s3.size ≤ (pkt' ∪ frame).keys.card + nonFleet owned resSet m + fleetCap resSet m + 1 := by
            change s3.heap.keys.card ≤ _
            rw [hs3h, show s2b.heap = owned ∪ (pkt' ∪ frame) from hs2h_own, Finmap.keys_union, Finset.card_union_of_disjoint]
            · have := hrep.owned_card_le; omega
            · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdisOPF' a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
          have hrun := Routine.branch_runs (Q := polyPlace S) hbr (Routine.skip_runs s3)
          refine ⟨s3, owned, m, 1, hrun.mono le_rfl (by omega), hs3h.trans hs2h_own, hdisOPF',
            by simpa [db1, BucketMemory.place, hcan] using hrep, rfl, NonFleetKept.refl .., le_rfl,
            by simp [pC, BucketMemory.place, shadowDB, hcan]; omega, hs3_2, hs3_4, hs3_hi513⟩
        | some u =>
          have hbr : (Comparison.equal (hi S 1) (hi S 4)).target s3 = some false := by
            simp [Comparison.target, hs3_1, Registry.Native.Lane.get, hcan, Registry.Native.page,
              Incidence.Native.ownerWord, hs3_4]
          have huLive : Incidence.Ref.head u ∈ c.nodes.live := hrep.reg.room .canonical i u hcan
          have hs3_1u : s3.reg (hi S 1) = .ptr (c.nodes.address (.head u)) := by
            simpa [Registry.Native.Lane.get, hcan, Registry.Native.page, Incidence.Native.ownerWord] using hs3_1
          obtain ⟨s4, owned1, m1, wPl, runPl, hs4h, hdis1, hrep1, hnf1, hkept1, hcap1, hcred1, hs4keep⟩ :=
            safe_polyPlace_runs S s3 (hs3h.trans hs2h_own) hdisOPF' hrep hval (hfresh i (.head _))
              (hlive i (.head _)) huLive hs3_0 hs3_1u
          have hrun := Routine.branch_runs (P := Routine.skip (R S) 12) hbr runPl
          have hs3Sz : s3.size ≤ (pkt' ∪ frame).keys.card + nonFleet owned resSet m + fleetCap resSet m1 + 1 := by
            change s3.heap.keys.card ≤ _
            rw [hs3h, show s2b.heap = owned ∪ (pkt' ∪ frame) from hs2h_own, Finmap.keys_union, Finset.card_union_of_disjoint]
            · have := hrep.owned_card_le; omega
            · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdisOPF' a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
          have hposP : 1 ≤ pC.time := by
            simp [pC, BucketMemory.place, shadowDB, hcan]
          refine ⟨s4, owned1, m1, wPl + 1, hrun.mono le_rfl (by omega), hs4h, hdis1,
            by simpa [db1, hcan] using hrep1, hnf1, hkept1, hcap1, ?_,
            (hs4keep 2 (by decide)).trans hs3_2, (hs4keep 4 (by decide)).trans hs3_4,
            fun k hk => (hs4keep k (by omega)).trans (hs3_hi513 k hk)⟩
          have hpEq : pC = BucketMemory.place (costHeap D) point (shadowDB db) i (some u) := by
            simp [pC, hcan]
          rw [hpEq] at hposP ⊢
          nlinarith only [hcred1, hposP]
      obtain ⟨s4, owned1, m1, wPlace, runBr, hs4h, hdis1, hrep1, hnf1, hkept1, hcap1, hcred1, hs4_2, hs4_4, hs4_513⟩ := hbranch
      let s5 := s4.put (hi S 14) (if nxtW = .nil then .scalar 1 else .nil)
      have hev5 : (setNeNilR S (hi S 2) (hi S 4) (hi S 14)).exec s4 = some s5 := by
        simpa [hs4_2, s5] using setNeNilR_exec S s4 (hi S 2) (hi S 4) (hi S 14) hs4_4
      have step5 := ((setNeNilR S (hi S 2) (hi S 4) (hi S 14)).sound (hi S 15) hev5).1
      have hcost5 : (setNeNilR S (hi S 2) (hi S 4) (hi S 14)).cost ≤ 4 := by simp [setNeNilR, assign, Script.cost]
      have hbody := Routine.seq_runs (hi S 15) step1
        (Routine.seq_runs (hi S 15) stepFree
          (Routine.seq_runs (hi S 15) step3
            (Routine.seq_runs (hi S 15) runBr step5)))
      have hplaceOk := BucketMemory.place_ok hp.toVerticalHeap point db hval i (hfresh i (.head _))
        (db.links.canonical.owner i)
      have hfresh' : ∀ j ∈ is', db1.links.actual.owner j = none := by
        intro j hj
        have hne : j ≠ i := fun eq => hiNotIs (eq ▸ hj)
        change (BucketMemory.place hp.toVerticalHeap point db i _).ret.links.actual.owner j = none
        rw [hplaceOk.2.2.1, Function.update_of_ne hne]
        exact hfresh j (.tail _ hj)
      have hpktDisO1 : pkt'.Disjoint owned1 := fun a h1a h2a => hdis1 a h2a (Finmap.mem_union.mpr (.inl h1a))
      have hdisOF1 : owned1.Disjoint frame := fun a h1a h2a => hdis1 a h1a (Finmap.mem_union.mpr (.inr h2a))
      have hs5h : s5.heap = pkt' ∪ (owned1 ∪ frame) := by
        change s4.heap = _
        rw [hs4h]
        apply Finmap.ext_lookup
        intro a
        by_cases hp : a ∈ pkt'
        · have hno : a ∉ owned1 := fun h => hpktDisO1 a hp h
          rw [Finmap.lookup_union_right hno, Finmap.lookup_union_left hp, Finmap.lookup_union_left hp]
        · by_cases ho : a ∈ owned1
          · rw [Finmap.lookup_union_left ho, Finmap.lookup_union_right hp, Finmap.lookup_union_left ho]
          · rw [Finmap.lookup_union_right ho, Finmap.lookup_union_right hp, Finmap.lookup_union_right hp,
              Finmap.lookup_union_right ho]
      have hs5_2 : s5.reg (hi S 2) = nxtW := by
        simp [s5, Store.put, Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 14)), hs4_2]
      have hs5_4 : s5.reg (hi S 4) = .nil := by
        simp [s5, Store.put, Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 14)), hs4_4]
      have hs5_14 : s5.reg (hi S 14) = (if s5.reg (hi S 2) = .nil then .scalar 1 else .nil) := by
        rw [hs5_2]; exact Function.update_self ..
      obtain ⟨t, owned', m', wRest, runRest, hth, hdis', hrep', hnf', hkept', hcap', hcred', htkeep⟩ :=
        ih s5 is' hs5h hpktDisO1 hpktDisF' hdisOF1 hpktKeys' hnd' hrep1 hplaceOk.1 hxs' hisNd' hfresh'
          (fun j hj => hlive j (.tail _ hj)) (hs5_2.symm ▸ pktChain_erase hpktTail hxNot) hs5_4 hs5_14
      have htot := Routine.while_step hgo hbody runRest
      have hpktCard : pktRows.keys.card = (x :: xs').length := by
        rw [hpktKeys, List.toFinset_card_of_nodup hxsNd, List.length_map]
      have hpktCard' : pkt'.keys.card = xs'.length := by
        rw [hpktKeys', List.toFinset_card_of_nodup hnd', List.length_map]
      have hpfCard' : (pkt' ∪ frame).keys.card = frame.keys.card + xs'.length := by
        rw [Finmap.keys_union, Finset.card_union_of_disjoint, hpktCard', Nat.add_comm]
        rw [Finset.disjoint_left]; intro a h1a h2a; exact hpktDisF' a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
      have hsSz : s.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + (x :: xs').length := by
        change s.heap.keys.card ≤ _
        rw [hheap, Finmap.keys_union, Finset.card_union_of_disjoint, Finmap.keys_union, Finset.card_union_of_disjoint,
          hpktCard]
        · have := hrep.owned_card_le; omega
        · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdisOF a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
        · rw [Finset.disjoint_left]; intro a h1a h2a
          rw [Finmap.keys_union, Finset.mem_union] at h2a
          rcases h2a with h2o | h2f
          · exact hpktDisO a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2o)
          · exact hpktDisF a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2f)
      have hs2Sz : s2.size ≤ s.size := by
        change (s.heap.erase x.address).keys.card ≤ s.heap.keys.card
        rw [Finmap.keys_erase]; exact Finset.card_erase_le
      have hs4Sz : s4.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m1 + xs'.length := by
        change s4.heap.keys.card ≤ _
        rw [hs4h, Finmap.keys_union, Finset.card_union_of_disjoint, hpfCard']
        · have := hrep1.owned_card_le; omega
        · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdis1 a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
      have hshDb1 : shadowDB db1 = pC.ret := by
        cases hcan : db.links.canonical.owner i with
        | none => simp [db1, pC, BucketMemory.place, shadowDB, hcan]
        | some u =>
          simp only [db1, pC, BucketMemory.place, shadowDB, hcan]
          congr 1; funext v
          by_cases hvu : v = u
          · subst hvu
            simpa using shadowStore_put hp.toVerticalHeap (db.heaps v) (hval.2.1 v).1 (point i)
          · simp [hvu]
      have hzC_eq : (BucketMemory.replenish (costHeap D) point (shadowDB db) (i :: is')).time =
          pC.time + (BucketMemory.replenish (costHeap D) point (shadowDB db1) is').time + 2 := by
        change pC.time + (BucketMemory.replenish (costHeap D) point pC.ret is').time + 2 = _
        rw [hshDb1]
      refine ⟨t, owned', m', _,
        htot.mono le_rfl (by
          have h1s : s1.size = s.size := rfl
          have h3s : s3.size = s2.size := congrArg (fun h : Rows 12 => h.keys.card) hs3h
          have h5s : s5.size = s4.size := rfl
          simp only [List.length_cons] at hsSz ⊢
          omega),
        hth, hdis', hrep', hnf'.trans hnf1, hkept1.trans hkept', hcap1.trans hcap', ?_, ?_⟩
      · rw [hzC_eq]
        have hposP : 1 ≤ pC.time := by
          cases hcan : db.links.canonical.owner i <;> simp [pC, BucketMemory.place, shadowDB, hcan]
        have hstepC : (S.rate + 185) * pC.time + 30 ≤ (S.rate + 250) * pC.time + (S.rate + 250) * 2 := by nlinarith
        rw [Nat.mul_add, Nat.mul_add]
        omega
      · intro k hk
        refine (htkeep k hk).trans ?_
        have hk14 : k ≠ 14 := by intro eq; subst eq; omega
        simp [s5, Store.put, Function.update_of_ne (hi_ne hk14), hs4_513 k hk]

theorem safe_polyReplenish_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e page point owned frame pktRows resSet m db}
    (xs : List Registry.Native.Entry) (is : List ℕ)
    (hheap : s.heap = pktRows ∪ (owned ∪ frame))
    (hpktDisO : pktRows.Disjoint owned) (hpktDisF : pktRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hpktKeys : pktRows.keys = (xs.map Registry.Native.Entry.address).toFinset)
    (hxsNd : (xs.map Registry.Native.Entry.address).Nodup)
    (hrep : SafeBuckets S c e page point owned resSet m db)
    (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (hxs : xs.map Registry.Native.Entry.site = is.map Incidence.Ref.line)
    (hisNd : is.Nodup)
    (hfresh : ∀ i ∈ is, db.links.actual.owner i = none)
    (hlive : ∀ i ∈ is, Incidence.Ref.line i ∈ c.nodes.live)
    (hpktCh : PktChain pktRows c (s.reg (hi S 2)) xs) :
    let z := BucketMemory.replenish hp.toVerticalHeap point db is
    let zC := BucketMemory.replenish (costHeap D) point (shadowDB db) is
    ∃ t owned' m' work,
      (polyReplenish S).Runs s t work
        (frame.keys.card + nonFleet owned resSet m + fleetCap resSet m' + xs.length + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      SafeBuckets S c e page point owned' resSet m' z.ret ∧
      nonFleet owned' resSet m' = nonFleet owned resSet m ∧
      NonFleetKept c resSet m m' owned owned' ∧
      fleetCap resSet m ≤ fleetCap resSet m' ∧
      work + fleetCredit resSet m' ≤ fleetCredit resSet m + (S.rate + 260) * zC.time ∧
      (∀ k : Fin 16, 5 ≤ k.val ∧ k.val ≤ 13 → t.reg (hi S k) = s.reg (hi S k)) := by
  let s1 := (s.put (hi S 4) .nil).put (hi S 14) (if s.reg (hi S 2) = .nil then .scalar 1 else .nil)
  have hev1 : (repInit S).exec s = some s1 := by
    have h4 : (s.put (hi S 4) .nil).reg (hi S 4) = .nil := Function.update_self ..
    have h2 : (s.put (hi S 4) .nil).reg (hi S 2) = s.reg (hi S 2) :=
      Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 4)) ..
    simp only [repInit, Script.exec, Atom.exec, Assignment.eval, Option.bind_some,
      setNeNilR_exec S (s.put (hi S 4) .nil) (hi S 2) (hi S 4) (hi S 14) h4, h2, s1]
  have step1 := ((repInit S).sound (hi S 15) hev1).1
  have hcost1 : (repInit S).cost ≤ 6 := by simp [repInit, setNeNilR, assign, Script.cost]
  have hs1_2 : s1.reg (hi S 2) = s.reg (hi S 2) := by
    simp [s1, Store.put, Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 14)),
      Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 4))]
  have hs1_4 : s1.reg (hi S 4) = .nil := by
    simp [s1, Store.put, Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 14))]
  have hs1_14 : s1.reg (hi S 14) = (if s1.reg (hi S 2) = .nil then .scalar 1 else .nil) := by
    rw [hs1_2]; exact Function.update_self ..
  obtain ⟨t, owned', m', wLoop, runLoop, hth, hdis', hrep', hnf', hkept', hcap', hcred', htkeep⟩ :=
    safe_repLoop_runs S s1 xs is hheap hpktDisO hpktDisF hdisOF hpktKeys hxsNd hrep hval hxs hisNd hfresh
      hlive (hs1_2.symm ▸ hpktCh) hs1_4 hs1_14
  have hwhole := Routine.seq_runs (hi S 15) step1 runLoop
  have hsSz : s.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m' + xs.length + 1 := by
    change s.heap.keys.card ≤ _
    have hpktCard : pktRows.keys.card = xs.length := by
      rw [hpktKeys, List.toFinset_card_of_nodup hxsNd, List.length_map]
    rw [hheap, Finmap.keys_union, Finset.card_union_of_disjoint, Finmap.keys_union, Finset.card_union_of_disjoint, hpktCard]
    · have := hrep.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdisOF a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
    · rw [Finset.disjoint_left]; intro a h1a h2a
      rw [Finmap.keys_union, Finset.mem_union] at h2a
      rcases h2a with h2o | h2f
      · exact hpktDisO a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2o)
      · exact hpktDisF a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2f)
  have hposC : 1 ≤ (BucketMemory.replenish (costHeap D) point (shadowDB db) is).time := by
    cases is <;> simp [BucketMemory.replenish]
  refine ⟨t, owned', m', _, hwhole.mono le_rfl (by omega), hth, hdis', hrep', hnf', hkept', hcap', ?_, ?_⟩
  · have h10 : 10 ≤ 10 * (BucketMemory.replenish (costHeap D) point (shadowDB db) is).time := by omega
    nlinarith only [hcred', hcost1, h10]
  · intro k hk
    refine (htkeep k hk).trans ?_
    simp [s1, Store.put, Function.update_of_ne (hi_ne (show k ≠ 14 by intro eq; subst eq; omega)),
      Function.update_of_ne (hi_ne (show k ≠ 4 by intro eq; subst eq; omega))]

theorem safe_polyClean_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e page point owned frame resSet m db u}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hrep : SafeBuckets S c e page point owned resSet m db)
    (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (hhead : Incidence.Ref.head u ∈ c.nodes.live)
    (h1 : s.reg (hi S 1) = .ptr (c.nodes.address (.head u))) :
    let z := BucketMemory.clean hp.toVerticalHeap point db u
    let zC := BucketMemory.clean (costHeap D) point (shadowDB db) u
    ∃ t owned' m' work,
      (polyClean S).Runs s t work
        (frame.keys.card + nonFleet owned resSet m + max (fleetCap resSet m) (fleetCap resSet m') +
          db.links.actual.count u + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      SafeBuckets S c e page point owned' resSet m' z.ret ∧
      nonFleet owned' resSet m' = nonFleet owned resSet m ∧
      NonFleetKept c resSet m m' owned owned' ∧
      work + fleetCredit resSet m' ≤ fleetCredit resSet m + polyRate S * zC.time ∧
      (∀ k : Fin 16, 5 ≤ k.val ∧ k.val ≤ 13 → t.reg (hi S k) = s.reg (hi S k)) := by
  obtain ⟨s1, pktRows, owned1, m1, xs, wClr, runClr, hs1h, hpktDisO1, hpktDisF, hdisOF1,
      hpktKeys, hxsNd, horder, hpktCh, hrep1, hnf1, hkept1, hcap1, hcred1, hwClr, hs1keep⟩ :=
    safe_polyClear_runs S s hheap hdis hrep hval hhead h1
  have hclrOk := BucketMemory.clear_ok hp.toVerticalHeap point db hval u
  let old := BucketMemory.clear hp.toVerticalHeap db u
  have hfresh : ∀ i ∈ old.ret.2, old.ret.1.links.actual.owner i = none := by
    intro i hi
    have := hclrOk.2.2.2.2.2.1 i
    rw [this, ite_eq_left ((hclrOk.2.2.2.2.1 i).mp hi)]
  have hlive : ∀ i ∈ old.ret.2, Incidence.Ref.line i ∈ c.nodes.live := by
    intro i hi
    obtain ⟨b, rb, sb⟩ := hrep.reg.books .actual
    exact (sb u i ((rb.owns i u).mp ((hclrOk.2.2.2.2.1 i).mp hi))).2
  obtain ⟨t, owned', m', wRep, runRep, hth, hdis', hrep', hnf', hkept', hcap', hcred', htkeep⟩ :=
    safe_polyReplenish_runs S s1 xs old.ret.2 hs1h hpktDisO1 hpktDisF hdisOF1 hpktKeys hxsNd
      hrep1 hclrOk.1 horder hclrOk.2.2.1 hfresh hlive hpktCh
  have hxsLen : xs.length = db.links.actual.count u := by
    have h1' := congrArg List.length horder
    simp only [List.length_map] at h1'
    exact h1'.trans hclrOk.2.2.2.1
  have hshOld : shadowDB old.ret.1 = (BucketMemory.clear (costHeap D) (shadowDB db) u).ret.1 := by
    simp only [old, BucketMemory.clear, shadowDB]
    congr 1; funext v
    by_cases hvu : v = u
    · subst hvu; simpa using shadowStore_empty hp.toVerticalHeap
    · simp [hvu]
  have hold2Eq : old.ret.2 = (BucketMemory.clear (costHeap D) (shadowDB db) u).ret.2 := rfl
  have hzC_eq : (BucketMemory.clean (costHeap D) point (shadowDB db) u).time =
      (BucketMemory.clear (costHeap D) (shadowDB db) u).time +
      (BucketMemory.replenish (costHeap D) point (shadowDB old.ret.1) old.ret.2).time + 1 := by
    simp only [BucketMemory.clean, hshOld, hold2Eq]
  have hwhole := Routine.seq_runs (hi S 15) runClr runRep
  refine ⟨t, owned', m', _,
    hwhole.mono le_rfl (by rw [hnf1, hxsLen]; omega),
    hth, hdis', hrep', hnf'.trans hnf1, hkept1.trans hkept', ?_,
    fun k hk => (htkeep k hk).trans (hs1keep k (.inr hk))⟩
  rw [hzC_eq]
  have hR1 : S.clearC * (S.spaceC + 1) + 300 ≤ polyRate S := by dsimp [polyRate]; omega
  have hR2 : S.rate + 260 ≤ polyRate S := by dsimp [polyRate]; omega
  have hR3 : 1 ≤ polyRate S := by dsimp [polyRate]; omega
  have hm1 := Nat.mul_le_mul_right (BucketMemory.clear (costHeap D) (shadowDB db) u).time hR1
  have hm2 := Nat.mul_le_mul_right (BucketMemory.replenish (costHeap D) point (shadowDB old.ret.1) old.ret.2).time hR2
  rw [Nat.mul_add, Nat.mul_add]
  dsimp only [old] at hcred' hm2 ⊢
  omega

theorem safe_polyRepair_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e page point owned frame resSet m db u}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hrep : SafeBuckets S c e page point owned resSet m db)
    (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (hhead : Incidence.Ref.head u ∈ c.nodes.live)
    (h1 : s.reg (hi S 1) = .ptr (c.nodes.address (.head u))) :
    let z := BucketMemory.repair hp.toVerticalHeap point db u
    let zC := BucketMemory.repair (costHeap D) point (shadowDB db) u
    ∃ t owned' m' work,
      (polyRepair S).Runs s t work
        (frame.keys.card + nonFleet owned resSet m + max (fleetCap resSet m) (fleetCap resSet m') +
          db.links.actual.count u + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      SafeBuckets S c e page point owned' resSet m' z.ret ∧
      nonFleet owned' resSet m' = nonFleet owned resSet m ∧
      NonFleetKept c resSet m m' owned owned' ∧
      work + fleetCredit resSet m' ≤ fleetCredit resSet m + polyRate S * zC.time ∧
      (∀ k : Fin 16, 5 ≤ k.val ∧ k.val ≤ 13 → t.reg (hi S k) = s.reg (hi S k)) := by
  obtain ⟨s1, hev1, hs1h, hcmp, hs1keep⟩ := readDirty12_exec S s hheap hrep.reg hhead h1
  have step1 := ((readDirty12 S).sound (hi S 15) hev1).1
  have hcost1 : (readDirty12 S).cost ≤ 12 := by simp [readDirty12, ops, Script.cost]
  have hsSz : s.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m := by
    change s.heap.keys.card ≤ _
    rw [hheap, Finmap.keys_union, Finset.card_union_of_disjoint]
    · have := hrep.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdis a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
  have hs1Sz : s1.size = s.size := congrArg (fun h : Rows 12 => h.keys.card) hs1h
  by_cases hdirty : db.links.dirty u
  · have hbr : (Comparison.less (hi S 15) (hi S 14)).target s1 = some true := by
      simpa [hdirty] using hcmp
    have hs1_1 : s1.reg (hi S 1) = .ptr (c.nodes.address (.head u)) :=
      (hs1keep (hi S 1) (hi_ne (by decide)) (hi_ne (by decide))).trans h1
    obtain ⟨t, owned', m', wCln, runCln, hth, hdis', hrep', hnf', hkept', hcred', htkeep⟩ :=
      safe_polyClean_runs S s1 (hs1h.trans hheap) hdis hrep hval hhead hs1_1
    have hwhole := Routine.seq_runs (hi S 15) step1 (Routine.branch_runs (Q := Routine.skip (R S) 12) hbr runCln)
    have hzC : (BucketMemory.repair (costHeap D) point (shadowDB db) u).time =
        (BucketMemory.clean (costHeap D) point (shadowDB db) u).time + 3 := by
      simp [BucketMemory.repair, shadowDB, hdirty]
    refine ⟨t, owned', m', _, hwhole.mono le_rfl (by omega), hth, hdis',
      by simpa [BucketMemory.repair, hdirty] using hrep', hnf', hkept', ?_, ?_⟩
    · rw [hzC, Nat.mul_add]
      have h1000 : 1000 ≤ polyRate S := by dsimp [polyRate]; omega
      omega
    · intro k hk
      refine (htkeep k hk).trans ?_
      exact hs1keep (hi S k) (hi_ne (by intro eq; subst eq; omega)) (hi_ne (by intro eq; subst eq; omega))
  · have hbr : (Comparison.less (hi S 15) (hi S 14)).target s1 = some false := by
      simpa [hdirty] using hcmp
    have hwhole := Routine.seq_runs (hi S 15) step1 (Routine.branch_runs (P := polyClean S) hbr (Routine.skip_runs s1))
    have hzC : (BucketMemory.repair (costHeap D) point (shadowDB db) u).time = 3 := by
      simp [BucketMemory.repair, shadowDB, hdirty]
    refine ⟨s1, owned, m, _, hwhole.mono le_rfl (by omega), hs1h.trans hheap, hdis,
      by simpa [BucketMemory.repair, hdirty] using hrep, rfl, NonFleetKept.refl .., ?_, ?_⟩
    · rw [hzC]; have h1000 : 1000 ≤ polyRate S := by dsimp [polyRate]; omega
      omega
    · intro k hk
      exact hs1keep (hi S k) (hi_ne (by intro eq; subst eq; omega)) (hi_ne (by intro eq; subst eq; omega))

end DCH.Unified.Bootstrap.PolyFleet
