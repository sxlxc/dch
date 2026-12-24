module

public import DCH.Unified.Bootstrap.Functor.SplitPackets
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


theorem safe_polyNavSplit_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m uLeftHi uRightLo uFb}
    {ev : RecordKeys.Event} {fb : RecordKeys.Row}
    (s : Store (NavRegs S) 12) (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hn : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hval : BucketMemory.Valid hp.toVerticalHeap point m.db)
    (hevOld : ev.old ∈ rootNodes m.tree.root)
    (hevSib : ev.sibling ∈ rootNodes m.tree.root)
    (hevPar : ev.parent ∈ rootNodes m.tree.root)
    (vbnd : ∀ i ∈ lineSet,
      (∀ q ∈ (m.bounds i).1.origin, q.Valid tag) ∧ (∀ q ∈ (m.bounds i).2.origin, q.Valid tag))
    (vLHi : ∀ q ∈ ev.leftHigh.origin, q.Valid tag) (vRLo : ∀ q ∈ ev.rightLow.origin, q.Valid tag)
    (hLHi : KeyOwned12 tickets owned uLeftHi ev.leftHigh)
    (hRLo : KeyOwned12 tickets owned uRightLo ev.rightLow)
    (hLHiOut : uLeftHi ∉ c.areaAll) (hRLoOut : uRightLo ∉ c.areaAll)
    (hLHiNF : uLeftHi ∉ fleetKeys resSet slot) (hRLoNF : uRightLo ∉ fleetKeys resSet slot)
    (hfbV : fb.Valid tag) (hfb : PointAt12 frame uFb fb)
    (r11 : s.reg (nR S 11) = .ptr (c.nodes.address (.head ev.old)))
    (r12 : s.reg (nR S 12) = .ptr (c.nodes.address (.head ev.sibling)))
    (r13 : s.reg (nR S 13) = .ptr (c.nodes.address (.head ev.parent)))
    (r14 : s.reg (nR S 14) = .ptr uLeftHi)
    (r15 : s.reg (nR S 15) = .ptr uRightLo)
    (r18 : s.reg (nR S 18) = .ptr uFb)
    (r19 : s.reg (nR S 19) = .nil) :
    let z := RecordKeys.split hp.toVerticalHeap point m.bounds m.db ev
    let zC := RecordKeys.split (costHeap D) point m.bounds (shadowDB m.db) ev
    ∃ t owned' slot' work,
      (polyNavSplit S).Runs s t work
        (frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot + lineSet.card + 2) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
        resSet lineSet slot' rootW nodeArW lineArW nodeOrder lineOrder { m with db := z.ret.data } ∧
      nonFleet owned' resSet slot' = nonFleet owned resSet slot ∧
      NonFleetKept c resSet slot slot' owned owned' ∧
      fleetCap resSet slot' ≤ fleetCap resSet slot ∧
      work + fleetCredit resSet slot' ≤
        fleetCredit resSet slot + polyNavRate S * zC.time ∧
      (∀ k : Fin 20, k = 16 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  have holdLive : Incidence.Ref.head ev.old ∈ c.nodes.live := (hn.liveHeads ev.old).mpr hevOld
  let s1 := s.put (embRegN S 0) (.ptr (c.nodes.address (.head ev.old)))
  have hev1 : (assign (.copy (nR S 11) (embRegN S 0)) : Script (NavRegs S) 12).exec s = some s1 := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, r11, s1]
  have step1 := ((assign (.copy (nR S 11) (embRegN S 0)) : Script (NavRegs S) 12).sound (nR S 17) hev1).1
  obtain ⟨book, hrepB, hscopeB⟩ := hn.bkt.reg.books .canonical
  obtain ⟨tEnum, pktRows, xs, runEnum, htEnumH, hpktDisO, hpktDisF, hpktKeys, hxsNd, horder, htEnum4, _, _, hlistAt⟩ :=
    regEnum12_runs .canonical (RegisterMap.gather (embRegN S) s1) hheap hdis hn.bkt.reg hn.bkt.regIn
      hn.bkt.closed6 hrepB hscopeB hn.bkt.lines holdLive (by simp [RegisterMap.gather, s1, Store.put])
  have runEnumL := RegisterMap.runs (regEnum12 .canonical) (embRegN S) s1.reg runEnum
  rw [RegisterMap.store_gather] at runEnumL
  let s2 := RegisterMap.store (embRegN S) s1.reg tEnum
  have hs2nR : ∀ k : Fin 20, s2.reg (nR S k) = s.reg (nR S k) := fun k => by
    have h1' : s2.reg (nR S k) = s1.reg (nR S k) :=
      RegisterMap.outside (embRegN S) s1.reg tEnum.reg (fun j => (nR_ne_embRegN S k j).symm)
    rw [h1']; simp [s1, Store.put, nR_ne_embRegN]
  have hs2_e4 : s2.reg (embRegN S 4) = Arena.front (xs.map Registry.Native.Entry.address) .nil :=
    (RegisterMap.inside (embRegN S) s1.reg tEnum.reg 4).trans htEnum4
  have hdescOk : ∀ x ∈ xs, (match xs.find? (fun y => y.address = x.address) with
      | some y => c.nodes.address y.site | none => 0) = c.nodes.address x.site := by
    intro x hx
    have hfd : xs.find? (fun y => y.address = x.address) = some x := by
      have aux : ∀ (ys : List Registry.Native.Entry), (ys.map Registry.Native.Entry.address).Nodup →
          ∀ y ∈ ys, ys.find? (fun z => z.address = y.address) = some y := by
        intro ys
        induction ys with
        | nil => intro _ _ h; cases h
        | cons z zs ih =>
          intro hndZ y hy
          obtain ⟨hzNot, hndZ'⟩ := List.nodup_cons.mp hndZ
          rcases List.mem_cons.mp hy with rfl | hyZ
          · simp
          · have hne : z.address ≠ y.address := fun eq => hzNot (eq ▸ List.mem_map_of_mem hyZ)
            simp [List.find?, hne, ih hndZ' y hyZ]
      exact aux xs hxsNd x hx
    rw [hfd]
  have hpktCh : PktChain pktRows c (Arena.front (xs.map Registry.Native.Entry.address) .nil) xs :=
    pktChain_of_listAt hpktKeys hxsNd hdescOk (by simpa [htEnumH, htEnum4] using hlistAt)
  have hbookEq : (Incidence.enumerate m.db.links.canonical ev.old).ret = book ev.old :=
    (Incidence.enumerate_ok hrepB ev.old).1
  have hisLive : ∀ i ∈ book ev.old, i ∈ lineSet := fun i hi =>
    (hn.liveLines i).mp (hscopeB ev.old i hi).2
  let frontW := Arena.front (xs.map Registry.Native.Entry.address) .nil
  let s3 := s2.put (nR S 5) frontW
  have hev3 : (assign (.copy (embRegN S 4) (nR S 5)) : Script (NavRegs S) 12).exec s2 = some s3 := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, hs2_e4, s3, frontW]
  have step3 := ((assign (.copy (embRegN S 4) (nR S 5)) : Script (NavRegs S) 12).sound (nR S 17) hev3).1
  have hs3_19 : s3.reg (nR S 19) = .nil := by
    simp [s3, Store.put, nR_ne (by decide : (19 : Fin 20) ≠ 5), hs2nR 19, r19]
  have step4 := setFlag_runs S (nR S 5) (nR S 19) (nR S 10) s3 hs3_19
  let s4 := s3.put (nR S 10) (if s3.reg (nR S 5) = .nil then .scalar 1 else .nil)
  have hs4keep : ∀ k : Fin 20, k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
      s4.reg (nR S k) = s.reg (nR S k) := fun k hk => by
    have h10 : k ≠ 10 := by rintro rfl; omega
    have h5 : k ≠ 5 := by rintro rfl; omega
    simp [s4, s3, Store.put, nR_ne h10, nR_ne h5, hs2nR k]
  have hs4_5 : s4.reg (nR S 5) = frontW := by
    simp [s4, s3, Store.put, nR_ne (by decide : (5 : Fin 20) ≠ 10)]
  obtain ⟨s5, owned5, wLoop, runLoop, hs5h, hdis5, hn5, hnf5, hkept5, hwLoop, hs5keep⟩ :=
    safe_splitPktLoop_runs S xs (book ev.old) s4 htEnumH hpktDisO hpktDisF hdis hpktKeys hxsNd horder hisLive
      hn hevOld hevSib hevPar vbnd vLHi vRLo hLHi hRLo hLHiOut hRLoOut hLHiNF hRLoNF hfbV hfb
      (hs4_5.symm ▸ hpktCh) (by rw [hs4_5]; simp [s4, s3, Store.put])
      ((hs4keep 11 (by omega)).trans r11) ((hs4keep 12 (by omega)).trans r12)
      ((hs4keep 13 (by omega)).trans r13) ((hs4keep 14 (by omega)).trans r14)
      ((hs4keep 15 (by omega)).trans r15) ((hs4keep 18 (by omega)).trans r18)
      ((hs4keep 19 (by omega)).trans r19)
  let links5 := (RecordKeys.setHomes m.bounds ev m.db.links (book ev.old)).ret.data
  have hlinks5Eq : links5 = (RecordKeys.splitHomes m.bounds ev m.db.links).ret.data := by
    simp [links5, RecordKeys.splitHomes, hbookEq]
  have hval5 : BucketMemory.Valid hp.toVerticalHeap point { m.db with links := links5 } := by
    have auxV : ∀ (st : Registry.State) (js : List ℕ),
        BucketMemory.Valid hp.toVerticalHeap point { m.db with links := st } →
        BucketMemory.Valid hp.toVerticalHeap point { m.db with links := (RecordKeys.setHomes m.bounds ev st js).ret.data } := by
      intro st js
      induction js generalizing st with
      | nil => intro h; exact h
      | cons j js' ih =>
        intro hv
        simp only [RecordKeys.setHomes]
        exact ih _ (BucketMemory.editHome_ok hp.toVerticalHeap point { m.db with links := st } hv j
          (some (ev.dest (m.bounds j).1 (m.bounds j).2).ret)).1
    exact auxV m.db.links (book ev.old) hval
  let s5a := s5.put (embFl S (hi S 1)) (.ptr (c.nodes.address (.head ev.old)))
  have hev6a : (assign (.copy (nR S 11) (embFl S (hi S 1))) : Script (NavRegs S) 12).exec s5 = some s5a := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, hs5keep 11 (by omega), hs4keep 11 (by omega), r11, s5a]
  have step6a := ((assign (.copy (nR S 11) (embFl S (hi S 1))) : Script (NavRegs S) 12).sound (nR S 17) hev6a).1
  obtain ⟨tCl, owned', slot', wCl, runCl, htClH, hdis', hbkt', hnf', hkeptCl, hcredCl, _⟩ :=
    safe_polyClean_runs S (RegisterMap.gather (embFl S) s5a) hs5h hdis5 hn5.bkt hval5 holdLive
      (by simp [RegisterMap.gather, s5a, Store.put])
  have runClL := RegisterMap.runs (polyClean S) (embFl S) s5a.reg runCl
  rw [RegisterMap.store_gather] at runClL
  let t := RegisterMap.store (embFl S) s5a.reg tCl
  have hfresh' : ∀ v, v ∉ rootNodes m.tree.root →
      (BucketMemory.clean hp.toVerticalHeap point { m.db with links := links5 } ev.old).ret.heaps v =
        SecondaryStore.empty hp.toVerticalHeap := by
    intro v hv
    have auxRep : ∀ (db0 : BucketMemory.State V) (js : List ℕ),
        (∀ w, w ∉ rootNodes m.tree.root → db0.heaps w = SecondaryStore.empty hp.toVerticalHeap) →
        (∀ j ∈ js, ∀ w, db0.links.canonical.owner j = some w → Incidence.Ref.head w ∈ c.nodes.live) →
        (BucketMemory.replenish hp.toVerticalHeap point db0 js).ret.heaps v = SecondaryStore.empty hp.toVerticalHeap := by
      intro db0 js
      induction js generalizing db0 with
      | nil => intro hf _; exact hf v hv
      | cons j js' ih =>
        intro hf hcan
        simp only [BucketMemory.replenish]
        have hcanEq : (BucketMemory.place hp.toVerticalHeap point db0 j (db0.links.canonical.owner j)).ret.links.canonical =
            db0.links.canonical := by cases db0.links.canonical.owner j <;> rfl
        refine ih _ (fun w hw => ?_) (fun a ha b hb => hcan a (.tail _ ha) b (hcanEq ▸ hb))
        cases hc0 : db0.links.canonical.owner j with
        | none => exact hf w hw
        | some u0 =>
          simp only [BucketMemory.place]
          have hne : w ≠ u0 := fun eq => hw (eq ▸ (hn.liveHeads u0).mp (hcan j (.head _) u0 hc0))
          rw [Function.update_of_ne hne]; exact hf w hw
    have hremCan : ∀ (st : Registry.State) (js : List ℕ),
        (BucketMemory.removeLinks st js).ret.canonical = st.canonical := fun st js => by
      induction js generalizing st with
      | nil => rfl
      | cons j js' ih => exact (ih _).trans (by simp [Registry.edit])
    have hclrFr : ∀ w, w ∉ rootNodes m.tree.root →
        (BucketMemory.clear hp.toVerticalHeap { m.db with links := links5 } ev.old).ret.1.heaps w =
          SecondaryStore.empty hp.toVerticalHeap := by
      intro w hw; simp only [BucketMemory.clear]
      by_cases hwu : w = ev.old
      · subst hwu; simp
      · rw [Function.update_of_ne hwu]; exact hn.freshEmpty w hw
    simp only [BucketMemory.clean]
    refine auxRep _ _ hclrFr (fun j _ w hw => hn5.bkt.reg.room .canonical j w ?_)
    simp only [BucketMemory.clear, hremCan] at hw; exact hw
  have hn' := hn5.after_fleet hbkt' hkeptCl hfresh'
  have hcapLe : fleetCap resSet slot' ≤ fleetCap resSet slot :=
    fleetCap_clean_le hn5.bkt.toBucketRep hbkt'.toBucketRep hval5 (rootNodes m.tree.root).toFinset hn.resEq
      (fun v hv => (hn.liveHeads v).mpr (List.mem_toFinset.mp hv)) (List.mem_toFinset.mpr hevOld)
  have hwhole := Routine.seq_runs (nR S 17) step1
    (Routine.seq_runs (nR S 17) runEnumL
      (Routine.seq_runs (nR S 17) step3
        (Routine.seq_runs (nR S 17) step4
          (Routine.seq_runs (nR S 17) runLoop
            (Routine.seq_runs (nR S 17) step6a runClL)))))
  have hxsLen : xs.length = (book ev.old).length := by
    have := congrArg List.length horder; simpa using this
  have hbookLenLe : (book ev.old).length ≤ lineSet.card := by
    rw [← hrepB.size ev.old]; exact canonical_count_le_lines hn.forget ev.old
  have hactLenLe : links5.actual.count ev.old ≤ lineSet.card :=
    actual_count_le_lines hn5.forget hval5 ev.old
  have hs0Sz : s.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot := by
    change s.heap.keys.card ≤ _
    rw [hheap, union_card_of_disjoint hdis]; have := hn.bkt.owned_card_le; omega
  have hs5Sz : s5.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot := by
    change s5.heap.keys.card ≤ _
    rw [hs5h, union_card_of_disjoint hdis5]; have := hn5.bkt.owned_card_le; omega
  have hsplitC : (RecordKeys.split (costHeap D) point m.bounds (shadowDB m.db) ev).time =
      (Incidence.enumerate m.db.links.canonical ev.old).time +
      (RecordKeys.setHomes m.bounds ev m.db.links (book ev.old)).time +
      (2 * (book ev.old).length + 2) +
      (BucketMemory.clean (costHeap D) point (shadowDB { m.db with links := links5 }) ev.old).time + 1 := by
    simp only [RecordKeys.split, RecordKeys.splitHomes, shadowDB, hbookEq, links5]
  have hsz1 : s1.size = s.size := rfl
  have hsz1g : (RegisterMap.gather (embRegN S) s1).size = s.size := rfl
  have hsz2 : s2.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot + xs.length := by
    change tEnum.heap.keys.card ≤ _
    have hpDisOF : pktRows.Disjoint (owned ∪ frame) := fun a h1 h2 =>
      (Finmap.mem_union.mp h2).elim (hpktDisO a h1) (hpktDisF a h1)
    rw [htEnumH, union_card_of_disjoint hpDisOF, union_card_of_disjoint hdis, hpktKeys,
      List.toFinset_card_of_nodup hxsNd, List.length_map]
    have := hn.bkt.owned_card_le; omega
  have hsz3 : s3.size = s2.size := rfl
  have hsz5a : s5a.size = s5.size := rfl
  have hsz5ag : (RegisterMap.gather (embFl S) s5a).size = s5.size := rfl
  have hcost1 : (assign (.copy (nR S 11) (embRegN S 0)) : Script (NavRegs S) 12).cost ≤ 2 := by simp [assign, Script.cost]
  have hcost3 : (assign (.copy (embRegN S 4) (nR S 5)) : Script (NavRegs S) 12).cost ≤ 2 := by simp [assign, Script.cost]
  have hcost6a : (assign (.copy (nR S 11) (embFl S (hi S 1))) : Script (NavRegs S) 12).cost ≤ 2 := by simp [assign, Script.cost]
  have hresEq : ({ m with db := (RecordKeys.split hp.toVerticalHeap point m.bounds m.db ev).ret.data } : RecordKeys.Mutable V) =
      { m with db := (BucketMemory.clean hp.toVerticalHeap point { m.db with links := links5 } ev.old).ret } := by
    simp only [RecordKeys.split, ← hlinks5Eq]
  refine ⟨t, owned', slot', _,
    hwhole.mono le_rfl (by dsimp only [links5] at hactLenLe ⊢; omega),
    htClH, hdis', by rw [hresEq]; exact hn',
    hnf'.trans hnf5, hkept5.trans hkeptCl, hcapLe, ?_, fun k hk => by
      have h1' : t.reg (nR S k) = s5a.reg (nR S k) :=
        RegisterMap.outside (embFl S) s5a.reg tCl.reg (fun j => (nR_ne_embFl S k j).symm)
      rw [h1']; simp only [s5a, Store.put, Function.update_of_ne (nR_ne_embFl S k _)]
      exact (hs5keep k (by rcases hk with rfl|rfl|rfl <;> omega)).trans
        (hs4keep k (by rcases hk with rfl|rfl|rfl <;> omega))⟩
  rw [hsplitC]
  have hR1 : 2 * cmpClock12 + 300 ≤ polyNavRate S := by dsimp [polyNavRate]; omega
  have hR2 : polyRate S ≤ polyNavRate S := by dsimp [polyNavRate]; omega
  have hR3 : 100 ≤ polyNavRate S := by dsimp [polyNavRate, polyRate]; omega
  have hm1 := Nat.mul_le_mul_right (RecordKeys.setHomes m.bounds ev m.db.links (book ev.old)).time hR1
  have hm2 := Nat.mul_le_mul_right
    (BucketMemory.clean (costHeap D) point (shadowDB { m.db with links := links5 }) ev.old).time hR2
  have hm3 := Nat.mul_le_mul_right (2 * (book ev.old).length) hR3
  have hm4 : 17 * (book ev.old).length + 70 ≤ polyNavRate S * (2 * (book ev.old).length) + polyNavRate S * 2 := by omega
  simp only [Nat.mul_add, Nat.mul_one]
  dsimp only [links5] at hcredCl hm2 ⊢
  omega

end DCH.Unified.Bootstrap.PolyNavSplit
