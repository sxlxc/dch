module

public import DCH.Unified.Bootstrap.Functor.NavFields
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


theorem safe_splitPktLoop_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned pktRows frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m uLeftHi uRightLo uFb}
    {ev : RecordKeys.Event} {fb : RecordKeys.Row}
    (xs : List Registry.Native.Entry) (is : List ℕ)
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = pktRows ∪ (owned ∪ frame))
    (hpktDisO : pktRows.Disjoint owned) (hpktDisF : pktRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hpktKeys : pktRows.keys = (xs.map Registry.Native.Entry.address).toFinset)
    (hxsNd : (xs.map Registry.Native.Entry.address).Nodup)
    (hxs : xs.map Registry.Native.Entry.site = is.map Incidence.Ref.line)
    (hisLive : ∀ i ∈ is, i ∈ lineSet)
    (hn : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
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
    (hpktCh : PktChain pktRows c (s.reg (nR S 5)) xs)
    (r10 : s.reg (nR S 10) = if s.reg (nR S 5) = .nil then .scalar 1 else .nil)
    (r11 : s.reg (nR S 11) = .ptr (c.nodes.address (.head ev.old)))
    (r12 : s.reg (nR S 12) = .ptr (c.nodes.address (.head ev.sibling)))
    (r13 : s.reg (nR S 13) = .ptr (c.nodes.address (.head ev.parent)))
    (r14 : s.reg (nR S 14) = .ptr uLeftHi)
    (r15 : s.reg (nR S 15) = .ptr uRightLo)
    (r18 : s.reg (nR S 18) = .ptr uFb)
    (r19 : s.reg (nR S 19) = .nil) :
    let out := RecordKeys.setHomes m.bounds ev m.db.links is
    ∃ t owned' work,
      (Routine.repeatWhile (.equal (nR S 10) (nR S 19)) (nR S 17) (splitPktBody S)).Runs s t work
        (frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot + xs.length + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
        resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder
        { m with db := { m.db with links := out.ret.data } } ∧
      nonFleet owned' resSet slot = nonFleet owned resSet slot ∧
      NonFleetKept c resSet slot slot owned owned' ∧
      work ≤ (2 * cmpClock12 + 300) * out.time + 2 ∧
      (∀ k : Fin 20, k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
        t.reg (nR S k) = s.reg (nR S k)) := by
  induction xs generalizing s pktRows owned m is with
  | nil =>
    cases is with
    | cons _ _ => simp at hxs
    | nil =>
      have h5 : s.reg (nR S 5) = .nil := hpktCh
      have hstop : (Comparison.equal (nR S 10) (nR S 19)).target s = some false := by
        simp [Comparison.target, r10, h5, r19]
      have hpktE : pktRows = ∅ := finmap_eq_empty_of_keys (by rw [hpktKeys]; simp)
      have hsz : s.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot := by
        change s.heap.keys.card ≤ _
        rw [hheap, hpktE, Finmap.empty_union, union_card_of_disjoint hdisOF]
        have := hn.bkt.owned_card_le; omega
      exact ⟨s, owned, 1, (Routine.while_done hstop).mono le_rfl (by omega),
        by simpa [hpktE] using hheap, hdisOF, hn, rfl, NonFleetKept.refl ..,
        by simp only [RecordKeys.setHomes]; omega, fun _ _ => rfl⟩
  | cons x xs' ih =>
    cases is with
    | nil => simp at hxs
    | cons i is' =>
      simp only [List.map_cons, List.cons.injEq] at hxs
      obtain ⟨hxSite, hxs'⟩ := hxs
      obtain ⟨hxNot, hnd'⟩ := List.nodup_cons.mp hxsNd
      obtain ⟨h5, ⟨pRow, pRd, p0, p1⟩, hpktTail⟩ := hpktCh
      have hgo : (Comparison.equal (nR S 10) (nR S 19)).target s = some true := by
        simp [Comparison.target, r10, h5, r19]
      have hp0_eq : pRow 0 = .ptr (c.nodes.address (.line i)) := by simpa [hxSite] using p0
      have hxInPkt : x.address ∈ pktRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some pRd)
      have hlkP : s.heap.lookup x.address = some pRow := by
        rw [hheap, Finmap.lookup_union_left hxInPkt, pRd]
      let nxtW := Arena.front (xs'.map Registry.Native.Entry.address) .nil
      let s1 := (s.put (nR S 0) (.ptr (c.nodes.address (.line i)))).put (nR S 1) nxtW
      have hev1 : (ops [.read (nR S 5) 0 (nR S 0), .read (nR S 5) 1 (nR S 1)] : Script (NavRegs S) 12).exec s = some s1 := by
        simp [ops, Script.exec, Atom.exec, Store.put, h5, hlkP, hp0_eq, p1,
          nR_ne (by decide : (5 : Fin 20) ≠ 0), s1, nxtW]
      have step1 := ((ops [.read (nR S 5) 0 (nR S 0), .read (nR S 5) 1 (nR S 1)] : Script (NavRegs S) 12).sound (nR S 17) hev1).1
      have hcost1 : (ops [.read (nR S 5) 0 (nR S 0), .read (nR S 5) 1 (nR S 1)] : Script (NavRegs S) 12).cost ≤ 4 := by
        simp [ops, Script.cost]
      have hs1_5 : s1.reg (nR S 5) = .ptr x.address := by
        simp [s1, Store.put, nR_ne (by decide : (5 : Fin 20) ≠ 1), nR_ne (by decide : (5 : Fin 20) ≠ 0), h5]
      have hxLiveS1 : x.address ∈ s1.heap := by
        change x.address ∈ s.heap; rw [hheap]; exact Finmap.mem_union.mpr (.inl hxInPkt)
      have stepFree := Barrier.freeReg_runs s1 (nR S 5) hs1_5 hxLiveS1
      let s2 : Store (NavRegs S) 12 := ⟨s1.reg, s1.heap.erase x.address⟩
      let pkt' := pktRows.erase x.address
      have hpktKeys' : pkt'.keys = (xs'.map Registry.Native.Entry.address).toFinset := by
        rw [Finmap.keys_erase, hpktKeys, List.map_cons, List.toFinset_cons, Finset.erase_insert]
        simpa [List.mem_toFinset] using hxNot
      have hpktDisO' : pkt'.Disjoint owned := fun a h1a h2a => hpktDisO a (mem_of_mem_erase h1a) h2a
      have hpktDisF' : pkt'.Disjoint frame := fun a h1a h2a => hpktDisF a (mem_of_mem_erase h1a) h2a
      have hpktDisOF : pktRows.Disjoint (owned ∪ frame) := fun a h1a h2a =>
        (Finmap.mem_union.mp h2a).elim (hpktDisO a h1a) (hpktDisF a h1a)
      have hs2h : s2.heap = pkt' ∪ (owned ∪ frame) := by
        change s.heap.erase x.address = _; rw [hheap]; exact erase_union_left hxInPkt hpktDisOF
      have hs2h' : s2.heap = owned ∪ (pkt' ∪ frame) := by
        rw [hs2h]; apply Finmap.ext_lookup; intro a
        by_cases haO : a ∈ owned
        · have haP : a ∉ pkt' := fun h => hpktDisO' a h haO
          rw [Finmap.lookup_union_right haP, Finmap.lookup_union_left haO, Finmap.lookup_union_left haO]
        · rw [Finmap.lookup_union_right haO]
          by_cases haP : a ∈ pkt'
          · rw [Finmap.lookup_union_left haP, Finmap.lookup_union_left haP]
          · rw [Finmap.lookup_union_right haP, Finmap.lookup_union_right haO, Finmap.lookup_union_right haP]
      have hdisO_PF : owned.Disjoint (pkt' ∪ frame) := fun a haO haPF =>
        (Finmap.mem_union.mp haPF).elim (fun h => hpktDisO' a h haO) (hdisOF a haO)
      have hpktCh' : PktChain pkt' c nxtW xs' := pktChain_erase hpktTail hxNot
      have hiMem : i ∈ lineSet := hisLive i (.head _)
      obtain ⟨⟨lRow, lRd, l6, l7⟩, hloB, hhiB, _, _⟩ := hn.lineBounds i hiMem
      have hsubO2 : ∀ j row, owned.lookup j = some row → s2.heap.lookup j = some row := fun j row rd => by
        rw [hs2h', Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd)), rd]
      have htkS2 : ∀ j row, tickets.lookup j = some row → s2.heap.lookup j = some row := fun j row rd =>
        hsubO2 j row (hn.ticketsSub j row rd)
      have hsubF2 : ∀ j row, frame.lookup j = some row → s2.heap.lookup j = some row := fun j row rd => by
        have hmem := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd)
        have hnotO : j ∉ owned := fun h => hdisOF j h hmem
        have hnotP : j ∉ pkt' := fun h => hpktDisF' j h hmem
        rw [hs2h', Finmap.lookup_union_right hnotO, Finmap.lookup_union_right hnotP, rd]
      have hlkL : s2.heap.lookup (c.nodes.address (.line i)) = some lRow := hsubO2 _ lRow lRd
      have hs2nR : ∀ k : Fin 20, k ≠ 0 → k ≠ 1 → s2.reg (nR S k) = s.reg (nR S k) := fun k hk0 hk1 => by
        change s1.reg (nR S k) = _; simp [s1, Store.put, nR_ne hk1, nR_ne hk0]
      let s3 := ((((((((s2.put (nR S 5) nxtW).put (nR S 2) (.ptr (loBnd i))).put (nR S 3) (.ptr (hiBnd i))).put
        (embPage S (pReg 1)) (.ptr (loBnd i))).put (embPage S (pReg 2)) (.ptr (hiBnd i))).put
        (embPage S (pReg 3)) (.ptr uLeftHi)).put (embPage S (pReg 4)) (.ptr uRightLo)).put
        (embPage S (pReg 18)) (.ptr uFb)).put (embPage S (pReg 19)) .nil
      have hev3 : (ops [.assignment (.copy (nR S 1) (nR S 5)),
               .read (nR S 0) 6 (nR S 2),
               .read (nR S 0) 7 (nR S 3),
               .assignment (.copy (nR S 2) (embPage S (pReg 1))),
               .assignment (.copy (nR S 3) (embPage S (pReg 2))),
               .assignment (.copy (nR S 14) (embPage S (pReg 3))),
               .assignment (.copy (nR S 15) (embPage S (pReg 4))),
               .assignment (.copy (nR S 18) (embPage S (pReg 18))),
               .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).exec s2 = some s3 := by
        have h2_0 : s2.reg (nR S 0) = .ptr (c.nodes.address (.line i)) := by
          change s1.reg (nR S 0) = _; simp [s1, Store.put, nR_ne (by decide : (0 : Fin 20) ≠ 1)]
        have h2_1 : s2.reg (nR S 1) = nxtW := by change s1.reg (nR S 1) = _; simp [s1, Store.put]
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
          h2_1, h2_0, hlkL, l6, l7, hs2nR, r14, r15, r18, r19, nR_ne_embPage,
          nR_ne (by decide : (0 : Fin 20) ≠ 5), nR_ne (by decide : (0 : Fin 20) ≠ 2),
          nR_ne (by decide : (2 : Fin 20) ≠ 3), nR_ne (by decide : (14 : Fin 20) ≠ 3),
          nR_ne (by decide : (14 : Fin 20) ≠ 2), nR_ne (by decide : (14 : Fin 20) ≠ 5),
          nR_ne (by decide : (15 : Fin 20) ≠ 3), nR_ne (by decide : (15 : Fin 20) ≠ 2),
          nR_ne (by decide : (15 : Fin 20) ≠ 5), nR_ne (by decide : (18 : Fin 20) ≠ 3),
          nR_ne (by decide : (18 : Fin 20) ≠ 2), nR_ne (by decide : (18 : Fin 20) ≠ 5),
          nR_ne (by decide : (19 : Fin 20) ≠ 3), nR_ne (by decide : (19 : Fin 20) ≠ 2),
          nR_ne (by decide : (19 : Fin 20) ≠ 5), s3]
      have step3 := ((ops [.assignment (.copy (nR S 1) (nR S 5)),
               .read (nR S 0) 6 (nR S 2),
               .read (nR S 0) 7 (nR S 3),
               .assignment (.copy (nR S 2) (embPage S (pReg 1))),
               .assignment (.copy (nR S 3) (embPage S (pReg 2))),
               .assignment (.copy (nR S 14) (embPage S (pReg 3))),
               .assignment (.copy (nR S 15) (embPage S (pReg 4))),
               .assignment (.copy (nR S 18) (embPage S (pReg 18))),
               .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).sound (nR S 17) hev3).1
      have hcost3 : (ops [.assignment (.copy (nR S 1) (nR S 5)),
               .read (nR S 0) 6 (nR S 2),
               .read (nR S 0) 7 (nR S 3),
               .assignment (.copy (nR S 2) (embPage S (pReg 1))),
               .assignment (.copy (nR S 3) (embPage S (pReg 2))),
               .assignment (.copy (nR S 14) (embPage S (pReg 3))),
               .assignment (.copy (nR S 15) (embPage S (pReg 4))),
               .assignment (.copy (nR S 18) (embPage S (pReg 18))),
               .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).cost ≤ 18 := by
        simp [ops, Script.cost]
      have hpNe : ∀ {a b : Fin 20}, a ≠ b → embPage S (pReg a) ≠ embPage S (pReg b) := fun h eq =>
        pReg_ne h ((embPage S).injective eq)
      have hfbS2 : PointAt12 s2.heap uFb fb := by
        have ⟨r0, rd0, _⟩ := hfb
        refine hfb.mono ?_
        have hmem := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd0)
        rw [hs2h', Finmap.lookup_union_right (fun h => hdisOF uFb h hmem),
          Finmap.lookup_union_right (fun h => hpktDisF' uFb h hmem)]
      obtain ⟨tSide, runSide, htSideH, htSide0, _⟩ :=
        side12_runs (RegisterMap.gather (embPage S) s3) (m.bounds i).1 (m.bounds i).2 ev.leftHigh ev.rightLow fb tag
          hfbV (vbnd i hiMem).1 (vbnd i hiMem).2 vLHi vRLo
          (hloB.toKeyAt12 hsubO2 htkS2) (hhiB.toKeyAt12 hsubO2 htkS2)
          (hLHi.toKeyAt12 hsubO2 htkS2) (hRLo.toKeyAt12 hsubO2 htkS2) hfbS2
          (by simp [RegisterMap.gather, s3, Store.put, hpNe (by decide : (1 : Fin 20) ≠ 19),
              hpNe (by decide : (1 : Fin 20) ≠ 18), hpNe (by decide : (1 : Fin 20) ≠ 4),
              hpNe (by decide : (1 : Fin 20) ≠ 3), hpNe (by decide : (1 : Fin 20) ≠ 2)])
          (by simp [RegisterMap.gather, s3, Store.put, hpNe (by decide : (2 : Fin 20) ≠ 19),
              hpNe (by decide : (2 : Fin 20) ≠ 18), hpNe (by decide : (2 : Fin 20) ≠ 4),
              hpNe (by decide : (2 : Fin 20) ≠ 3)])
          (by simp [RegisterMap.gather, s3, Store.put, hpNe (by decide : (3 : Fin 20) ≠ 19),
              hpNe (by decide : (3 : Fin 20) ≠ 18), hpNe (by decide : (3 : Fin 20) ≠ 4)])
          (by simp [RegisterMap.gather, s3, Store.put, hpNe (by decide : (4 : Fin 20) ≠ 19),
              hpNe (by decide : (4 : Fin 20) ≠ 18)])
          (by simp [RegisterMap.gather, s3, Store.put, hpNe (by decide : (18 : Fin 20) ≠ 19)])
      have runSideL := RegisterMap.runs side12 (embPage S) s3.reg runSide
      rw [RegisterMap.store_gather] at runSideL
      let s4 := RegisterMap.store (embPage S) s3.reg tSide
      have hs4h : s4.heap = s2.heap := htSideH
      have hs4nR : ∀ k : Fin 20, s4.reg (nR S k) = s3.reg (nR S k) := fun k =>
        RegisterMap.outside (embPage S) s3.reg tSide.reg (fun j => (nR_ne_embPage S k j).symm)
      have hs4p0 : s4.reg (embPage S (pReg 0)) = sideWord (RecordKeys.side (m.bounds i).1 (m.bounds i).2 ev.leftHigh ev.rightLow).ret.1 :=
        (RegisterMap.inside (embPage S) s3.reg tSide.reg (pReg 0)).trans htSide0
      let sideRes := (RecordKeys.side (m.bounds i).1 (m.bounds i).2 ev.leftHigh ev.rightLow).ret.1
      let destNode := (ev.dest (m.bounds i).1 (m.bounds i).2).ret
      let s5 := ((s4.put (nR S 6) (sideWord sideRes)).put (nR S 8) (.scalar 0)).put (nR S 9) (.scalar 1)
      have hev5 : (ops [.assignment (.copy (embPage S (pReg 0)) (nR S 6)),
                   .assignment (.constant 0 (nR S 8)),
                   .assignment (.constant 1 (nR S 9))] : Script (NavRegs S) 12).exec s4 = some s5 := by
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs4p0, sideRes, s5]
      have step5 := ((ops [.assignment (.copy (embPage S (pReg 0)) (nR S 6)),
                   .assignment (.constant 0 (nR S 8)),
                   .assignment (.constant 1 (nR S 9))] : Script (NavRegs S) 12).sound (nR S 17) hev5).1
      have hcost5 : (ops [.assignment (.copy (embPage S (pReg 0)) (nR S 6)),
                   .assignment (.constant 0 (nR S 8)),
                   .assignment (.constant 1 (nR S 9))] : Script (NavRegs S) 12).cost ≤ 6 := by simp [ops, Script.cost]
      let s6 := s5.put (nR S 7) (.ptr (c.nodes.address (.head destNode)))
      have hs5keep : ∀ k : Fin 20, k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
          s5.reg (nR S k) = s.reg (nR S k) := fun k hk => by
        have h9 : k ≠ 9 := by rintro rfl; omega
        have h8 : k ≠ 8 := by rintro rfl; omega
        have h6 : k ≠ 6 := by rintro rfl; omega
        have h3 : k ≠ 3 := by rintro rfl; omega
        have h2 : k ≠ 2 := by rintro rfl; omega
        have h5' : k ≠ 5 := by rintro rfl; omega
        have h1 : k ≠ 1 := by rintro rfl; omega
        have h0 : k ≠ 0 := by rintro rfl; omega
        simp [s5, Store.put, nR_ne h9, nR_ne h8, nR_ne h6, hs4nR k, s3, nR_ne_embPage, nR_ne h3, nR_ne h2, nR_ne h5', hs2nR k h0 h1]
      have step6 : (Routine.branch (.equal (nR S 6) (nR S 8))
                ((assign (.copy (nR S 11) (nR S 7)) : Script (NavRegs S) 12).code (nR S 17))
                (.branch (.equal (nR S 6) (nR S 9))
                  ((assign (.copy (nR S 12) (nR S 7)) : Script (NavRegs S) 12).code (nR S 17))
                  ((assign (.copy (nR S 13) (nR S 7)) : Script (NavRegs S) 12).code (nR S 17)))).Runs s5 s6 6 s5.size := by
        cases hsr : sideRes with
        | left =>
          have hd : destNode = ev.old := by simp [destNode, RecordKeys.Event.dest, sideRes] at hsr ⊢; simp [hsr]
          have hbr1 : (Comparison.equal (nR S 6) (nR S 8)).target s5 = some true := by
            simp [Comparison.target, s5, Store.put, nR_ne (by decide : (6 : Fin 20) ≠ 9),
              nR_ne (by decide : (6 : Fin 20) ≠ 8), nR_ne (by decide : (8 : Fin 20) ≠ 9), hsr, sideWord]
          have hev6 : (assign (.copy (nR S 11) (nR S 7)) : Script (NavRegs S) 12).exec s5 = some s6 := by
            simp [assign, Script.exec, Atom.exec, Assignment.eval, hs5keep 11 (by omega), r11, s6, hd]
          have hrun6 : (Routine.branch (.equal (nR S 6) (nR S 8))
                ((assign (.copy (nR S 11) (nR S 7)) : Script (NavRegs S) 12).code (nR S 17))
                (.branch (.equal (nR S 6) (nR S 9))
                  ((assign (.copy (nR S 12) (nR S 7)) : Script (NavRegs S) 12).code (nR S 17))
                  ((assign (.copy (nR S 13) (nR S 7)) : Script (NavRegs S) 12).code (nR S 17)))).Runs s5 s6 _ _ :=
            Routine.branch_runs hbr1 ((assign (.copy (nR S 11) (nR S 7)) : Script (NavRegs S) 12).sound (nR S 17) hev6).1
          exact hrun6.mono (by simp [assign, Script.cost]) (max_self s5.size).le
        | right =>
          have hd : destNode = ev.sibling := by simp [destNode, RecordKeys.Event.dest, sideRes] at hsr ⊢; simp [hsr]
          have hbr1 : (Comparison.equal (nR S 6) (nR S 8)).target s5 = some false := by
            simp [Comparison.target, s5, Store.put, nR_ne (by decide : (6 : Fin 20) ≠ 9),
              nR_ne (by decide : (6 : Fin 20) ≠ 8), nR_ne (by decide : (8 : Fin 20) ≠ 9), hsr, sideWord]
          have hbr2 : (Comparison.equal (nR S 6) (nR S 9)).target s5 = some true := by
            simp [Comparison.target, s5, Store.put, nR_ne (by decide : (6 : Fin 20) ≠ 9),
              nR_ne (by decide : (6 : Fin 20) ≠ 8), hsr, sideWord]
          have hev6 : (assign (.copy (nR S 12) (nR S 7)) : Script (NavRegs S) 12).exec s5 = some s6 := by
            simp [assign, Script.exec, Atom.exec, Assignment.eval, hs5keep 12 (by omega), r12, s6, hd]
          have hrun6 : (Routine.branch (.equal (nR S 6) (nR S 8))
                ((assign (.copy (nR S 11) (nR S 7)) : Script (NavRegs S) 12).code (nR S 17))
                (.branch (.equal (nR S 6) (nR S 9))
                  ((assign (.copy (nR S 12) (nR S 7)) : Script (NavRegs S) 12).code (nR S 17))
                  ((assign (.copy (nR S 13) (nR S 7)) : Script (NavRegs S) 12).code (nR S 17)))).Runs s5 s6 _ _ :=
            Routine.branch_runs hbr1 (Routine.branch_runs hbr2
              ((assign (.copy (nR S 12) (nR S 7)) : Script (NavRegs S) 12).sound (nR S 17) hev6).1)
          exact hrun6.mono (by simp [assign, Script.cost]) (by simp)
        | middle =>
          have hd : destNode = ev.parent := by simp [destNode, RecordKeys.Event.dest, sideRes] at hsr ⊢; simp [hsr]
          have hbr1 : (Comparison.equal (nR S 6) (nR S 8)).target s5 = some false := by
            simp [Comparison.target, s5, Store.put, nR_ne (by decide : (6 : Fin 20) ≠ 9),
              nR_ne (by decide : (6 : Fin 20) ≠ 8), nR_ne (by decide : (8 : Fin 20) ≠ 9), hsr, sideWord]
          have hbr2 : (Comparison.equal (nR S 6) (nR S 9)).target s5 = some false := by
            simp [Comparison.target, s5, Store.put, nR_ne (by decide : (6 : Fin 20) ≠ 9),
              nR_ne (by decide : (6 : Fin 20) ≠ 8), hsr, sideWord]
          have hev6 : (assign (.copy (nR S 13) (nR S 7)) : Script (NavRegs S) 12).exec s5 = some s6 := by
            simp [assign, Script.exec, Atom.exec, Assignment.eval, hs5keep 13 (by omega), r13, s6, hd]
          have hrun6 : (Routine.branch (.equal (nR S 6) (nR S 8))
                ((assign (.copy (nR S 11) (nR S 7)) : Script (NavRegs S) 12).code (nR S 17))
                (.branch (.equal (nR S 6) (nR S 9))
                  ((assign (.copy (nR S 12) (nR S 7)) : Script (NavRegs S) 12).code (nR S 17))
                  ((assign (.copy (nR S 13) (nR S 7)) : Script (NavRegs S) 12).code (nR S 17)))).Runs s5 s6 _ _ :=
            Routine.branch_runs hbr1 (Routine.branch_runs hbr2
              ((assign (.copy (nR S 13) (nR S 7)) : Script (NavRegs S) 12).sound (nR S 17) hev6).1)
          exact hrun6.mono (by simp [assign, Script.cost]) (by simp)
      have hdestLive : Incidence.Ref.head destNode ∈ c.nodes.live := by
        apply (hn.liveHeads destNode).mpr
        dsimp only [destNode, RecordKeys.Event.dest]
        cases (RecordKeys.side (m.bounds i).1 (m.bounds i).2 ev.leftHigh ev.rightLow).ret.1
        · exact hevOld
        · exact hevSib
        · exact hevPar
      have hroomDest : Registry.Native.Room c (some destNode) := fun v hv => by
        cases Option.some.inj hv; exact hdestLive
      have hs6_0 : s6.reg (nR S 0) = .ptr (c.nodes.address (.line i)) := by
        simp [s6, s5, Store.put, nR_ne (by decide : (0 : Fin 20) ≠ 7), nR_ne (by decide : (0 : Fin 20) ≠ 9),
          nR_ne (by decide : (0 : Fin 20) ≠ 8), nR_ne (by decide : (0 : Fin 20) ≠ 6), hs4nR 0, s3, nR_ne_embPage,
          nR_ne (by decide : (0 : Fin 20) ≠ 3), nR_ne (by decide : (0 : Fin 20) ≠ 2), nR_ne (by decide : (0 : Fin 20) ≠ 5)]
        change s1.reg (nR S 0) = _
        simp [s1, Store.put, nR_ne (by decide : (0 : Fin 20) ≠ 1)]
      have hs6_7 : s6.reg (nR S 7) = .ptr (c.nodes.address (.head destNode)) := Function.update_self ..
      let s6a := (s6.put (embFl S (hi S 0)) (.ptr (c.nodes.address (.line i)))).put
        (embFl S (hi S 1)) (.ptr (c.nodes.address (.head destNode)))
      have hev7a : (ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
             .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).exec s6 = some s6a := by
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs6_0, hs6_7, nR_ne_embFl, s6a]
      have step7a := ((ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
             .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).sound (nR S 17) hev7a).1
      have hhi01 : embFl S (hi S 0) ≠ embFl S (hi S 1) := by
        intro eq; have := congrArg Fin.val ((embFl S).injective eq); simp [PolyFleet.hi] at this
      obtain ⟨tEh, owned1, runEh, htEhh, hdis1_PF, hbkt1, hnf1, hkept1, _⟩ :=
        safe_polyEditHome_runs S (RegisterMap.gather (embFl S) s6a) (hs4h.trans hs2h') hdisO_PF hn.bkt
          ((hn.liveLines i).mpr hiMem) hroomDest
          (by simp [RegisterMap.gather, s6a, Store.put, hhi01])
          (by simp [RegisterMap.gather, s6a, Store.put, Registry.Native.page, Incidence.Native.ownerWord])
      have runEhL := RegisterMap.runs (polyEditHome S) (embFl S) s6a.reg runEh
      rw [RegisterMap.store_gather] at runEhL
      let s7 := RegisterMap.store (embFl S) s6a.reg tEh
      have step7 := Routine.seq_runs (nR S 17) step7a runEhL
      have hdis1F : owned1.Disjoint frame := fun a haO haF =>
        hdis1_PF a haO (Finmap.mem_union.mpr (.inr haF))
      have hpktDisO1 : pkt'.Disjoint owned1 := fun a haP haO =>
        hdis1_PF a haO (Finmap.mem_union.mpr (.inl haP))
      have hs7h : s7.heap = pkt' ∪ (owned1 ∪ frame) := by
        change tEh.heap = _; rw [htEhh]
        apply Finmap.ext_lookup; intro a
        by_cases haP : a ∈ pkt'
        · have haO : a ∉ owned1 := fun h => hpktDisO1 a haP h
          rw [Finmap.lookup_union_right haO, Finmap.lookup_union_left haP, Finmap.lookup_union_left haP]
        · rw [Finmap.lookup_union_right haP]
          by_cases haO : a ∈ owned1
          · rw [Finmap.lookup_union_left haO, Finmap.lookup_union_left haO]
          · rw [Finmap.lookup_union_right haO, Finmap.lookup_union_right haP, Finmap.lookup_union_right haO]
      have hn1 := hn.after_fleet hbkt1 hkept1 hn.freshEmpty
      have hs7nR : ∀ k : Fin 20, s7.reg (nR S k) = s6.reg (nR S k) := fun k => by
        have h1' : s7.reg (nR S k) = s6a.reg (nR S k) :=
          RegisterMap.outside (embFl S) s6a.reg tEh.reg (fun j => (nR_ne_embFl S k j).symm)
        rw [h1']; simp [s6a, Store.put, nR_ne_embFl]
      have hs7keep : ∀ k : Fin 20, k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
          s7.reg (nR S k) = s.reg (nR S k) := fun k hk => by
        have h7 : k ≠ 7 := by rintro rfl; omega
        exact (hs7nR k).trans ((Function.update_of_ne (nR_ne h7) ..).trans (hs5keep k hk))
      have hs7_5 : s7.reg (nR S 5) = nxtW := by
        rw [hs7nR 5]; simp [s6, s5, Store.put, nR_ne (by decide : (5 : Fin 20) ≠ 7),
          nR_ne (by decide : (5 : Fin 20) ≠ 9), nR_ne (by decide : (5 : Fin 20) ≠ 8),
          nR_ne (by decide : (5 : Fin 20) ≠ 6), hs4nR 5, s3, nR_ne_embPage,
          nR_ne (by decide : (5 : Fin 20) ≠ 3), nR_ne (by decide : (5 : Fin 20) ≠ 2)]
      have step8 := setFlag_runs S (nR S 5) (nR S 19) (nR S 10) s7 ((hs7keep 19 (by omega)).trans r19)
      let s8 := s7.put (nR S 10) (if s7.reg (nR S 5) = .nil then .scalar 1 else .nil)
      have hbody := Routine.seq_runs (nR S 17) step1
        (Routine.seq_runs (nR S 17) stepFree
          (Routine.seq_runs (nR S 17) step3
            (Routine.seq_runs (nR S 17) runSideL
              (Routine.seq_runs (nR S 17) step5
                (Routine.seq_runs (nR S 17) step6
                  (Routine.seq_runs (nR S 17) step7 step8))))))
      have hLHi1 : KeyOwned12 tickets owned1 uLeftHi ev.leftHigh := by
        refine hLHi.mono ?_
        obtain ⟨r0, rd0, _⟩ := hLHi
        exact hkept1.lookup_eq uLeftHi (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd0, hLHiNF⟩) hLHiOut
      have hRLo1 : KeyOwned12 tickets owned1 uRightLo ev.rightLow := by
        refine hRLo.mono ?_
        obtain ⟨r0, rd0, _⟩ := hRLo
        exact hkept1.lookup_eq uRightLo (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd0, hRLoNF⟩) hRLoOut
      have hs8keep : ∀ k : Fin 20, k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
          s8.reg (nR S k) = s.reg (nR S k) := fun k hk => by
        have h10 : k ≠ 10 := by rintro rfl; omega
        exact (Function.update_of_ne (nR_ne h10) ..).trans (hs7keep k hk)
      have hs8_5 : s8.reg (nR S 5) = nxtW :=
        (Function.update_of_ne (nR_ne (by decide : (5 : Fin 20) ≠ 10)) ..).trans hs7_5
      obtain ⟨t, owned', wRest, runRest, hth, hdis', hn', hnf', hkept', hwRest, htkeep⟩ :=
        ih is' s8 hs7h hpktDisO1 hpktDisF' hdis1F hpktKeys' hnd' hxs'
          (fun j hj => hisLive j (.tail _ hj)) hn1 hevOld hevSib hevPar vbnd hLHi1 hRLo1
          (hs8_5.symm ▸ hpktCh') (by rw [hs8_5]; simp [s8, Store.put, hs7_5])
          ((hs8keep 11 (by omega)).trans r11) ((hs8keep 12 (by omega)).trans r12)
          ((hs8keep 13 (by omega)).trans r13) ((hs8keep 14 (by omega)).trans r14)
          ((hs8keep 15 (by omega)).trans r15) ((hs8keep 18 (by omega)).trans r18)
          ((hs8keep 19 (by omega)).trans r19)
      have htot := Routine.while_step hgo hbody runRest
      have hs0Sz : s.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot + xs'.length + 1 := by
        change s.heap.keys.card ≤ _
        rw [hheap, union_card_of_disjoint hpktDisOF, union_card_of_disjoint hdisOF, hpktKeys,
          List.toFinset_card_of_nodup hxsNd, List.length_map, List.length_cons]
        have := hn.bkt.owned_card_le; omega
      have hs2Sz : s2.size + 1 = s.size := by
        change (s.heap.erase x.address).keys.card + 1 = s.heap.keys.card
        rw [Finmap.keys_erase, Finset.card_erase_add_one (Finmap.mem_keys.mpr (show x.address ∈ s.heap from hxLiveS1))]
      have hs7Sz : s7.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot + xs'.length := by
        change tEh.heap.keys.card ≤ _
        rw [htEhh, union_card_of_disjoint hdis1_PF, union_card_of_disjoint hpktDisF', hpktKeys',
          List.toFinset_card_of_nodup hnd', List.length_map]
        have := hbkt1.owned_card_le; omega
      have hcost7a : (ops [.assignment (.copy (nR S 0) (embFl S (hi S 0))),
             .assignment (.copy (nR S 7) (embFl S (hi S 1)))] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
      have hsideLe := side_ret2_le_time (m.bounds i).1 (m.bounds i).2 ev.leftHigh ev.rightLow
      have houtTime : (RecordKeys.setHomes m.bounds ev m.db.links (i :: is')).time =
          (Registry.edit .canonical m.db.links i (some destNode)).time +
          (RecordKeys.setHomes m.bounds ev (Registry.edit .canonical m.db.links i (some destNode)).ret is').time +
          (ev.dest (m.bounds i).1 (m.bounds i).2).time + 2 := rfl
      have hlocTime : (ev.dest (m.bounds i).1 (m.bounds i).2).time =
          (RecordKeys.side (m.bounds i).1 (m.bounds i).2 ev.leftHigh ev.rightLow).time + 1 := rfl
      have hEdPos : 1 ≤ (Registry.edit .canonical m.db.links i (some destNode)).time := by
        simp [Registry.edit]
      have hmulSide := Nat.mul_le_mul_left (2 * cmpClock12 + 40) hsideLe
      have hmulSide2 := Nat.mul_le_mul_right (RecordKeys.side (m.bounds i).1 (m.bounds i).2 ev.leftHigh ev.rightLow).time
        (show 2 * cmpClock12 + 40 ≤ 2 * cmpClock12 + 300 by omega)
      have hSz1 : s1.size = s.size := rfl
      have hSz3 : s3.size = s2.size := rfl
      have hSz3g : (RegisterMap.gather (embPage S) s3).size = s2.size := rfl
      have hSz4 : s4.size = s2.size := congrArg (fun h : Rows 12 => h.keys.card) hs4h
      have hSz5 : s5.size = s4.size := rfl
      have hSz6 : s6.size = s5.size := rfl
      have hSz6a : s6a.size = s6.size := rfl
      have hSz6ag : (RegisterMap.gather (embFl S) s6a).size = s6.size := rfl
      have hSz7' : s7.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot + xs'.length := hs7Sz
      have hSz8 : (s7.put (nR S 10) (if s7.reg (nR S 5) = .nil then .scalar 1 else .nil)).size = s7.size := rfl
      have hresEq : ({ m with db := { m.db with links := (RecordKeys.setHomes m.bounds ev m.db.links (i :: is')).ret.data } } : RecordKeys.Mutable V) =
          { m with db := { m.db with links := (RecordKeys.setHomes m.bounds ev (Registry.edit .canonical m.db.links i (some destNode)).ret is').ret.data } } := rfl
      refine ⟨t, owned', _,
        htot.mono le_rfl (by dsimp only [List.length_cons]; rw [hnf1]; omega),
        hth, hdis', by rw [hresEq]; exact hn',
        hnf'.trans hnf1, hkept1.trans hkept', ?_,
        fun k hk => (htkeep k hk).trans (hs8keep k hk)⟩
      rw [houtTime, hlocTime]
      simp only [Nat.mul_add, Nat.mul_one]
      dsimp only [destNode, BucketMemory.editHome] at hwRest ⊢
      omega

end DCH.Unified.Bootstrap.PolyNavSplit
