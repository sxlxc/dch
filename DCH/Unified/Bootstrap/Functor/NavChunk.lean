module

public import DCH.Unified.Bootstrap.Functor.NavWrite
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


structure SafePost (hp : Parametric.Heap V D) (point : ℕ → Point)
    (tag : Point → ℕ) (lines : Finset ℕ) (m n : RecordKeys.Mutable V)
    (z : RecordKeys.Mutable (Finset Point × ℕ)) : Prop where
  tree : n.tree = m.tree
  valid : BucketMemory.Valid hp.toVerticalHeap point n.db
  bounds : validBounds tag lines n.bounds
  shadow : z = costState n

theorem safe_ownedArcLoop_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m u uRLo uRHi uFb}
    {cLo cHi : RecordKeys.Key} {fb : RecordKeys.Row}
    (arcs : List RecordKeys.Arc)
    (s : Store (NavRegs S) 12) (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hn : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hval : BucketMemory.Valid hp.toVerticalHeap point m.db)
    (iso : PagesIsolated addr pgSlot owned resSet slot (rootNodes m.tree.root))
    (en : ∀ k ref i, e k ref i = .nil)
    (vb : validBounds tag lineSet m.bounds)
    (huMem : u ∈ rootNodes m.tree.root)
    (hfbV : fb.Valid tag) (hfb : PointAt12 frame uFb fb)
    (vexts : ∀ v ∈ rootNodes m.tree.root,
      (∀ r ∈ (m.tree.extents v).lo.origin, r.Valid tag) ∧
      (∀ r ∈ (m.tree.extents v).hi.origin, r.Valid tag))
    (hCLo : KeyOwned12 tickets frame uRLo cLo) (hCHi : KeyOwned12 tickets frame uRHi cHi)
    (vl : ∀ q ∈ cLo.origin, q.Valid tag) (vh : ∀ q ∈ cHi.origin, q.Valid tag)
    (harcs : ArcListOwned12 tkAddr lineSet tag tickets frame (s.reg (nR S 16)) arcs)
    (r10 : s.reg (nR S 10) = if s.reg (nR S 16) = .nil then .scalar 1 else .nil)
    (r13 : s.reg (nR S 13) = .ptr (addr u))
    (r14 : s.reg (nR S 14) = .ptr uRLo)
    (r15 : s.reg (nR S 15) = .ptr uRHi)
    (r18 : s.reg (nR S 18) = .ptr uFb)
    (r19 : s.reg (nR S 19) = .nil) :
    let eds := arcs.map (fun a => (a.line.ticket, some ⟨(cLo, cHi), ⟨u, a.lo, a.hi⟩⟩))
    let z := RecordKeys.writeAll hp.toVerticalHeap point m eds
    let zC := RecordKeys.writeAll (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ eds
    ∃ t owned' slot' work,
      (Routine.repeatWhile (.equal (nR S 10) (nR S 19)) (nR S 17) (writeChunkBody S)).Runs s t work
        (frame.keys.card + nonFleet owned resSet slot +
          fleetCap resSet slot + S.spaceC * (arcs.length + 1) + lineSet.card + 8) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
        resSet lineSet slot' rootW nodeArW lineArW nodeOrder lineOrder z.ret.data ∧
      nonFleet owned' resSet slot' = nonFleet owned resSet slot ∧
      WritesKept c loBnd hiBnd lineSet resSet slot slot' owned owned' ∧
      PagesIsolated addr pgSlot owned' resSet slot' (rootNodes m.tree.root) ∧
      SafePost hp point tag lineSet m z.ret.data zC.ret.data ∧
      fleetCap resSet slot' ≤ fleetCap resSet slot + S.spaceC * arcs.length ∧
      work + fleetCredit resSet slot' ≤
        fleetCredit resSet slot + (polyNavRate S + 30) * zC.time + 2 ∧
      (∀ k : Fin 20, k = 11 ∨ k = 12 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  induction arcs generalizing s owned slot m with
  | nil =>
    have h16 : s.reg (nR S 16) = .nil := harcs
    have hstop : (Comparison.equal (nR S 10) (nR S 19)).target s = some false := by
      simp [Comparison.target, r10, h16, r19]
    have hsz : s.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot := by
      change s.heap.keys.card ≤ _
      rw [hheap, union_card_of_disjoint hdis]
      have := hn.bkt.owned_card_le; omega
    exact ⟨s, owned, slot, 1, (Routine.while_done hstop).mono le_rfl (by omega),
      hheap, hdis, hn, rfl, .refl, iso, ⟨rfl, hval, vb, rfl⟩, by omega, by simp [RecordKeys.writeAll, Sentinels.Symbolic.walk]; omega, fun _ _ => rfl⟩
  | cons a rest ih =>
    obtain ⟨aPtr, aRow, uALo, uAHi, nextW, h16, haRd, ha0, ha1, ha2, ha3, _, hiMem,
      hALo, hAHi, vALo, vAHi, hrest⟩ := harcs
    have hgo : (Comparison.equal (nR S 10) (nR S 19)).target s = some true := by
      simp [Comparison.target, r10, h16, r19]
    have hlkA : s.heap.lookup aPtr = some aRow := by
      rw [hheap, Finmap.lookup_union_right (fun hm => hdis aPtr hm (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some haRd))), haRd]
    obtain ⟨_, _, _, _, tkRow, tkRd, tk6⟩ := hn.lineBounds a.line.ticket hiMem
    have hlkTk : s.heap.lookup (tkAddr a.line.ticket) = some tkRow := by
      rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some tkRd)), tkRd]
    let s1 := (((((((s.put (nR S 0) (.ptr (tkAddr a.line.ticket))).put
      (nR S 0) (.ptr (c.nodes.address (.line a.line.ticket)))).put
      (nR S 2) (.ptr uALo)).put (nR S 3) (.ptr uAHi)).put (nR S 16) nextW).put
      (nR S 1) (.ptr (addr u))).put (nR S 4) (.ptr uRLo)).put (nR S 5) (.ptr uRHi)
    have hev1 : (ops [.read (nR S 16) 0 (nR S 0),
           .read (nR S 0) 6 (nR S 0),
           .read (nR S 16) 1 (nR S 2),
           .read (nR S 16) 2 (nR S 3),
           .read (nR S 16) 3 (nR S 16),
           .assignment (.copy (nR S 13) (nR S 1)),
           .assignment (.copy (nR S 14) (nR S 4)),
           .assignment (.copy (nR S 15) (nR S 5))] : Script (NavRegs S) 12).exec s = some s1 := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
        h16, hlkA, ha0, hlkTk, tk6, ha1, ha2, ha3, r13, r14, r15,
        nR_ne (by decide : (16 : Fin 20) ≠ 0), nR_ne (by decide : (16 : Fin 20) ≠ 2),
        nR_ne (by decide : (16 : Fin 20) ≠ 3), nR_ne (by decide : (13 : Fin 20) ≠ 16),
        nR_ne (by decide : (13 : Fin 20) ≠ 3), nR_ne (by decide : (13 : Fin 20) ≠ 2),
        nR_ne (by decide : (13 : Fin 20) ≠ 0), nR_ne (by decide : (14 : Fin 20) ≠ 1),
        nR_ne (by decide : (14 : Fin 20) ≠ 16), nR_ne (by decide : (14 : Fin 20) ≠ 3),
        nR_ne (by decide : (14 : Fin 20) ≠ 2), nR_ne (by decide : (14 : Fin 20) ≠ 0),
        nR_ne (by decide : (15 : Fin 20) ≠ 4), nR_ne (by decide : (15 : Fin 20) ≠ 1),
        nR_ne (by decide : (15 : Fin 20) ≠ 16), nR_ne (by decide : (15 : Fin 20) ≠ 3),
        nR_ne (by decide : (15 : Fin 20) ≠ 2), nR_ne (by decide : (15 : Fin 20) ≠ 0), s1]
    have step1 := ((ops [.read (nR S 16) 0 (nR S 0),
           .read (nR S 0) 6 (nR S 0),
           .read (nR S 16) 1 (nR S 2),
           .read (nR S 16) 2 (nR S 3),
           .read (nR S 16) 3 (nR S 16),
           .assignment (.copy (nR S 13) (nR S 1)),
           .assignment (.copy (nR S 14) (nR S 4)),
           .assignment (.copy (nR S 15) (nR S 5))] : Script (NavRegs S) 12).sound (nR S 17) hev1).1
    have hcost1 : (ops [.read (nR S 16) 0 (nR S 0),
           .read (nR S 0) 6 (nR S 0),
           .read (nR S 16) 1 (nR S 2),
           .read (nR S 16) 2 (nR S 3),
           .read (nR S 16) 3 (nR S 16),
           .assignment (.copy (nR S 13) (nR S 1)),
           .assignment (.copy (nR S 14) (nR S 4)),
           .assignment (.copy (nR S 15) (nR S 5))] : Script (NavRegs S) 12).cost ≤ 16 := by
      simp [ops, Script.cost]
    have hfbS1 : PointAt12 s1.heap uFb fb := by
      have ⟨r0, rd0, _⟩ := hfb
      refine hfb.mono ?_
      change frame.lookup uFb = s.heap.lookup uFb
      rw [hheap, Finmap.lookup_union_right (fun hm => hdis uFb hm (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd0)))]
    let tg : RecordKeys.Target := ⟨(cLo, cHi), ⟨u, a.lo, a.hi⟩⟩
    have hfr : ∀ j row, frame.lookup j = some row → s.heap.lookup j = some row := fun j row rd => by
      rw [hheap, Finmap.lookup_union_right (fun hm => hdis j hm (Finmap.mem_of_lookup_eq_some rd)), rd]
    have htk : ∀ j row, tickets.lookup j = some row → s.heap.lookup j = some row := fun j row rd => by
      have h := hn.ticketsSub j row rd
      rw [hheap, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some h), h]
    obtain ⟨s2, owned2, slot2, wWr, runWr, hs2h, hdis2, hn2, hnf2, foot, iso2, hcred2, hs2keep⟩ :=
      safe_writeOwned_runs S (d := some tg) (i := a.line.ticket) s1 hheap hdis hn hval iso en hiMem hfbV hfbS1 vexts
        ⟨huMem, vALo, vAHi, hALo.toKeyAt12 hfr htk, hAHi.toKeyAt12 hfr htk, hCLo, hCHi⟩
        (by simp [s1, Store.put, nR_ne (by decide : (0 : Fin 20) ≠ 5), nR_ne (by decide : (0 : Fin 20) ≠ 4),
            nR_ne (by decide : (0 : Fin 20) ≠ 1), nR_ne (by decide : (0 : Fin 20) ≠ 16),
            nR_ne (by decide : (0 : Fin 20) ≠ 3), nR_ne (by decide : (0 : Fin 20) ≠ 2)])
        (by simp [s1, Store.put, nR_ne (by decide : (1 : Fin 20) ≠ 5), nR_ne (by decide : (1 : Fin 20) ≠ 4), tg])
        (fun _ eq => by cases eq; simp [s1, Store.put, nR_ne (by decide : (2 : Fin 20) ≠ 5), nR_ne (by decide : (2 : Fin 20) ≠ 4),
            nR_ne (by decide : (2 : Fin 20) ≠ 1), nR_ne (by decide : (2 : Fin 20) ≠ 16), nR_ne (by decide : (2 : Fin 20) ≠ 3)])
        (fun _ eq => by cases eq; simp [s1, Store.put, nR_ne (by decide : (3 : Fin 20) ≠ 5), nR_ne (by decide : (3 : Fin 20) ≠ 4),
            nR_ne (by decide : (3 : Fin 20) ≠ 1), nR_ne (by decide : (3 : Fin 20) ≠ 16)])
        (fun _ eq => by cases eq; simp [s1, Store.put, nR_ne (by decide : (4 : Fin 20) ≠ 5)])
        (fun _ eq => by cases eq; simp [s1, Store.put])
        (by simp [s1, Store.put, nR_ne (by decide : (18 : Fin 20) ≠ 5), nR_ne (by decide : (18 : Fin 20) ≠ 4),
            nR_ne (by decide : (18 : Fin 20) ≠ 1), nR_ne (by decide : (18 : Fin 20) ≠ 16),
            nR_ne (by decide : (18 : Fin 20) ≠ 3), nR_ne (by decide : (18 : Fin 20) ≠ 2),
            nR_ne (by decide : (18 : Fin 20) ≠ 0), r18])
        (by simp [s1, Store.put, nR_ne (by decide : (19 : Fin 20) ≠ 5), nR_ne (by decide : (19 : Fin 20) ≠ 4),
            nR_ne (by decide : (19 : Fin 20) ≠ 1), nR_ne (by decide : (19 : Fin 20) ≠ 16),
            nR_ne (by decide : (19 : Fin 20) ≠ 3), nR_ne (by decide : (19 : Fin 20) ≠ 2),
            nR_ne (by decide : (19 : Fin 20) ≠ 0), r19])
    have hs1keep : ∀ k : Fin 20, k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 18 ∨ k = 19 →
        s1.reg (nR S k) = s.reg (nR S k) := fun k hk => by
      have h5 : k ≠ 5 := by rintro rfl; omega
      have h4 : k ≠ 4 := by rintro rfl; omega
      have h1 : k ≠ 1 := by rintro rfl; omega
      have h16' : k ≠ 16 := by rintro rfl; omega
      have h3 : k ≠ 3 := by rintro rfl; omega
      have h2 : k ≠ 2 := by rintro rfl; omega
      have h0 : k ≠ 0 := by rintro rfl; omega
      simp [s1, Store.put, nR_ne h5, nR_ne h4, nR_ne h1, nR_ne h16', nR_ne h3, nR_ne h2, nR_ne h0]
    have hs2_19 : s2.reg (nR S 19) = .nil :=
      (hs2keep 19 (.inr (.inr rfl))).trans ((hs1keep 19 (by omega)).trans r19)
    have hs2_16 : s2.reg (nR S 16) = nextW :=
      (hs2keep 16 (.inl (by decide))).trans (by
        simp [s1, Store.put, nR_ne (by decide : (16 : Fin 20) ≠ 5), nR_ne (by decide : (16 : Fin 20) ≠ 4),
          nR_ne (by decide : (16 : Fin 20) ≠ 1)])
    have step3 := setFlag_runs S (nR S 16) (nR S 19) (nR S 10) s2 hs2_19
    let s3 := s2.put (nR S 10) (if s2.reg (nR S 16) = .nil then .scalar 1 else .nil)
    have hbody := Routine.seq_runs (nR S 17) step1 (Routine.seq_runs (nR S 17) runWr step3)
    let m2 := (RecordKeys.write hp.toVerticalHeap point m a.line.ticket (some tg)).ret.data
    have hcapUp : fleetCap resSet slot2 ≤ fleetCap resSet slot + S.spaceC :=
      fleetCap_write_le hn.forget hn2.forget hval
    have hval2 : BucketMemory.Valid hp.toVerticalHeap point m2.db :=
      write_valid_db point m hval hn.bkt.distinct a.line.ticket (some tg)
    have htree2 : m2.tree = m.tree := rfl
    have hsh2 : shadowDB m2.db =
        (RecordKeys.write (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ a.line.ticket (some tg)).ret.data.db :=
      shadowDB_write point m hval hn.bkt.distinct a.line.ticket (some tg)
    have hbnd2 : m2.bounds =
        (RecordKeys.write (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ a.line.ticket (some tg)).ret.data.bounds := rfl
    have hs3keep : ∀ k : Fin 20, k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 18 ∨ k = 19 →
        s3.reg (nR S k) = s.reg (nR S k) := fun k hk => by
      have hk10 : k ≠ 10 := by rintro rfl; omega
      have h1' : s3.reg (nR S k) = s2.reg (nR S k) := Function.update_of_ne (nR_ne hk10) ..
      have h2' : s2.reg (nR S k) = s1.reg (nR S k) := hs2keep k (by rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      exact h1'.trans (h2'.trans (hs1keep k hk))
    have hs3_16 : s3.reg (nR S 16) = nextW :=
      (Function.update_of_ne (nR_ne (by decide : (16 : Fin 20) ≠ 10)) ..).trans hs2_16
    have vb2 : validBounds tag lineSet m2.bounds := by
      intro i hi
      by_cases h : i = a.line.ticket
      · simpa [m2, RecordKeys.write, h, tg] using And.intro vl vh
      · simpa [m2, RecordKeys.write, h] using vb i hi
    obtain ⟨t, owned', slot', wRest, runRest, hth, hdis', hn', hnf', foot', iso', post, hcap', hcred', htkeep⟩ :=
      ih s3 hs2h hdis2 hn2 hval2 iso2 vb2 (htree2.symm ▸ huMem) (htree2.symm ▸ vexts)
        (hs3_16.symm ▸ hrest) (by rw [hs3_16]; simp [s3, Store.put, hs2_16])
        ((hs3keep 13 (by omega)).trans r13) ((hs3keep 14 (by omega)).trans r14)
        ((hs3keep 15 (by omega)).trans r15) ((hs3keep 18 (by omega)).trans r18)
        ((hs3keep 19 (by omega)).trans r19)
    have htot := Routine.while_step hgo hbody runRest
    have hcntLe : (m.db.links.actual.owner a.line.ticket).elim 0 (fun v => m.db.links.actual.count v) ≤ lineSet.card := by
      cases hown : m.db.links.actual.owner a.line.ticket with
      | none => exact Nat.zero_le _
      | some v => exact actual_count_le_lines hn.forget hval v
    have hs0Sz : s.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot := by
      change s.heap.keys.card ≤ _
      rw [hheap, union_card_of_disjoint hdis]; have := hn.bkt.owned_card_le; omega
    have hs2Sz : s2.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot2 := by
      change s2.heap.keys.card ≤ _
      rw [hs2h, union_card_of_disjoint hdis2]; have := hn2.bkt.owned_card_le; omega
    have hs1Sz : s1.size = s.size := rfl
    have hmulCap : S.spaceC * (rest.length + 1) = S.spaceC * rest.length + S.spaceC := by
      rw [Nat.mul_add, Nat.mul_one]
    have hmulCap2 : S.spaceC * (rest.length + 1 + 1) = S.spaceC * (rest.length + 1) + S.spaceC := by
      rw [Nat.mul_add, Nat.mul_one]
    have hstEq : (RecordKeys.write (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ a.line.ticket (some tg)).ret.data =
        ⟨m2.tree, shadowDB m2.db, m2.bounds⟩ := by
      cases h : (RecordKeys.write (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ a.line.ticket (some tg)).ret.data with
      | mk t0 d0 b0 =>
        simp only [h] at hsh2 hbnd2
        have htr : m2.tree = m.tree := rfl
        have htrC : (RecordKeys.write (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ a.line.ticket (some tg)).ret.data.tree = m.tree := rfl
        rw [h] at htrC
        exact congrArg₂ (RecordKeys.Mutable.mk · · b0) (htrC.trans htr.symm) hsh2.symm |>.trans
          (congrArg (RecordKeys.Mutable.mk m2.tree (shadowDB m2.db)) hbnd2.symm)
    have htimeEq : (RecordKeys.writeAll (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩
          ((a :: rest).map (fun x => (x.line.ticket, some ⟨(cLo, cHi), ⟨u, x.lo, x.hi⟩⟩)))).time =
        (RecordKeys.write (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ a.line.ticket (some tg)).time +
        (RecordKeys.writeAll (costHeap D) point ⟨m2.tree, shadowDB m2.db, m2.bounds⟩
          (rest.map (fun x => (x.line.ticket, some ⟨(cLo, cHi), ⟨u, x.lo, x.hi⟩⟩)))).time + 1 := by
      simp only [List.map_cons, RecordKeys.writeAll, Sentinels.Symbolic.walk]
      change (RecordKeys.write (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ a.line.ticket (some tg)).time +
        (Sentinels.Symbolic.walk (fun s (e : RecordKeys.Edit) => RecordKeys.write (costHeap D) point s e.1 e.2)
          (RecordKeys.write (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ a.line.ticket (some tg)).ret.data _).time + 1 = _
      rw [hstEq]
    have hwrPos : 1 ≤ (RecordKeys.write (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ a.line.ticket (some tg)).time := by
      dsimp only [RecordKeys.write]; omega
    have hresEq : (RecordKeys.writeAll hp.toVerticalHeap point m
          ((a :: rest).map (fun x => (x.line.ticket, some ⟨(cLo, cHi), ⟨u, x.lo, x.hi⟩⟩)))).ret.data =
        (RecordKeys.writeAll hp.toVerticalHeap point m2
          (rest.map (fun x => (x.line.ticket, some ⟨(cLo, cHi), ⟨u, x.lo, x.hi⟩⟩)))).ret.data := rfl
    have hs3Sz : (s2.put (nR S 10) (if s2.reg (nR S 16) = .nil then .scalar 1 else .nil)).size = s2.size := rfl
    refine ⟨t, owned', slot', _,
      htot.mono le_rfl (by dsimp only [List.length_cons]; rw [hnf2]; omega),
      hth, hdis', by rw [hresEq]; exact hn',
      hnf'.trans hnf2, foot.trans foot', iso',
      ⟨post.tree, post.valid, post.bounds, by
        simp only [List.map_cons, RecordKeys.writeAll, Sentinels.Symbolic.walk]
        rw [hstEq]
        exact post.shadow⟩, by simp only [List.length_cons]; omega, ?_,
      fun k hk => (htkeep k hk).trans (hs3keep k (by rcases hk with rfl|rfl|rfl|rfl <;> omega))⟩
    rw [htimeEq, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have hmulW : polyNavRate S * (RecordKeys.write (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ a.line.ticket (some tg)).time + 30 ≤
        (polyNavRate S + 30) * (RecordKeys.write (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ a.line.ticket (some tg)).time := by
      rw [Nat.add_mul]
      have : 30 ≤ 30 * (RecordKeys.write (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ a.line.ticket (some tg)).time := by omega
      omega
    have hposR : 30 ≤ polyNavRate S + 30 := by omega
    dsimp only [m2]
    omega

theorem safe_ownedChunk_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m rPtr uFb}
    {r : RecordKeys.Report} {fb : RecordKeys.Row}
    (s : Store (NavRegs S) 12) (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hn : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hval : BucketMemory.Valid hp.toVerticalHeap point m.db)
    (iso : PagesIsolated addr pgSlot owned resSet slot (rootNodes m.tree.root))
    (en : ∀ k ref i, e k ref i = .nil)
    (vb : validBounds tag lineSet m.bounds)
    (vroot : match m.tree.root with | .empty => True | .live h t => treeValidKeys tag h t)
    (vexts : ∀ v ∈ rootNodes m.tree.root,
      (∀ q ∈ (m.tree.extents v).lo.origin, q.Valid tag) ∧
      (∀ q ∈ (m.tree.extents v).hi.origin, q.Valid tag))
    (hfbV : fb.Valid tag) (hfb : PointAt12 frame uFb fb)
    {rs : List RecordKeys.Report}
    (hr : ReportListOwned12 tkAddr lineSet tag tickets frame (.ptr rPtr) (r :: rs))
    (r11 : s.reg (nR S 11) = .ptr rPtr) (r12 : s.reg (nR S 12) = rootW)
    (r18 : s.reg (nR S 18) = .ptr uFb) (r19 : s.reg (nR S 19) = .nil) :
    let z := RecordKeys.writeChunk hp.toVerticalHeap point m r
    let zC := RecordKeys.writeChunk (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ r
    ∃ t owned' slot' work,
      (polyNavWriteChunk S).Runs s t work
        (frame.keys.card + nonFleet owned resSet slot +
          fleetCap resSet slot + S.spaceC * (r.arcs.length + 1) + lineSet.card + 8) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
        resSet lineSet slot' rootW nodeArW lineArW nodeOrder lineOrder z.ret.data ∧
      nonFleet owned' resSet slot' = nonFleet owned resSet slot ∧
      WritesKept c loBnd hiBnd lineSet resSet slot slot' owned owned' ∧
      PagesIsolated addr pgSlot owned' resSet slot' (rootNodes m.tree.root) ∧
      SafePost hp point tag lineSet m z.ret.data zC.ret.data ∧
      fleetCap resSet slot' ≤ fleetCap resSet slot + S.spaceC * r.arcs.length ∧
      work + fleetCredit resSet slot' ≤
        fleetCredit resSet slot + (polyNavRate S + 30) * zC.time ∧
      (∀ k : Fin 20, k = 11 ∨ k = 12 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  obtain ⟨p, rRow, uRLo, uRHi, arcsW, _, he, hrRd, hr0, hr1, hr2, _, _, hRLo, hRHi, vRLo, vRHi, harcs, _⟩ := hr
  obtain rfl := Word.ptr.inj he
  have hsubF : ∀ j row, frame.lookup j = some row → s.heap.lookup j = some row := fun j row rd => by
    rw [hheap, Finmap.lookup_union_right (fun hm => hdis j hm (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd))), rd]
  have htkS : ∀ j row, tickets.lookup j = some row → s.heap.lookup j = some row := fun j row rd => by
    have h1 := hn.ticketsSub j row rd
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some h1)), h1]
  have hlkR : s.heap.lookup rPtr = some rRow := hsubF rPtr rRow hrRd
  let s1 := ((s.put (nR S 0) rootW).put (nR S 1) (.ptr uRLo)).put (nR S 2) (.ptr uRHi)
  have hev1 : (ops [.assignment (.copy (nR S 12) (nR S 0)),
         .read (nR S 11) 0 (nR S 1),
         .read (nR S 11) 1 (nR S 2)] : Script (NavRegs S) 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      r12, r11, hlkR, hr0, hr1, nR_ne (by decide : (11 : Fin 20) ≠ 0), nR_ne (by decide : (11 : Fin 20) ≠ 1), s1]
  have step1 := ((ops [.assignment (.copy (nR S 12) (nR S 0)),
         .read (nR S 11) 0 (nR S 1),
         .read (nR S 11) 1 (nR S 2)] : Script (NavRegs S) 12).sound (nR S 17) hev1).1
  have hcost1 : (ops [.assignment (.copy (nR S 12) (nR S 0)),
         .read (nR S 11) 0 (nR S 1),
         .read (nR S 11) 1 (nR S 2)] : Script (NavRegs S) 12).cost ≤ 6 := by simp [ops, Script.cost]
  have hs1keep : ∀ k : Fin 20, k = 11 ∨ k = 12 ∨ k = 18 ∨ k = 19 → s1.reg (nR S k) = s.reg (nR S k) := fun k hk => by
    have h2 : k ≠ 2 := by rintro rfl; omega
    have h1 : k ≠ 1 := by rintro rfl; omega
    have h0 : k ≠ 0 := by rintro rfl; omega
    simp [s1, Store.put, nR_ne h2, nR_ne h1, nR_ne h0]
  have hfbS : PointAt12 s1.heap uFb fb := by
    have ⟨r0, rd0, _⟩ := hfb
    refine hfb.mono ?_
    change frame.lookup uFb = s.heap.lookup uFb
    rw [hheap, Finmap.lookup_union_right (fun hm => hdis uFb hm (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd0)))]
  obtain ⟨s2, runLoc, hs2h, hs2_0, hs2keep⟩ :=
    polyNavLocate_runs S hfbV vRLo vRHi vroot s1 hheap hn.ticketsSub hn.tree
      (hRLo.toKeyAt12 hsubF htkS) (hRHi.toKeyAt12 hsubF htkS) hfbS
      (by simp [s1, Store.put, nR_ne (by decide : (0 : Fin 20) ≠ 2), nR_ne (by decide : (0 : Fin 20) ≠ 1)])
      (by simp [s1, Store.put, nR_ne (by decide : (1 : Fin 20) ≠ 2)])
      (by simp [s1, Store.put])
      ((hs1keep 18 (by omega)).trans r18) ((hs1keep 19 (by omega)).trans r19) m rfl
  have hs2k : ∀ k : Fin 20, k = 11 ∨ k = 12 ∨ k = 18 ∨ k = 19 → s2.reg (nR S k) = s.reg (nR S k) := fun k hk => by
    have h0 : k ≠ 0 := by rintro rfl; omega
    have h3 : k ≠ 3 := by rintro rfl; omega
    have h4 : k ≠ 4 := by rintro rfl; omega
    have h17 : k ≠ 17 := by rintro rfl; omega
    exact (hs2keep k h0 h3 h4 h17).trans (hs1keep k hk)
  have hs0Sz : s.size ≤ frame.keys.card + nonFleet owned resSet slot + fleetCap resSet slot := by
    change s.heap.keys.card ≤ _
    rw [hheap, union_card_of_disjoint hdis]; have := hn.bkt.owned_card_le; omega
  have hlocEq : RecordKeys.location ⟨m.tree, shadowDB m.db, m.bounds⟩ r.lo r.hi = RecordKeys.location m r.lo r.hi := rfl
  have hlocClk : (RecordKeys.location m r.lo r.hi).ret.clock ≤ (RecordKeys.location m r.lo r.hi).time :=
    location_clock_le_time m r.lo r.hi
  have hlocPos : 1 ≤ (RecordKeys.location m r.lo r.hi).time := by
    cases hrt : m.tree.root <;> simp [RecordKeys.location, hrt]
  cases hloc : (RecordKeys.location m r.lo r.hi).ret.data with
  | none =>
    have hbr : (Comparison.equal (nR S 0) (nR S 19)).target s2 = some true := by
      simp [Comparison.target, hs2_0, hloc, hs2k 19 (by omega), r19]
    have hrun : (polyNavWriteChunk S).Runs s s2 _ _ :=
      Routine.seq_runs (nR S 17) step1 (Routine.seq_runs (nR S 17) runLoc
        (Routine.branch_runs hbr (Routine.skip_runs s2)))
    have hR : 2 * cmpClock12 + 140 ≤ polyNavRate S + 30 := by dsimp [polyNavRate]; omega
    have hm1 := Nat.mul_le_mul_right (RecordKeys.location m r.lo r.hi).time hR
    have hm2 := Nat.mul_le_mul_left (2 * cmpClock12 + 140) hlocClk
    have hzc : (RecordKeys.writeChunk (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ r).time =
        (RecordKeys.location m r.lo r.hi).time + 1 := by
      simp [RecordKeys.writeChunk, hlocEq, hloc]
    have hRpos : 30 ≤ polyNavRate S + 30 := by omega
    refine ⟨s2, owned, slot, _,
      hrun.mono le_rfl (by have : s1.size = s.size := rfl; have : s2.size = s.size := congrArg (fun h : Rows 12 => h.keys.card) hs2h; omega),
      hs2h.trans hheap, hdis, by simpa [RecordKeys.writeChunk, hloc] using hn, rfl, .refl, iso,
      by simp only [RecordKeys.writeChunk, hlocEq, hloc]; exact ⟨rfl, hval, vb, rfl⟩, by omega,
      by rw [hzc, Nat.mul_add, Nat.mul_one]; omega, hs2k⟩
  | some u =>
    have huMem : u ∈ rootNodes m.tree.root := location_mem_rootNodes m r.lo r.hi hloc
    have hbr : (Comparison.equal (nR S 0) (nR S 19)).target s2 = some false := by
      simp [Comparison.target, hs2_0, hloc, hs2k 19 (by omega), r19]
    have hlkR2 : s2.heap.lookup rPtr = some rRow := hs2h.symm ▸ hlkR
    let s3 := (((s2.put (nR S 13) (.ptr (addr u))).put (nR S 14) (.ptr uRLo)).put
      (nR S 15) (.ptr uRHi)).put (nR S 16) arcsW
    have hev3 : (ops [.assignment (.copy (nR S 0) (nR S 13)),
           .read (nR S 11) 0 (nR S 14),
           .read (nR S 11) 1 (nR S 15),
           .read (nR S 11) 2 (nR S 16)] : Script (NavRegs S) 12).exec s2 = some s3 := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
        hs2_0, hloc, hs2k 11 (by omega), r11, hlkR2, hr0, hr1, hr2,
        nR_ne (by decide : (11 : Fin 20) ≠ 13), nR_ne (by decide : (11 : Fin 20) ≠ 14),
        nR_ne (by decide : (11 : Fin 20) ≠ 15), s3]
    have step3 := ((ops [.assignment (.copy (nR S 0) (nR S 13)),
           .read (nR S 11) 0 (nR S 14),
           .read (nR S 11) 1 (nR S 15),
           .read (nR S 11) 2 (nR S 16)] : Script (NavRegs S) 12).sound (nR S 17) hev3).1
    have hcost3 : (ops [.assignment (.copy (nR S 0) (nR S 13)),
           .read (nR S 11) 0 (nR S 14),
           .read (nR S 11) 1 (nR S 15),
           .read (nR S 11) 2 (nR S 16)] : Script (NavRegs S) 12).cost ≤ 8 := by simp [ops, Script.cost]
    have hs3keep : ∀ k : Fin 20, k = 11 ∨ k = 12 ∨ k = 18 ∨ k = 19 → s3.reg (nR S k) = s.reg (nR S k) := fun k hk => by
      have h16 : k ≠ 16 := by rintro rfl; omega
      have h15 : k ≠ 15 := by rintro rfl; omega
      have h14 : k ≠ 14 := by rintro rfl; omega
      have h13 : k ≠ 13 := by rintro rfl; omega
      have : s3.reg (nR S k) = s2.reg (nR S k) := by
        simp [s3, Store.put, nR_ne h16, nR_ne h15, nR_ne h14, nR_ne h13]
      exact this.trans (hs2k k hk)
    have step4 := setFlag_runs S (nR S 16) (nR S 19) (nR S 10) s3 ((hs3keep 19 (by omega)).trans r19)
    let s4 := s3.put (nR S 10) (if s3.reg (nR S 16) = .nil then .scalar 1 else .nil)
    have hs4keep : ∀ k : Fin 20, k = 11 ∨ k = 12 ∨ k = 18 ∨ k = 19 → s4.reg (nR S k) = s.reg (nR S k) := fun k hk => by
      have h10 : k ≠ 10 := by rintro rfl; omega
      exact (Function.update_of_ne (nR_ne h10) ..).trans (hs3keep k hk)
    have hs4_16 : s4.reg (nR S 16) = arcsW := by
      simp [s4, s3, Store.put, nR_ne (by decide : (16 : Fin 20) ≠ 10)]
    obtain ⟨t, owned', slot', wLoop, runLoop, hth, hdis', hn', hnf', foot', iso', post, hcap', hcred', htkeep⟩ :=
      safe_ownedArcLoop_runs S r.arcs s4 (hs2h.trans hheap) hdis hn hval iso en vb huMem hfbV hfb vexts hRLo hRHi vRLo vRHi
        (hs4_16.symm ▸ harcs) (by rw [hs4_16]; simp [s4, s3, Store.put])
        (by simp [s4, s3, Store.put, nR_ne (by decide : (13 : Fin 20) ≠ 10),
            nR_ne (by decide : (13 : Fin 20) ≠ 16), nR_ne (by decide : (13 : Fin 20) ≠ 15),
            nR_ne (by decide : (13 : Fin 20) ≠ 14)])
        (by simp [s4, s3, Store.put, nR_ne (by decide : (14 : Fin 20) ≠ 10),
            nR_ne (by decide : (14 : Fin 20) ≠ 16), nR_ne (by decide : (14 : Fin 20) ≠ 15)])
        (by simp [s4, s3, Store.put, nR_ne (by decide : (15 : Fin 20) ≠ 10),
            nR_ne (by decide : (15 : Fin 20) ≠ 16)])
        ((hs4keep 18 (by omega)).trans r18) ((hs4keep 19 (by omega)).trans r19)
    have hrun := Routine.seq_runs (nR S 17) step1 (Routine.seq_runs (nR S 17) runLoc
      (Routine.branch_runs (P := Routine.skip (NavRegs S) 12) hbr
        (Routine.seq_runs (nR S 17) step3 (Routine.seq_runs (nR S 17) step4 runLoop))))
    have hzc : (RecordKeys.writeChunk (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ r).time =
        (RecordKeys.location m r.lo r.hi).time + 3 * r.arcs.length +
        (RecordKeys.writeAll (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ (RecordKeys.edits r u)).time + 1 := by
      simp [RecordKeys.writeChunk, hlocEq, hloc]
    have hR : 2 * cmpClock12 + 140 ≤ polyNavRate S + 30 := by dsimp [polyNavRate]; omega
    have hm1 := Nat.mul_le_mul_right (RecordKeys.location m r.lo r.hi).time hR
    have hm2 := Nat.mul_le_mul_left (2 * cmpClock12 + 140) hlocClk
    have hRpos : 30 ≤ polyNavRate S + 30 := by omega
    have hs1Sz : s1.size = s.size := rfl
    have hs2Sz : s2.size = s.size := congrArg (fun h : Rows 12 => h.keys.card) hs2h
    have hs3Sz : s3.size = s2.size := rfl
    refine ⟨t, owned', slot', _,
      hrun.mono le_rfl (by omega),
      hth, hdis', by simpa [RecordKeys.writeChunk, hloc, RecordKeys.edits] using hn',
      hnf', foot', iso', by simpa [RecordKeys.writeChunk, hlocEq, hloc, RecordKeys.edits] using post,
      hcap', ?_, fun k hk => (htkeep k hk).trans (hs4keep k hk)⟩
    rw [hzc, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    dsimp only [RecordKeys.edits] at *
    omega

end DCH.Unified.Bootstrap.PolyNav
