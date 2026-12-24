module

public import DCH.Unified.Bootstrap.PolyNavPut
public import DCH.Unified.Bootstrap.PrimaryCallList
import all DCH.Unified.Bootstrap.PolyNav
import all DCH.Unified.Bootstrap.PolyNavSplit
public import DCH.Machine.Until
import Mathlib.Tactic

/-! Execution of the primary call stream. The call arena stays in the frame.
The navigation heap owns the tickets referenced by crossing keys. -/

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

/-! ### The footprint of a write

The fleet phase satisfies NonFleetKept. The subsequent key copies change two
permanent bound cells outside the registry. Record these exceptions explicitly. -/

structure WritesKept {S : PhysSecondary hp X} (c : Registry.Native.Directory)
    (lo hi : ℕ → ℕ) (lines res : Finset ℕ) (a b : ℕ → Slot S) (o p : Rows 12) : Prop where
  keys : p.keys \ fleetKeys res b = o.keys \ fleetKeys res a
  headers : ∀ r ∈ res, (b r).header = (a r).header
  lookup : ∀ j, j ∈ o.keys \ fleetKeys res a → j ∉ c.areaAll →
    (∀ i ∈ lines, j ≠ lo i ∧ j ≠ hi i) → p.lookup j = o.lookup j

theorem WritesKept.refl {S : PhysSecondary hp X} {c lo hi lines res a o} :
    WritesKept (S := S) c lo hi lines res a a o o :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem WritesKept.trans {S : PhysSecondary hp X} {c lo hi lines res a b d o p q}
    (h : WritesKept (S := S) c lo hi lines res a b o p)
    (k : WritesKept c lo hi lines res b d p q) : WritesKept c lo hi lines res a d o q :=
  ⟨k.keys.trans h.keys, fun r hr => (k.headers r hr).trans (h.headers r hr),
    fun j hj ha hb => (k.lookup j (h.keys.symm ▸ hj) ha hb).trans (h.lookup j hj ha hb)⟩

/-- The read-only part of structural memory excludes the line-bound records.
This is a logical projection of the heap, with no machine deallocation. -/
def outsideBounds (lo hi : ℕ → ℕ) (lines : Finset ℕ) (o : Rows 12) :=
  Arena.clearedRows o (lines.toList.flatMap fun i => [lo i, hi i])

theorem WritesKept.nonFleetKept {S : PhysSecondary hp X} {c lo hi lines res a b o p}
    (h : WritesKept (S := S) c lo hi lines res a b o p) :
    NonFleetKept c res a b (outsideBounds lo hi lines o) (outsideBounds lo hi lines p) := by
  have comm : ∀ (x y z : Finset ℕ), (x \ y) \ z = (x \ z) \ y := by
    intro x y z; ext i; simp only [Finset.mem_sdiff]; tauto
  refine ⟨?_, ?_, h.headers⟩
  · unfold outsideBounds
    rw [Arena.clearedRows_keys, Arena.clearedRows_keys, comm, h.keys, comm]
  · intro j hj ha
    unfold outsideBounds at *
    rw [Arena.clearedRows_keys] at hj
    obtain ⟨hm, hf⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨ho, hout⟩ := Finset.mem_sdiff.mp hm
    have ne : ∀ i ∈ lines, j ≠ lo i ∧ j ≠ hi i := by
      intro i hi'
      have hnot : j ∉ [lo i, hi i] := fun hj' => hout (List.mem_toFinset.mpr
        (List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr hi', hj'⟩))
      simpa using hnot
    rw [Arena.clearedRows_lookup, Arena.clearedRows_lookup, h.lookup j (Finset.mem_sdiff.mpr ⟨ho, hf⟩) ha ne]

/-- The full heap satisfies the fleet-only contract when bound rows agree. -/
theorem WritesKept.of_same_bounds {S : PhysSecondary hp X} {c lo hi lines res a b o p}
    (h : WritesKept (S := S) c lo hi lines res a b o p)
    (same : ∀ i ∈ lines, p.lookup (lo i) = o.lookup (lo i) ∧ p.lookup (hi i) = o.lookup (hi i)) :
    NonFleetKept c res a b o p := by
  refine ⟨h.keys, ?_, h.headers⟩
  intro j hj ha
  by_cases eq : ∃ i ∈ lines, j = lo i ∨ j = hi i
  · obtain ⟨i, hm, rfl | rfl⟩ := eq
    · exact (same i hm).1
    · exact (same i hm).2
  · exact h.lookup j hj ha (fun i hm => ⟨fun e => eq ⟨i, hm, .inl e⟩, fun e => eq ⟨i, hm, .inr e⟩⟩)

private theorem isolated_key {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      rootW nodeArW lineArW nodeOrder lineOrder m} {o : Rows 12} {j r k}
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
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

/-- Strengthening of the single-write execution proof. Arc keys resolve in the
combined heap and the intermediate fleet-only footprint is retained. -/
private theorem writeOwned_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m i}
    {d : Option RecordKeys.Target} {fb : RecordKeys.Row} {uALo uAHi uCLo uCHi uFb : ℕ}
    (s : Store (NavRegs S) 12) (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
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
      NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
        resSet lineSet slot' rootW nodeArW lineArW nodeOrder lineOrder z.ret.data ∧
      nonFleet owned' resSet slot' = nonFleet owned resSet slot ∧
      WritesKept c loBnd hiBnd lineSet resSet slot slot' owned owned' ∧
      PagesIsolated addr pgSlot owned' resSet slot' (rootNodes m.tree.root) ∧
      work + fleetCredit resSet slot' ≤
        fleetCredit resSet slot +
          polyNavRate S * (RecordKeys.write (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ i d).time ∧
      (∀ k : Fin 20, (11 ≤ k.val ∧ k.val ≤ 16) ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  -- Step 1: `writeLoadOwners`
  have hdNode : ∀ tg, d = some tg → tg.placement.node ∈ rootNodes m.tree.root := fun tg htg => by
    subst htg; exact hd.1
  obtain ⟨s1, run1, hs1h, hs1_6, hs1_7, hs1keep⟩ :=
    writeLoadOwners_runs S s hheap hn hiMem hdNode r0 r1 r19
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
  -- Step 2: `writeAdjust`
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
      NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned2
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
        -- `navCallPlace`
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
          polyPlace_runs S (RegisterMap.gather (embFl S) s1a) (hs1h.trans hheap) hdis hn.bkt hval hown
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
          -- `fleetCap` sums `S.spaceC * (1 + history)` over `resSet = nodes.image addr`
          have hsum : ∀ (st1 st2 : BucketMemory.State V) (sl1 sl2 : ℕ → Slot S),
              BucketRep S c e addr point owned resSet sl1 st1 →
              BucketRep S c e addr point owned2 resSet sl2 st2 →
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
          writeTestFits_runs S s1 (hs1h.trans hheap) hn hfbV vALo vAHi (vexts u huMem).1 (vexts u huMem).2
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
          -- Step 2a: `navCallErase`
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
            polyErase_runs S (RegisterMap.gather (embFl S) sEr0) (hs1fh.trans (hs1h.trans hheap)) hdis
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
          -- Step 2b: `navCallPlace`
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
            polyPlace_runs S (RegisterMap.gather (embFl S) sPl0) htErh hdisEr hbktEr hvalEr.1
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
  -- Step 3: `navCallEditHome` (`BucketMemory.editHome`)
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
    polyEditHome_runs S (RegisterMap.gather (embFl S) s2a) hs2h hdis2 hn2.bkt ((hn.liveLines i).mpr hiMem)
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
  -- Step 4: `tidy` (`polyRepair` if `m.db.links.actual.owner i = some u`)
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
      NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned4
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
        polyRepair_runs S (RegisterMap.gather (embFl S) s3a) htEhh hdis3 hbkt3 hval3 huLive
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
          -- `clean` only updates active buckets whose canonical owner is in `c.nodes.live`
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
  -- Step 5: `writeUpdateBounds` (in-place overwrite of `loBnd i` and `hiBnd i`)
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
  have iso4 := PagesIsolated.of_nonFleetKept (navRep_toStructInv hn) hn4.bkt kept en iso
  have hstep5 : ∃ t owned5 wBnd,
      (writeUpdateBounds S).Runs s4 t wBnd s4.size ∧
      t.heap = owned5 ∪ frame ∧ owned5.Disjoint frame ∧
      NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned5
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
        isolated_key (m := { m with db := dbTidy }) hn4 (isolated_key (m := { m with db := dbTidy }) hn4 iso4 hkLoOwn) hkHiOwn, by omega,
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
        isolated_key (m := { m with db := dbTidy }) hn4 (isolated_key (m := { m with db := dbTidy }) hn4 iso4 hkLoOwn) hkHiOwn, by omega,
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

def validBounds (tag : Point → ℕ) (lines : Finset ℕ) (b : RecordKeys.Bounds) : Prop :=
  ∀ i ∈ lines, (∀ q ∈ (b i).1.origin, q.Valid tag) ∧ (∀ q ∈ (b i).2.origin, q.Valid tag)

def costState (m : RecordKeys.Mutable V) : RecordKeys.Mutable (Finset Point × ℕ) :=
  ⟨m.tree, shadowDB m.db, m.bounds⟩

private structure WritePost (hp : Parametric.Heap V D) (point : ℕ → Point)
    (tag : Point → ℕ) (lines : Finset ℕ) (m n : RecordKeys.Mutable V)
    (z : RecordKeys.Mutable (Finset Point × ℕ)) : Prop where
  tree : n.tree = m.tree
  valid : BucketMemory.Valid hp.toVerticalHeap point n.db
  bounds : validBounds tag lines n.bounds
  shadow : z = costState n

/-! ### Chunk execution with ticket references in the navigation heap -/
private theorem ownedArcLoop_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m u uRLo uRHi uFb}
    {cLo cHi : RecordKeys.Key} {fb : RecordKeys.Row}
    (arcs : List RecordKeys.Arc)
    (s : Store (NavRegs S) 12) (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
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
      NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
        resSet lineSet slot' rootW nodeArW lineArW nodeOrder lineOrder z.ret.data ∧
      nonFleet owned' resSet slot' = nonFleet owned resSet slot ∧
      WritesKept c loBnd hiBnd lineSet resSet slot slot' owned owned' ∧
      PagesIsolated addr pgSlot owned' resSet slot' (rootNodes m.tree.root) ∧
      WritePost hp point tag lineSet m z.ret.data zC.ret.data ∧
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
      writeOwned_runs S (d := some tg) (i := a.line.ticket) s1 hheap hdis hn hval iso en hiMem hfbV hfbS1 vexts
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
      fleetCap_write_le hn hn2 hval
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
      | some v => exact actual_count_le_lines hn hval v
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

private theorem ownedChunk_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m rPtr uFb}
    {r : RecordKeys.Report} {fb : RecordKeys.Row}
    (s : Store (NavRegs S) 12) (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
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
      NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
        resSet lineSet slot' rootW nodeArW lineArW nodeOrder lineOrder z.ret.data ∧
      nonFleet owned' resSet slot' = nonFleet owned resSet slot ∧
      WritesKept c loBnd hiBnd lineSet resSet slot slot' owned owned' ∧
      PagesIsolated addr pgSlot owned' resSet slot' (rootNodes m.tree.root) ∧
      WritePost hp point tag lineSet m z.ret.data zC.ret.data ∧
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
  -- Step 1: load `rootW, uRLo, uRHi` into `nR 0, 1, 2`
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
  -- Step 2: `polyNavLocate S`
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
  -- Step 3: branch on `nR 0 = .nil`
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
      ownedArcLoop_runs S r.arcs s4 (hs2h.trans hheap) hdis hn hval iso en vb huMem hfbV hfb vexts hRLo hRHi vRLo vRHi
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

/-! ### Framed execution and composition

The four list cursors, degree, fallback point, node head, root, nil and call pool head live
above the insertion bank. Subroutines may use every register below this bank. -/

structure RunContext where
  point : ℕ → Point
  tag : Point → ℕ
  tickets : Rows 12
  frame : Rows 12
  lines : Finset ℕ
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  tk : ℕ → ℕ
  poolHead : Word
  lineHead : Word
  lineOrder : List ℕ
  fallback : ℕ
  fb : RecordKeys.Row
  degree : ℕ
  positive : 1 ≤ degree
  valid : fb.Valid tag
  atFb : PointAt12 frame fallback fb

structure RunLayout where
  c : Registry.Native.Directory
  e : Registry.Native.Extra
  addr : ℕ → ℕ
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  pg : ℕ → PageSlot
  res : Finset ℕ
  root : Word
  nodes : Word
  order : List ℕ

structure RunImage (S : PhysSecondary hp X) where
  l : RunLayout
  owned : Rows 12
  slot : ℕ → Slot S

structure Cursors where
  call : Word
  gone : Word
  reports : Word
  keys : Word

abbrev RunRegs (S : PhysSecondary hp X) := NavRegs S + 4 + 10
abbrev RunStore (S : PhysSecondary hp X) := Store (RunRegs S) 12
abbrev Program (S : PhysSecondary hp X) := Routine (RunRegs S) 12

def port (S : PhysSecondary hp X) (i : Fin 10) : Fin (RunRegs S) := Fin.natAdd (NavRegs S + 4) i
def insBank (S : PhysSecondary hp X) : Fin (NavRegs S + 4) ↪ Fin (RunRegs S) := Fin.castAddEmb 10
def navBank (S : PhysSecondary hp X) := (embNav S).trans (insBank S)
def rr (S : PhysSecondary hp X) (i : Fin 20) := navBank S (nR S i)

variable {S : PhysSecondary hp X}

private theorem port_ne (S : PhysSecondary hp X) (i j) : port S i ≠ insBank S j := by
  intro h
  have := congrArg Fin.val h
  simp [port, insBank] at this
  omega

@[local simp] private theorem port_eq (i j) : port S i = port S j ↔ i = j := by
  simp [port, Fin.ext_iff]

@[local simp] private theorem rr_eq (i j) : rr S i = rr S j ↔ i = j := by
  simp [rr, nR_eq_iff]

@[local simp] private theorem port_rr (i j) : port S i ≠ rr S j := port_ne S i _
@[local simp] private theorem rr_port (i j) : rr S i ≠ port S j := (port_rr j i).symm

def RunImage.nf (a : RunImage S) := nonFleet a.owned a.l.res a.slot
def RunImage.cap (a : RunImage S) := fleetCap a.l.res a.slot
def RunImage.credit (a : RunImage S) := fleetCredit a.l.res a.slot
/-- Capacity due to history alone. New empty nodes are accounted for by the final structural size. -/
def RunImage.reserve (a : RunImage S) := a.cap - S.spaceC * a.l.res.card

structure RunInv (E : RunContext) (a : RunImage S) (m : RecordKeys.Mutable V)
    (s : RunStore S) (h : Cursors) : Prop where
  heap : s.heap = a.owned ∪ E.frame
  dis : a.owned.Disjoint E.frame
  nav : NavRep S a.l.c a.l.e a.l.addr a.l.lo a.l.hi E.lo E.hi E.tk a.l.pg E.point E.tag E.tickets
    a.owned a.l.res E.lines a.slot a.l.root a.l.nodes E.lineHead a.l.order E.lineOrder m
  linked : rootPageLinked m.tree.root
  keys : match m.tree.root with | .empty => True | .live k t => treeValidKeys E.tag k t
  isolated : PagesIsolated a.l.addr a.l.pg a.owned a.l.res a.slot (rootNodes m.tree.root)
  extra : ∀ k ref i, a.l.e k ref i = .nil
  valid : BucketMemory.Valid hp.toVerticalHeap E.point m.db
  bounds : validBounds E.tag E.lines m.bounds
  call : s.reg (port S 0) = h.call
  gone : s.reg (port S 1) = h.gone
  reports : s.reg (port S 2) = h.reports
  cursor : s.reg (port S 3) = h.keys
  degree : s.reg (port S 4) = .scalar (E.degree : ℝ)
  fb : s.reg (port S 5) = .ptr E.fallback
  nodes : s.reg (port S 6) = a.l.nodes
  root : s.reg (port S 7) = a.l.root
  nil : s.reg (port S 8) = .nil
  pool : s.reg (port S 9) = E.poolHead

variable {E : RunContext} {a b d : RunImage S} {s t u : RunStore S}
  {m : RecordKeys.Mutable V} {h : Cursors}

theorem RunInv.card (I : RunInv E a m s h) : a.l.res.card = (rootNodes m.tree.root).toFinset.card := by
  rw [I.nav.resEq]
  exact Finset.card_image_of_injOn (fun x hx y hy eq => I.nav.bkt.pageInj x y
    ((I.nav.liveHeads x).mpr (List.mem_toFinset.mp hx)) ((I.nav.liveHeads y).mpr (List.mem_toFinset.mp hy)) eq)

theorem RunInv.capacity (I : RunInv E a m s h) :
    a.cap = a.reserve + S.spaceC * a.l.res.card := by
  have he := fleetCap_eq_history I.nav.bkt _ I.nav.resEq
    (fun x hx => (I.nav.liveHeads x).mpr (List.mem_toFinset.mp hx))
  unfold RunImage.reserve RunImage.cap
  rw [he, I.card]; omega

private theorem RunInv.size (I : RunInv E a m s h) :
    s.size ≤ E.frame.keys.card + a.nf + a.cap := by
  change s.heap.keys.card ≤ _
  rw [I.heap, union_card_of_disjoint I.dis]
  have : a.owned.keys.card ≤ a.nf + a.cap := I.nav.bkt.owned_card_le
  omega

private theorem RunInv.lookup (I : RunInv E a m s h) {j row} (rd : E.frame.lookup j = some row) :
    s.heap.lookup j = some row := by
  rw [I.heap, Finmap.lookup_union_right (fun hm => I.dis j hm (Finmap.mem_of_lookup_eq_some rd)), rd]

private theorem RunInv.ticket (I : RunInv E a m s h) {i} (hi : i ∈ E.lines) :
    ∃ row, s.heap.lookup (E.tk i) = some row ∧ row 6 = .ptr (a.l.c.nodes.address (.line i)) := by
  obtain ⟨_, _, _, _, row, rd, h6⟩ := I.nav.lineBounds i hi
  exact ⟨row, by rw [I.heap, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd], h6⟩

private theorem RunInv.count (I : RunInv E a m s h) (i : ℕ) :
    (m.db.links.actual.owner i).elim 0 (fun v => m.db.links.actual.count v) ≤ E.lines.card := by
  cases m.db.links.actual.owner i with
  | none => exact Nat.zero_le _
  | some v => exact actual_count_le_lines I.nav I.valid v

private theorem RunInv.extents (I : RunInv E a m s h) :
    ∀ v ∈ rootNodes m.tree.root, (∀ q ∈ (m.tree.extents v).lo.origin, q.Valid E.tag) ∧
      (∀ q ∈ (m.tree.extents v).hi.origin, q.Valid E.tag) := by
  have ht := I.nav.tree
  have hv := I.keys
  cases hr : m.tree.root with
  | empty => simp [rootNodes]
  | live k tr =>
    rw [hr] at ht hv
    change treeValidKeys E.tag k tr at hv
    have hw := ht.2
    change ∀ v ∈ treeNodes k tr, _
    clear ht hr
    induction k with
    | zero =>
      intro v hmem
      obtain rfl := List.mem_singleton.mp hmem
      rw [hw.2.2]; exact ⟨hv, hv⟩
    | succ k ih =>
      intro v hmem
      rcases List.mem_cons.mp hmem with rfl | hm
      · rw [hw.2.2.1]
        have hvp := hv.1
        simp only [RecordKeys.self, RecordKeys.entry]
        cases hdir : tr.2.dir <;> rw [hdir] at hvp
        · exact hvp
        · exact ⟨hvp.1, hvp.2.1⟩
      · obtain ⟨ch, hc, hch⟩ := List.mem_flatMap.mp hm
        exact ih ch.data (hv.2 ch hc) (hw.2.2.2.2.2 ch hc).2.2 v hch

def runPeak (E : RunContext) (a b : RunImage S) (arcs : ℕ) :=
  E.frame.keys.card + (2 * S.spaceC + 9) * b.nf + a.reserve + S.spaceC * arcs +
    E.lines.card + S.spaceC + 100

/-- A compositional work and peak-space certificate. -/
structure RunBound (E : RunContext) (P : Program S) (s : RunStore S) (a : RunImage S)
    (t : RunStore S) (b : RunImage S) (budget arcs : ℕ) : Prop where
  growth : a.nf ≤ b.nf
  history : b.reserve ≤ a.reserve + S.spaceC * arcs
  exec : ∃ work, P.Runs s t work (runPeak E a b arcs) ∧ work + b.credit ≤ a.credit + budget

variable {P Q : Program S} {k l x y : ℕ}

private theorem peak_le (I : RunInv E a m s h) (hg : a.nf ≤ b.nf) (x : ℕ) :
    E.frame.keys.card + (S.spaceC + 9) * b.nf + a.cap + S.spaceC * x +
      E.lines.card + S.spaceC + 100 ≤ runPeak E a b x := by
  have hn : a.l.res.card ≤ a.nf := I.card.symm ▸ liveNodes_card_le_nonFleet I.nav
  have hm := Nat.mul_le_mul_left S.spaceC (hn.trans hg)
  unfold runPeak
  rw [I.capacity, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
  omega

private theorem RunInv.peak (I : RunInv E a m s h) : s.size ≤ runPeak E a a 0 := by
  have h1 := peak_le I le_rfl 0
  have h2 := I.size
  rw [Nat.add_mul] at h1
  omega

theorem RunBound.mono (r : RunBound E P s a t b k x) (hk : k ≤ l) :
    RunBound E P s a t b l x := by
  obtain ⟨w, run, hw⟩ := r.exec
  exact ⟨r.growth, r.history, w, run, by omega⟩

private theorem chainPeak (r : RunBound E P s a t b k x) (q : RunBound E Q t b u d l y) :
    max (runPeak E a b x) (runPeak E b d y) ≤ runPeak E a d (x + y) := by
  have hm := Nat.mul_le_mul_left (2 * S.spaceC + 9) q.growth
  have hh := r.history
  unfold runPeak
  rw [Nat.mul_add]
  omega

private theorem RunBound.seq (r : RunBound E P s a t b k x) (q : RunBound E Q t b u d l y)
    {n z : ℕ} (hw : k + 1 + l ≤ n) (hz : x + y = z) :
    RunBound E (.seq (port S 8) P Q) s a u d n z := by
  subst z
  obtain ⟨w, p, hp⟩ := r.exec
  obtain ⟨v, f, hf⟩ := q.exec
  exact ⟨r.growth.trans q.growth, by rw [Nat.mul_add]; have := r.history; have := q.history; omega,
    _, (Routine.seq_runs _ p f).mono le_rfl (chainPeak r q), by omega⟩

private theorem RunBound.loop (r : RunBound E P s a t b k x) {test : Comparison (RunRegs S)}
    (q : RunBound E (.repeatUntil test (port S 8) P) t b u d l y)
    (go : test.target s = some false) {n z : ℕ} (hw : k + 2 + l ≤ n) (hz : x + y = z) :
    RunBound E (.repeatUntil test (port S 8) P) s a u d n z := by
  subst z
  obtain ⟨w, p, hp⟩ := r.exec
  obtain ⟨v, f, hf⟩ := q.exec
  exact ⟨r.growth.trans q.growth, by rw [Nat.mul_add]; have := r.history; have := q.history; omega,
    _, (Routine.until_step go p f).mono le_rfl (by
      apply le_trans _ (chainPeak r q)
      exact max_le_max (max_le p.input_size le_rfl) (max_le f.input_size le_rfl)), by omega⟩

private theorem RunInv.done (I : RunInv E a m s h) {test : Comparison (RunRegs S)}
    (stop : test.target s = some true) (hk : 1 ≤ k) :
    RunBound E (.repeatUntil test (port S 8) P) s a s a k 0 :=
  ⟨le_rfl, by simp, 1, (Routine.until_done stop).mono le_rfl I.peak, by omega⟩

private theorem RunInv.script (I : RunInv E a m s h) {p : Script (RunRegs S) 12}
    (ev : p.exec s = some t) (cost : p.cost ≤ k) :
    RunBound E (p.code (port S 8)) s a t a k 0 :=
  ⟨le_rfl, by simp, _, ((p.sound _ ev).1).mono le_rfl I.peak, by omega⟩

private theorem RunInv.regs (I : RunInv E a m s h) {h' : Cursors} (he : t.heap = s.heap)
    (c : t.reg (port S 0) = h'.call) (g : t.reg (port S 1) = h'.gone)
    (r : t.reg (port S 2) = h'.reports) (k : t.reg (port S 3) = h'.keys)
    (keep : ∀ i : Fin 10, 4 ≤ i.val → t.reg (port S i) = s.reg (port S i)) :
    RunInv E a m t h' :=
  ⟨he.trans I.heap, I.dis, I.nav, I.linked, I.keys, I.isolated, I.extra, I.valid, I.bounds,
    c, g, r, k, (keep 4 (by decide)).trans I.degree, (keep 5 (by decide)).trans I.fb,
    (keep 6 (by decide)).trans I.nodes, (keep 7 (by decide)).trans I.root, (keep 8 (by decide)).trans I.nil,
    (keep 9 (by decide)).trans I.pool⟩

private theorem RunInv.low (I : RunInv E a m s h) (he : t.heap = s.heap)
    (keep : ∀ i, t.reg (port S i) = s.reg (port S i)) : RunInv E a m t h :=
  I.regs he ((keep 0).trans I.call) ((keep 1).trans I.gone) ((keep 2).trans I.reports)
    ((keep 3).trans I.cursor) (fun i _ => keep i)

private theorem liftNav (P : Routine (NavRegs S) 12) (s : RunStore S)
    {t0 : Store (NavRegs S) 12} (run : P.Runs ⟨s.reg ∘ navBank S, s.heap⟩ t0 k x) :
    ∃ t, (RegisterMap.program P (navBank S)).Runs s t k x ∧ t.heap = t0.heap ∧
      ∀ i, t.reg (port S i) = s.reg (port S i) := by
  obtain ⟨t, r, e, _, out⟩ := regMap_emb_runs P (navBank S) s run
  exact ⟨t, r, e, fun i => out _ (fun ⟨j, hj⟩ => port_ne S i (embNav S j) hj.symm)⟩

def listRate (S : PhysSecondary hp X) := insertKeyRate S + 100
def runRate (S : PhysSecondary hp X) := listRate S + 100
def runConst (_S : PhysSecondary hp X) : ℕ := 1

private theorem rate_min (S : PhysSecondary hp X) : 100 ≤ listRate S := by unfold listRate; omega

private theorem splits_post (hp : Parametric.Heap V D) (point : ℕ → Point) (db : BucketMemory.State V)
    (v : BucketMemory.Valid hp.toVerticalHeap point db) (b : RecordKeys.Bounds) (es : List RecordKeys.Event) :
    let z := RecordKeys.splits hp.toVerticalHeap point b db es
    BucketMemory.Valid hp.toVerticalHeap point z.ret.data ∧
    (RecordKeys.splits (costHeap D) point b (shadowDB db) es).ret.data = shadowDB z.ret.data := by
  induction es with
  | nil => exact ⟨v, rfl⟩
  | cons ev es ih =>
    simp only [RecordKeys.splits, ih.2]
    exact ⟨split_valid_db point b _ ih.1 ev, (shadowDB_split point b _ ih.1 ev).symm⟩

/-! ### Endpoint insertion -/

def loadKey (S : PhysSecondary hp X) (f : Fin 12) : Script (RunRegs S) 12 :=
  ops [.assignment (.copy (port S 6) (rr S 5)), .assignment (.copy (port S 4) (rr S 9)),
       .read (port S 3) f (rr S 10), .assignment (.copy (port S 7) (rr S 15)),
       .assignment (.copy (port S 5) (rr S 18)), .assignment (.clear (rr S 19))]

def saveKey (S : PhysSecondary hp X) : Script (RunRegs S) 12 :=
  ops [.assignment (.copy (rr S 5) (port S 6)), .assignment (.copy (rr S 15) (port S 7))]

def keyStep (S : PhysSecondary hp X) (f : Fin 12) : Program S :=
  .seq (port S 8) ((loadKey S f).code (port S 8))
    (.seq (port S 8) (RegisterMap.program (polyNavInsertKey S) (insBank S)) ((saveKey S).code (port S 8)))

private theorem keyStep_runs (I : RunInv E a m s h) {p row j} {key : RecordKeys.Key}
    (f : Fin 12) (cur : h.keys = .ptr p) (rd : E.frame.lookup p = some row)
    (rf : row f = .ptr j) (own : KeyOwned12 E.tickets E.frame j key)
    (valid : ∀ q ∈ key.origin, q.Valid E.tag) :
    let z := RecordKeys.insertKey hp.toVerticalHeap E.point E.degree m key
    let zC := RecordKeys.insertKey (costHeap D) E.point E.degree (costState m) key
    ∃ t b, RunInv E b z.ret.data t h ∧ zC.ret.data = costState z.ret.data ∧
      RunBound E (keyStep S f) s a t b (insertKeyRate S * zC.time + 20) 0 := by
  let s1 := (((((s.put (rr S 5) a.l.nodes).put (rr S 9) (.scalar E.degree)).put
    (rr S 10) (.ptr j)).put (rr S 15) a.l.root).put (rr S 18) (.ptr E.fallback)).put (rr S 19) .nil
  have ev : (loadKey S f).exec s = some s1 := by
    simp [loadKey, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, I.nodes, I.degree,
      I.cursor, cur, I.lookup rd, rf, I.root, I.fb, s1]
  have st := ((loadKey S f).sound (port S 8) ev).1
  obtain ⟨u, c, e, addr, lo, hi, pg, o, res, sl, root, nodes, ord, w, r, he, hd, hn, hl, hv, iso,
    en, ng, _, cap, credit, r5, r15, _⟩ :=
    polyNavInsertKey_balance_runs S ⟨s1.reg ∘ insBank S, s1.heap⟩ I.heap I.dis I.nav I.valid I.linked
      I.keys I.isolated I.extra I.bounds E.positive own valid E.atFb E.valid
      (by change s1.reg (rr S 5) = _; simp [s1, Store.put])
      (by change s1.reg (rr S 9) = _; simp [s1, Store.put])
      (by change s1.reg (rr S 10) = _; simp [s1, Store.put])
      (by change s1.reg (rr S 15) = _; simp [s1, Store.put])
      (by change s1.reg (rr S 18) = _; simp [s1, Store.put]) (by change s1.reg (rr S 19) = _; simp [s1, Store.put])
  obtain ⟨s2, st2, h2, emb, outside⟩ := regMap_emb_runs _ (insBank S) s1 r
  have keep : ∀ i, s2.reg (port S i) = s.reg (port S i) := fun i =>
    (outside _ (fun ⟨j, hj⟩ => port_ne S i j hj.symm)).trans (by simp [s1, Store.put])
  have h5 : s2.reg (rr S 5) = nodes := (emb _).trans r5
  have h15 : s2.reg (rr S 15) = root := (emb _).trans r15
  let t := (s2.put (port S 6) nodes).put (port S 7) root
  have ev2 : (saveKey S).exec s2 = some t := by
    simp [saveKey, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, h5, h15, t]
  let b : RunImage S := ⟨⟨c, e, addr, lo, hi, pg, res, root, nodes, ord⟩, o, sl⟩
  let z := RecordKeys.insertKey hp.toVerticalHeap E.point E.degree m key
  have post := splits_post hp E.point m.db I.valid m.bounds (RecordKeys.put E.degree key m.tree).ret.events
  have J : RunInv E b z.ret.data t h := by
    refine ⟨h2.trans he, hd, hn, hl, hv, iso, en, post.1, I.bounds, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [t, Store.put, keep, I.call, I.gone, I.reports, I.cursor, I.degree, I.fb, I.nil, I.pool, b]
  refine ⟨t, b, J, congrArg (fun db => RecordKeys.Mutable.mk z.ret.data.tree db m.bounds) post.2,
    ng, ?_, _, (Routine.seq_runs (port S 8) st (Routine.seq_runs (port S 8) st2
      ((saveKey S).sound (port S 8) ev2).1)).mono le_rfl ?_, ?_⟩
  · have hc : b.cap + S.spaceC * a.l.res.card ≤ a.cap + S.spaceC * b.l.res.card := by
      rw [I.card, J.card]; exact cap
    rw [J.capacity, I.capacity] at hc
    omega
  · have pk := peak_le I (b := b) ng 0
    change max s.size (max (E.frame.keys.card + (S.spaceC + 9) * b.nf + a.cap +
      E.lines.card + S.spaceC + 100) s2.size) ≤ _
    have sz : s2.size ≤ E.frame.keys.card + (S.spaceC + 9) * b.nf + a.cap +
      E.lines.card + S.spaceC + 100 := st2.output_size
    have sz0 := I.size
    have ng' : a.nf ≤ b.nf := ng
    rw [Nat.add_mul] at pk ⊢
    rw [Nat.add_mul] at sz
    omega
  · have h1 : (loadKey S f).cost ≤ 12 := by simp [loadKey, ops, Script.cost]
    have h2' : (saveKey S).cost ≤ 4 := by simp [saveKey, ops, Script.cost]
    change _ + fleetCredit res sl ≤ fleetCredit a.l.res a.slot + _
    unfold costState
    omega

def advance (S : PhysSecondary hp X) (i : Fin 10) (f : Fin 12) : Program S :=
  (ops [.read (port S i) f (port S i)] : Script (RunRegs S) 12).code (port S 8)

private theorem advance_runs (I : RunInv E a m s h) (i : Fin 10) (f : Fin 12)
    {p row} (cur : s.reg (port S i) = .ptr p) (rd : E.frame.lookup p = some row) :
    RunBound E (advance S i f) s a (s.put (port S i) (row f)) a 2 0 := by
  unfold advance
  apply I.script
  · simp [ops, Script.exec, Atom.exec, cur, I.lookup rd]
  · simp [ops, Script.cost]

def polyNavKeys (S : PhysSecondary hp X) : Program S :=
  .repeatUntil (.equal (port S 3) (port S 8)) (port S 8)
    (.seq (port S 8) (keyStep S 0) (.seq (port S 8) (keyStep S 1) (advance S 3 3)))

theorem polyNavKeys_runs (I : RunInv E a m s h) {rs}
    (hr : ReportListOwned12 E.tk E.lines E.tag E.tickets E.frame h.keys rs) :
    let z := RecordKeys.keys hp.toVerticalHeap E.point E.degree m (RecordKeys.endpoints rs)
    let zC := RecordKeys.keys (costHeap D) E.point E.degree (costState m) (RecordKeys.endpoints rs)
    ∃ t b, RunInv E b z.ret.data t { h with keys := .nil } ∧ zC.ret.data = costState z.ret.data ∧
      RunBound E (polyNavKeys S) s a t b (listRate S * zC.time) 0 := by
  induction rs generalizing a m s h with
  | nil =>
    have he : h.keys = .nil := hr
    refine ⟨s, a, by rw [← he]; exact I, rfl, I.done ?_ ?_⟩
    · simp [Comparison.target, I.cursor, he, I.nil]
    · change 1 ≤ listRate S * 1; have := rate_min S; omega
  | cons r rs ih =>
    obtain ⟨p, row, j, k, _, nxt, cur, rd, r0, r1, _, r3, _, lo, hi, vl, vh, _, rest⟩ := hr
    obtain ⟨s1, a1, J, sh1, b1⟩ := keyStep_runs I 0 cur rd r0 lo vl
    obtain ⟨s2, a2, K, sh2, b2⟩ := keyStep_runs J 1 cur rd r1 hi vh
    let s3 := s2.put (port S 3) (row 3)
    have b3 := advance_runs K 3 3 (K.cursor.trans cur) rd
    have L : RunInv E a2 (RecordKeys.insertKey hp.toVerticalHeap E.point E.degree (RecordKeys.insertKey hp.toVerticalHeap E.point E.degree m r.lo).ret.data r.hi).ret.data s3 { h with keys := nxt } := by
      refine K.regs rfl ?_ ?_ ?_ ?_ ?_
      · simp [s3, Store.put, K.call]
      · simp [s3, Store.put, K.gone]
      · simp [s3, Store.put, K.reports]
      · simp [s3, Store.put, r3]
      · intro i hi; exact Function.update_of_ne (fun eq => by simp only [port_eq] at eq; subst i; omega) ..
    obtain ⟨t, b, T, sh, bt⟩ := ih L rest
    refine ⟨t, b, T, ?_, ?_⟩
    · simp only [RecordKeys.keys, RecordKeys.endpoints, List.flatMap_cons, List.cons_append,
        List.nil_append, Sentinels.Symbolic.walk, sh1, sh2]
      exact sh
    · have body := b1.seq (b2.seq b3 le_rfl rfl) le_rfl rfl
      apply body.loop bt
      · simp [Comparison.target, I.cursor, cur, I.nil]
      · simp only [RecordKeys.keys, RecordKeys.endpoints, List.flatMap_cons, List.cons_append,
          List.nil_append, Sentinels.Symbolic.walk, sh1, sh2, listRate, Nat.mul_add, Nat.mul_one, Nat.add_mul]
        omega
      · rfl

/-! ### Writes on a fixed layout -/

def RunImage.replace (a : RunImage S) (o : Rows 12) (sl : ℕ → Slot S) : RunImage S := ⟨a.l, o, sl⟩

private theorem RunInv.afterWrite (I : RunInv E a m s h) {o sl} {n : RecordKeys.Mutable V}
    {z : RecordKeys.Mutable (Finset Point × ℕ)}
    (he : t.heap = o ∪ E.frame) (hd : o.Disjoint E.frame)
    (hn : NavRep S a.l.c a.l.e a.l.addr a.l.lo a.l.hi E.lo E.hi E.tk a.l.pg E.point E.tag E.tickets
      o a.l.res E.lines sl a.l.root a.l.nodes E.lineHead a.l.order E.lineOrder n)
    (iso : PagesIsolated a.l.addr a.l.pg o a.l.res sl (rootNodes m.tree.root))
    (post : WritePost hp E.point E.tag E.lines m n z)
    (keep : ∀ i, t.reg (port S i) = s.reg (port S i)) :
    RunInv E (a.replace o sl) n t h :=
  ⟨he, hd, hn, by rw [post.tree]; exact I.linked, by rw [post.tree]; exact I.keys,
    by rw [post.tree]; exact iso, I.extra, post.valid, post.bounds, (keep 0).trans I.call,
    (keep 1).trans I.gone, (keep 2).trans I.reports, (keep 3).trans I.cursor,
    (keep 4).trans I.degree, (keep 5).trans I.fb, (keep 6).trans I.nodes, (keep 7).trans I.root,
    (keep 8).trans I.nil, (keep 9).trans I.pool⟩

private theorem RunInv.fixed (I : RunInv E a m s h) {o sl w p}
    (run : P.Runs s t w p) (nf : nonFleet o a.l.res sl = a.nf)
    (cap : fleetCap a.l.res sl ≤ a.cap + S.spaceC * x)
    (credit : w + fleetCredit a.l.res sl ≤ a.credit + k)
    (sz : p ≤ E.frame.keys.card + a.nf + a.cap + S.spaceC * x + E.lines.card + S.spaceC + 100) :
    RunBound E P s a t (a.replace o sl) k x := by
  refine ⟨nf.ge, ?_, w, run.mono le_rfl ?_, credit⟩
  · change fleetCap a.l.res sl - S.spaceC * a.l.res.card ≤ a.reserve + _
    rw [I.capacity] at cap; omega
  · have hn : a.nf ≤ (a.replace o sl).nf := nf.ge
    have pk := peak_le I hn x
    rw [Nat.add_mul] at pk
    omega

private theorem retire_cap (I : RunInv E a m s h) {o sl i}
    (hb : BucketRep S a.l.c a.l.e a.l.addr E.point o a.l.res sl
      (RecordKeys.write hp.toVerticalHeap E.point m i none).ret.data.db) :
    fleetCap a.l.res sl ≤ a.cap := by
  let U := (rootNodes m.tree.root).toFinset
  have live : ∀ v ∈ U, Incidence.Ref.head v ∈ a.l.c.nodes.live :=
    fun v hv => (I.nav.liveHeads v).mpr (List.mem_toFinset.mp hv)
  unfold RunImage.cap
  rw [fleetCap_eq_history hb U I.nav.resEq live, fleetCap_eq_history I.nav.bkt U I.nav.resEq live]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  let db := (BucketMemory.editHome m.db i none).ret
  change fleetHistory U (BucketMemory.tidy hp.toVerticalHeap E.point db (m.db.links.actual.owner i)).ret ≤ fleetHistory U db
  cases ho : m.db.links.actual.owner i with
  | none => exact le_rfl
  | some u =>
    simp only [BucketMemory.tidy, BucketMemory.repair]
    split
    · have hu : u ∈ U := List.mem_toFinset.mpr ((I.nav.liveHeads u).mp (I.nav.bkt.reg.room .actual i u ho))
      have v := (BucketMemory.editHome_ok hp.toVerticalHeap E.point m.db I.valid i none).1
      have hc := BucketMemory.clear_ok hp.toVerticalHeap E.point db v u
      have hl : (BucketMemory.clear hp.toVerticalHeap db u).ret.2.length ≤ (db.heaps u).epoch.history := by
        rw [hc.2.2.2.1]
        exact (I.nav.bkt.count_eq_live I.valid (u := u)).le.trans (m.db.heaps u).epoch.subset
      have he : fleetHistory U (BucketMemory.clear hp.toVerticalHeap db u).ret.1 +
          (db.heaps u).epoch.history = fleetHistory U db := by
        unfold fleetHistory
        rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ hu]
        have rest : ∑ j ∈ U.erase u, ((BucketMemory.clear hp.toVerticalHeap db u).ret.1.heaps j).epoch.history =
            ∑ j ∈ U.erase u, (db.heaps j).epoch.history := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp [BucketMemory.clear, (Finset.mem_erase.mp hj).1]
        rw [rest, Nat.add_comm _ (db.heaps u).epoch.history]
        simp [BucketMemory.clear, SecondaryStore.empty]
      have hr := history_replenish_le (hp := hp) E.point U
        (BucketMemory.clear hp.toVerticalHeap db u).ret.1 (BucketMemory.clear hp.toVerticalHeap db u).ret.2
      simp only [BucketMemory.clean]; omega
    · exact le_rfl

def retirePrep (S : PhysSecondary hp X) : Script (RunRegs S) 12 :=
  ops [.read (port S 1) 0 (rr S 0), .read (rr S 0) 6 (rr S 0), .assignment (.clear (rr S 1)),
    .assignment (.copy (port S 5) (rr S 18)), .assignment (.clear (rr S 19))]

def retireStep (S : PhysSecondary hp X) : Program S :=
  .seq (port S 8) ((retirePrep S).code (port S 8)) (RegisterMap.program (polyNavWrite S) (navBank S))

def polyNavRetireList (S : PhysSecondary hp X) : Program S :=
  .repeatUntil (.equal (port S 1) (port S 8)) (port S 8)
    (.seq (port S 8) (retireStep S) (advance S 1 1))

private theorem retireStep_runs (I : RunInv E a m s h) {i p row}
    (cur : h.gone = .ptr p) (rd : E.frame.lookup p = some row)
    (r0 : row 0 = .ptr (E.tk i)) (hi : i ∈ E.lines) :
    let z := RecordKeys.write hp.toVerticalHeap E.point m i none
    let zC := RecordKeys.write (costHeap D) E.point (costState m) i none
    ∃ t o sl, RunInv E (a.replace o sl) z.ret.data t h ∧ zC.ret.data = costState z.ret.data ∧
      WritesKept a.l.c E.lo E.hi E.lines a.l.res a.slot sl a.owned o ∧
      fleetCap a.l.res sl ≤ a.cap ∧
      RunBound E (retireStep S) s a t (a.replace o sl) (polyNavRate S * zC.time + 11) 0 := by
  obtain ⟨tk, tr, t6⟩ := I.ticket hi
  let v := ((((s.put (rr S 0) (.ptr (E.tk i))).put (rr S 0) (.ptr (a.l.c.nodes.address (.line i)))).put
    (rr S 1) .nil).put (rr S 18) (.ptr E.fallback)).put (rr S 19) .nil
  have ev : (retirePrep S).exec s = some v := by
    simp [retirePrep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, I.fb, I.gone, cur, I.lookup rd, r0, tr, t6, v]
  have J : RunInv E a m v h := I.low rfl (by intro j; simp [v, Store.put])
  have fb : PointAt12 s.heap E.fallback E.fb := by
    obtain ⟨r, hr, rest⟩ := E.atFb
    exact ⟨r, I.lookup hr, rest⟩
  obtain ⟨u, o, sl, w, r, he, hd, hn, nf, foot, iso, cr, _⟩ :=
    writeOwned_runs S (i := i) (d := none) (uALo := 0) (uAHi := 0) (uCLo := 0) (uCHi := 0)
      ⟨v.reg ∘ navBank S, v.heap⟩ I.heap I.dis I.nav I.valid I.isolated I.extra hi E.valid fb I.extents trivial
      (by change v.reg (rr S 0) = _; simp [v, Store.put])
      (by change v.reg (rr S 1) = .nil; simp [v, Store.put])
      (by simp) (by simp) (by simp) (by simp)
      (by change v.reg (rr S 18) = _; simp [v, Store.put])
      (by change v.reg (rr S 19) = _; simp [v, Store.put])
  obtain ⟨t, run, ht, keep⟩ := liftNav _ v r
  have cap := retire_cap I (i := i) hn.bkt
  have post : WritePost hp E.point E.tag E.lines m (RecordKeys.write hp.toVerticalHeap E.point m i none).ret.data
      (RecordKeys.write (costHeap D) E.point (costState m) i none).ret.data := by
    refine ⟨rfl, write_valid_db E.point m I.valid I.nav.bkt.distinct i none, ?_, ?_⟩
    · intro j hj
      by_cases h : j = i
      · simp [RecordKeys.write, h, RecordKeys.Key.origin]
      · simpa [RecordKeys.write, h] using I.bounds j hj
    · exact congrArg (fun db => RecordKeys.Mutable.mk m.tree db
        (RecordKeys.write hp.toVerticalHeap E.point m i none).ret.data.bounds)
        (shadowDB_write E.point m I.valid I.nav.bkt.distinct i none).symm
  have a1 := I.script ev (show (retirePrep S).cost ≤ 10 by simp [retirePrep, ops, Script.cost])
  have a2 := J.fixed (x := 0) run nf (by simpa using cap) cr (by
    have cnt := I.count i
    unfold RunImage.nf RunImage.cap at *
    omega)
  exact ⟨t, o, sl, J.afterWrite (ht.trans he) hd hn iso post keep, post.shadow, foot, cap,
    a1.seq a2 (by unfold costState; omega) rfl⟩

theorem polyNavRetireList_runs (I : RunInv E a m s h) {gone}
    (hr : TkList12 E.tk E.frame h.gone gone) (mem : ∀ i ∈ gone, i ∈ E.lines) :
    let z := RecordKeys.writeAll hp.toVerticalHeap E.point m (RecordKeys.retired gone)
    let zC := RecordKeys.writeAll (costHeap D) E.point (costState m) (RecordKeys.retired gone)
    ∃ t o sl, RunInv E (a.replace o sl) z.ret.data t { h with gone := .nil } ∧
      zC.ret.data = costState z.ret.data ∧
      WritesKept a.l.c E.lo E.hi E.lines a.l.res a.slot sl a.owned o ∧
      nonFleet o a.l.res sl = a.nf ∧ fleetCap a.l.res sl ≤ a.cap ∧
      RunBound E (polyNavRetireList S) s a t (a.replace o sl) (listRate S * zC.time) 0 := by
  induction gone generalizing a m s h with
  | nil =>
    have he : h.gone = .nil := hr
    refine ⟨s, a.owned, a.slot, by rw [← he]; exact I, rfl, .refl, rfl, le_rfl, I.done ?_ ?_⟩
    · simp [Comparison.target, I.gone, he, I.nil]
    · change 1 ≤ listRate S * 1; have := rate_min S; omega
  | cons i xs ih =>
    obtain ⟨p, row, nxt, cur, rd, r0, r1, _, rest⟩ := hr
    obtain ⟨v, o, sl, J, sh, ft, cap, b1⟩ := retireStep_runs I cur rd r0 (mem i (.head _))
    have b2 := advance_runs J 1 1 (J.gone.trans cur) rd
    have K := J.regs (t := v.put (port S 1) (row 1)) (h' := {h with gone := nxt}) rfl
      (by simp [Store.put, J.call]) (by simp [Store.put, r1]) (by simp [Store.put, J.reports])
      (by simp [Store.put, J.cursor])
      (by intro j hj; exact Function.update_of_ne (fun eq => by simp only [port_eq] at eq; subst j; omega) ..)
    obtain ⟨t, o', sl', T, sh', ft', _, cap', bt⟩ := ih K rest (fun j hj => mem j (.tail _ hj))
    have foot := ft.trans ft'
    refine ⟨t, o', sl', T, ?_, foot, congrArg Finset.card foot.keys, cap'.trans cap, ?_⟩
    · simp only [RecordKeys.writeAll, RecordKeys.retired, List.map_cons, Sentinels.Symbolic.walk, sh]
      exact sh'
    · apply (b1.seq b2 le_rfl rfl).loop bt
      · simp [Comparison.target, I.gone, cur, I.nil]
      · simp only [RecordKeys.writeAll, RecordKeys.retired, List.map_cons, Sentinels.Symbolic.walk,
          sh, listRate, insertKeyRate, Nat.mul_add, Nat.mul_one, Nat.add_mul]
        omega
      · rfl

def totalArcs : List RecordKeys.Report → ℕ
  | [] => 0
  | r :: rs => r.arcs.length + totalArcs rs

def chunkPrep (S : PhysSecondary hp X) : Script (RunRegs S) 12 :=
  ops [.assignment (.copy (port S 2) (rr S 11)), .assignment (.copy (port S 7) (rr S 12)),
    .assignment (.copy (port S 5) (rr S 18)), .assignment (.clear (rr S 19))]

def chunkStep (S : PhysSecondary hp X) : Program S :=
  .seq (port S 8) ((chunkPrep S).code (port S 8)) (RegisterMap.program (polyNavWriteChunk S) (navBank S))

def polyNavWriteChunks (S : PhysSecondary hp X) : Program S :=
  .repeatUntil (.equal (port S 2) (port S 8)) (port S 8)
    (.seq (port S 8) (chunkStep S) (advance S 2 3))

private theorem chunkStep_runs (I : RunInv E a m s h) {p r rs}
    (cur : h.reports = .ptr p)
    (hr : ReportListOwned12 E.tk E.lines E.tag E.tickets E.frame (.ptr p) (r :: rs)) :
    let z := RecordKeys.writeChunk hp.toVerticalHeap E.point m r
    let zC := RecordKeys.writeChunk (costHeap D) E.point (costState m) r
    ∃ t o sl, RunInv E (a.replace o sl) z.ret.data t h ∧ zC.ret.data = costState z.ret.data ∧
      WritesKept a.l.c E.lo E.hi E.lines a.l.res a.slot sl a.owned o ∧
      fleetCap a.l.res sl ≤ a.cap + S.spaceC * r.arcs.length ∧
      RunBound E (chunkStep S) s a t (a.replace o sl) ((polyNavRate S + 30) * zC.time + 9) r.arcs.length := by
  let v := (((s.put (rr S 11) (.ptr p)).put (rr S 12) a.l.root).put
    (rr S 18) (.ptr E.fallback)).put (rr S 19) .nil
  have ev : (chunkPrep S).exec s = some v := by
    simp [chunkPrep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, I.reports, cur, I.root, I.fb, v]
  have J : RunInv E a m v h := I.low rfl (by intro j; simp [v, Store.put])
  obtain ⟨u, o, sl, w, r0, he, hd, hn, nf, foot, iso, post, cap, cr, _⟩ :=
    ownedChunk_runs S ⟨v.reg ∘ navBank S, v.heap⟩ I.heap I.dis I.nav I.valid I.isolated I.extra I.bounds
      I.keys I.extents E.valid E.atFb hr
      (by change v.reg (rr S 11) = _; simp [v, Store.put])
      (by change v.reg (rr S 12) = _; simp [v, Store.put])
      (by change v.reg (rr S 18) = _; simp [v, Store.put])
      (by change v.reg (rr S 19) = _; simp [v, Store.put])
  obtain ⟨t, run, ht, keep⟩ := liftNav _ v r0
  have a1 := I.script ev (show (chunkPrep S).cost ≤ 8 by simp [chunkPrep, ops, Script.cost])
  have a2 := J.fixed (x := r.arcs.length) run nf cap cr (by
    unfold RunImage.nf RunImage.cap; rw [Nat.mul_add, Nat.mul_one]; omega)
  exact ⟨t, o, sl, J.afterWrite (ht.trans he) hd hn iso post keep, post.shadow, foot, cap,
    a1.seq a2 (by unfold costState; omega) (Nat.zero_add _)⟩

theorem polyNavWriteChunks_runs (I : RunInv E a m s h) {rs}
    (hr : ReportListOwned12 E.tk E.lines E.tag E.tickets E.frame h.reports rs) :
    let z := Sentinels.Symbolic.walk (RecordKeys.writeChunk hp.toVerticalHeap E.point) m rs
    let zC := Sentinels.Symbolic.walk (RecordKeys.writeChunk (costHeap D) E.point) (costState m) rs
    ∃ t o sl, RunInv E (a.replace o sl) z.ret.data t { h with reports := .nil } ∧
      zC.ret.data = costState z.ret.data ∧
      WritesKept a.l.c E.lo E.hi E.lines a.l.res a.slot sl a.owned o ∧
      nonFleet o a.l.res sl = a.nf ∧ fleetCap a.l.res sl ≤ a.cap + S.spaceC * totalArcs rs ∧
      RunBound E (polyNavWriteChunks S) s a t (a.replace o sl) (listRate S * zC.time) (totalArcs rs) := by
  induction rs generalizing a m s h with
  | nil =>
    have he : h.reports = .nil := hr
    refine ⟨s, a.owned, a.slot, by rw [← he]; exact I, rfl, .refl, rfl, Nat.le_add_right .., I.done ?_ ?_⟩
    · simp [Comparison.target, I.reports, he, I.nil]
    · change 1 ≤ listRate S * 1; have := rate_min S; omega
  | cons r rs ih =>
    have hr' := hr
    obtain ⟨p, row, _, _, _, nxt, cur, rd, _, _, _, r3, _, _, _, _, _, _, rest⟩ := hr
    rw [cur] at hr'
    obtain ⟨v, o, sl, J, sh, ft, cap, b1⟩ := chunkStep_runs I cur hr'
    have b2 := advance_runs J 2 3 (J.reports.trans cur) rd
    have K := J.regs (t := v.put (port S 2) (row 3)) (h' := {h with reports := nxt}) rfl
      (by simp [Store.put, J.call]) (by simp [Store.put, J.gone]) (by simp [Store.put, r3])
      (by simp [Store.put, J.cursor])
      (by intro j hj; exact Function.update_of_ne (fun eq => by simp only [port_eq] at eq; subst j; omega) ..)
    obtain ⟨t, o', sl', T, sh', ft', _, cap', bt⟩ := ih K rest
    have foot := ft.trans ft'
    refine ⟨t, o', sl', T, ?_, foot, congrArg Finset.card foot.keys, ?_, ?_⟩
    · simp only [Sentinels.Symbolic.walk, sh]; exact sh'
    · change fleetCap a.l.res sl' ≤ fleetCap a.l.res sl + _ at cap'
      rw [totalArcs, Nat.mul_add]; omega
    · apply (b1.seq b2 le_rfl rfl).loop bt
      · simp [Comparison.target, I.reports, cur, I.nil]
      · simp only [Sentinels.Symbolic.walk, sh, listRate, insertKeyRate, Nat.mul_add, Nat.mul_one, Nat.add_mul]
        omega
      · simp [totalArcs]

/-! ### Publish transactions and explicit erasure -/

def polyNavTransact (S : PhysSecondary hp X) : Program S :=
  .seq (port S 8) ((assign (.copy (port S 2) (port S 3)) : Script (RunRegs S) 12).code (port S 8))
    (.seq (port S 8) (polyNavKeys S)
      (.seq (port S 8) (polyNavRetireList S) (polyNavWriteChunks S)))

theorem polyNavTransact_runs (I : RunInv E a m s h) {gone rs}
    (hg : TkList12 E.tk E.frame h.gone gone) (mem : ∀ i ∈ gone, i ∈ E.lines)
    (hr : ReportListOwned12 E.tk E.lines E.tag E.tickets E.frame h.reports rs) :
    let z := RecordKeys.transact hp.toVerticalHeap E.point E.degree m gone rs
    let zC := RecordKeys.transact (costHeap D) E.point E.degree (costState m) gone rs
    ∃ t b, RunInv E b z.ret.data t ⟨h.call, .nil, .nil, .nil⟩ ∧
      zC.ret.data = costState z.ret.data ∧
      RunBound E (polyNavTransact S) s a t b (listRate S * zC.time) (totalArcs rs) := by
  let v := s.put (port S 3) h.reports
  have ev : (assign (.copy (port S 2) (port S 3)) : Script (RunRegs S) 12).exec s = some v := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, I.reports, v]
  have b0 := I.script (k := 2) ev (by simp [assign, Script.cost])
  have J := I.regs (t := v) (h' := {h with keys := h.reports}) rfl
    (by simp [v, Store.put, I.call]) (by simp [v, Store.put, I.gone])
    (by simp [v, Store.put, I.reports]) (by simp [v, Store.put])
    (by intro j hj; exact Function.update_of_ne (fun eq => by simp only [port_eq] at eq; subst j; omega) ..)
  obtain ⟨s1, a1, K, sh1, b1⟩ := polyNavKeys_runs J hr
  obtain ⟨s2, o2, sl2, L, sh2, _, _, _, b2⟩ := polyNavRetireList_runs K hg mem
  obtain ⟨t, o, sl, T, sh3, _, _, _, b3⟩ := polyNavWriteChunks_runs L hr
  refine ⟨t, _, T, ?_, b0.seq (b1.seq (b2.seq b3 le_rfl rfl) le_rfl rfl) ?_ (by simp)⟩
  · simp only [RecordKeys.transact, sh1, sh2]; exact sh3
  · simp only [RecordKeys.transact, sh1, sh2, Nat.mul_add]
    have := rate_min S
    omega

def eraseBank (S : PhysSecondary hp X) := (embFl S).trans (navBank S)

def erasePrep (S : PhysSecondary hp X) : Script (RunRegs S) 12 :=
  ops [.read (port S 1) 6 (eraseBank S (hi S 0))]

/-- The erase payload is the ticket pointer in port 1. -/
def polyNavEraseLine (S : PhysSecondary hp X) : Program S :=
  .seq (port S 8) ((erasePrep S).code (port S 8)) (RegisterMap.program (polyErase S) (eraseBank S))

private theorem erase_shadow (I : RunInv E a m s h) (i : ℕ) :
    (BucketMemory.erase (costHeap D) E.point (shadowDB m.db) i).ret =
      shadowDB (BucketMemory.erase hp.toVerticalHeap E.point m.db i).ret := by
  symm
  cases ho : m.db.links.actual.owner i with
  | none => simp only [BucketMemory.erase, shadowDB, ho]
  | some u =>
    simp only [BucketMemory.erase, shadowDB, ho]
    congr 1; funext v
    by_cases hv : v = u
    · subst hv
      have hm : E.point i ∈ Columns.Dictionary.contents (m.db.heaps v).members :=
        (I.valid.2.2 (E.point i) v).mpr ⟨i, ho, rfl⟩
      simpa using shadowStore_erase hp.toVerticalHeap (m.db.heaps v) (I.valid.2.1 v) (E.point i) hm
    · simp [hv]

theorem polyNavEraseLine_runs (I : RunInv E a m s h) (j : ℕ) {i}
    (cur : h.gone = .ptr (E.tk i)) (mem : i ∈ E.lines) :
    let z := RecordKeys.Call.exec hp.toVerticalHeap E.point j m (.erase i)
    let zC := RecordKeys.Call.exec (costHeap D) E.point j (costState m) (.erase i)
    ∃ t o sl, RunInv E (a.replace o sl) z.ret.data t h ∧ zC.ret.data = costState z.ret.data ∧
      NonFleetKept a.l.c a.l.res a.slot sl a.owned o ∧ nonFleet o a.l.res sl = a.nf ∧
      fleetCap a.l.res sl ≤ a.cap ∧
      RunBound E (polyNavEraseLine S) s a t (a.replace o sl) (listRate S * zC.time) 0 := by
  obtain ⟨row, rd, r6⟩ := I.ticket mem
  let v := s.put (eraseBank S (hi S 0)) (.ptr (a.l.c.nodes.address (.line i)))
  have ev : (erasePrep S).exec s = some v := by
    simp [erasePrep, ops, Script.exec, Atom.exec, I.gone, cur, rd, r6, v]
  have outside : ∀ i j, port S i ≠ eraseBank S j := fun i j => port_ne S i (embNav S (embFl S j))
  have J : RunInv E a m v h := I.low rfl (fun i => Function.update_of_ne (outside i _) ..)
  obtain ⟨u, o, sl, w, r, he, hd, hb, nf, kept, cap, cr, _⟩ :=
    polyErase_runs S ⟨v.reg ∘ eraseBank S, v.heap⟩ I.heap I.dis I.nav.bkt I.valid
      ((I.nav.liveLines i).mpr mem) (Function.update_self ..)
  obtain ⟨t, run, ht, _, out⟩ := regMap_emb_runs _ (eraseBank S) v r
  have fresh : ∀ u, u ∉ rootNodes m.tree.root →
      (BucketMemory.erase hp.toVerticalHeap E.point m.db i).ret.heaps u = SecondaryStore.empty hp.toVerticalHeap := by
    intro u hu
    cases ho : m.db.links.actual.owner i with
    | none => simpa [BucketMemory.erase, ho] using I.nav.freshEmpty u hu
    | some q =>
      have ne : u ≠ q := fun eq => hu (eq.symm ▸ (I.nav.liveHeads q).mp (I.nav.bkt.reg.room .actual i q ho))
      simpa [BucketMemory.erase, ho, ne] using I.nav.freshEmpty u hu
  have hn := I.nav.after_fleet hb kept fresh
  have iso := PagesIsolated.of_nonFleetKept (navRep_toStructInv I.nav) hb kept I.extra I.isolated
  have post : WritePost hp E.point E.tag E.lines m
      (RecordKeys.Call.exec hp.toVerticalHeap E.point j m (.erase i)).ret.data
      (RecordKeys.Call.exec (costHeap D) E.point j (costState m) (.erase i)).ret.data :=
    ⟨rfl, (BucketMemory.erase_ok hp.toVerticalHeap E.point m.db I.valid I.nav.bkt.distinct i).1,
      I.bounds, congrArg (fun db => RecordKeys.Mutable.mk m.tree db m.bounds) (erase_shadow I i)⟩
  have b0 := I.script (k := 2) ev (by simp [erasePrep, ops, Script.cost])
  have b1 := J.fixed (x := 0) run nf (by simpa [RunImage.cap] using cap) cr (by
    have cnt := I.count i
    unfold RunImage.nf RunImage.cap
    omega)
  refine ⟨t, o, sl, J.afterWrite (ht.trans he) hd hn iso post
    (fun i => out _ (fun ⟨j, eq⟩ => outside i j eq.symm)), post.shadow, kept, nf, cap,
    b0.seq b1 ?_ rfl⟩
  change 2 + 1 + polyRate S * _ ≤ listRate S * ((BucketMemory.erase (costHeap D) E.point (shadowDB m.db) i).time + 1)
  have hle : polyRate S ≤ listRate S := by unfold listRate insertKeyRate polyNavRate; omega
  have := Nat.mul_le_mul_right (BucketMemory.erase (costHeap D) E.point (shadowDB m.db) i).time hle
  rw [Nat.mul_add, Nat.mul_one]
  have := rate_min S
  omega

/-! ### Call dispatch and read-only traversal -/

def callArcs : RecordKeys.Call → ℕ
  | .erase _ => 0
  | .publish _ rs => totalArcs rs

def runArcs (cs : List RecordKeys.Call) := (cs.map callArcs).sum

/-- Select the kinetic degree for a caller constructing the register invariant. -/
def RunContext.atEpoch (E : RunContext) (j : ℕ) : RunContext :=
  { E with degree := Kinetic.degree j, positive := by unfold Kinetic.degree; exact Nat.one_le_pow _ _ (by decide) }

def callPrep (S : PhysSecondary hp X) : Script (RunRegs S) 12 :=
  ops [.read (port S 0) 0 (rr S 0), .assignment (.constant 0 (rr S 1)),
    .read (port S 0) 1 (port S 1), .read (port S 0) 2 (port S 2)]

def polyNavCall (S : PhysSecondary hp X) : Program S :=
  .seq (port S 8) ((callPrep S).code (port S 8))
    (.branch (.equal (rr S 0) (rr S 1)) (polyNavEraseLine S) (polyNavTransact S))

def polyNavRun (S : PhysSecondary hp X) : Program S :=
  .repeatUntil (.equal (port S 0) (port S 8)) (port S 8)
    (.seq (port S 8) (polyNavCall S) (advance S 0 3))

private theorem chooseBranch {test : Comparison (RunRegs S)} {flag : Bool}
    (br : test.target s = some flag)
    (run : RunBound E (if flag then P else Q) s a t b k x) :
    RunBound E (.branch test P Q) s a t b (k + 1) x := by
  obtain ⟨w, r, hw⟩ := run.exec
  exact ⟨run.growth, run.history, _, (Routine.branch_runs br r).mono le_rfl (max_le r.input_size le_rfl), by omega⟩

theorem polyNavCall_runs (I : RunInv E a m s h) {j p row c}
    (deg : E.degree = Kinetic.degree j)
    (cur : h.call = .ptr p) (rd : E.frame.lookup p = some row)
    (hc : CallCell12 E.tk E.lines E.tag E.tickets E.frame row c) :
    let z := RecordKeys.Call.exec hp.toVerticalHeap E.point j m c
    let zC := RecordKeys.Call.exec (costHeap D) E.point j (costState m) c
    ∃ t b h', RunInv E b z.ret.data t h' ∧ h'.call = h.call ∧ zC.ret.data = costState z.ret.data ∧
      RunBound E (polyNavCall S) s a t b (listRate S * zC.time + 10) (callArcs c) := by
  let v := (((s.put (rr S 0) (row 0)).put (rr S 1) (.scalar 0)).put (port S 1) (row 1)).put
    (port S 2) (row 2)
  have ev : (callPrep S).exec s = some v := by
    simp [callPrep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, I.call, cur, I.lookup rd, v]
  have b0 := I.script (k := 8) ev (by simp [callPrep, ops, Script.cost])
  let h1 : Cursors := ⟨h.call, row 1, row 2, h.keys⟩
  have J : RunInv E a m v h1 := by
    refine I.regs rfl ?_ ?_ ?_ ?_ ?_
    · simp [v, Store.put, h1, I.call]
    · simp [v, Store.put, h1]
    · simp [v, Store.put, h1]
    · simp [v, Store.put, h1, I.cursor]
    · intro i hi
      have n1 : i ≠ 1 := by rintro rfl; omega
      have n2 : i ≠ 2 := by rintro rfl; omega
      simp [v, Store.put, n1, n2]
  cases c with
  | erase i =>
    obtain ⟨r0, r1, mem, _⟩ := hc
    have br : (Comparison.equal (rr S 0) (rr S 1)).target v = some true := by
      simp [Comparison.target, v, Store.put, r0]
    obtain ⟨t, o, sl, T, sh, _, _, _, b1⟩ := polyNavEraseLine_runs J j r1 mem
    exact ⟨t, _, h1, T, rfl, sh, b0.seq
      (chooseBranch (P := polyNavEraseLine S) (Q := polyNavTransact S) br b1) (by omega) rfl⟩
  | publish gone rs =>
    obtain ⟨g, w, r0, r1, r2, _, mem, hg, hr⟩ := hc
    have br : (Comparison.equal (rr S 0) (rr S 1)).target v = some false := by
      simp [Comparison.target, v, Store.put, r0]
    obtain ⟨t, b, T, sh, b1⟩ := polyNavTransact_runs J (gone := gone) (rs := rs)
      (by change TkList12 _ _ (row 1) _; rw [r1]; exact hg) mem
      (by change ReportListOwned12 _ _ _ _ _ (row 2) _; rw [r2]; exact hr)
    rw [deg] at T sh b1
    exact ⟨t, b, _, T, rfl, sh, b0.seq
      (chooseBranch (P := polyNavEraseLine S) (Q := polyNavTransact S) br b1)
        (by simp only [RecordKeys.Call.exec]; omega) (Nat.zero_add _)⟩

private theorem call_time (E : RunContext) (j : ℕ) (m : RecordKeys.Mutable V) (c : RecordKeys.Call) :
    1 ≤ (RecordKeys.Call.exec (costHeap D) E.point j (costState m) c).time := by
  cases c <;> simp only [RecordKeys.Call.exec, RecordKeys.transact] <;> omega

theorem polyNavRun_list (I : RunInv E a m s h) {j cs} (deg : E.degree = Kinetic.degree j)
    (hc : CallList12 E.tk E.lines E.tag E.tickets E.frame h.call cs) :
    let z := RecordKeys.run hp.toVerticalHeap E.point j m cs
    let zC := RecordKeys.run (costHeap D) E.point j (costState m) cs
    ∃ t b h', RunInv E b z.ret.data t h' ∧ h'.call = .nil ∧ zC.ret.data = costState z.ret.data ∧
      RunBound E (polyNavRun S) s a t b (runRate S * zC.time + runConst S) (runArcs cs) := by
  induction cs generalizing a m s h with
  | nil =>
    have he : h.call = .nil := hc
    refine ⟨s, a, h, I, he, rfl, I.done ?_ ?_⟩
    · simp [Comparison.target, I.call, he, I.nil]
    · simp [RecordKeys.run, runConst]
  | cons c cs ih =>
    obtain ⟨p, row, nxt, cur, rd, r3, cell, rest⟩ := hc
    obtain ⟨v, b, h1, J, hcall, sh, b1⟩ := polyNavCall_runs I deg cur rd cell
    have b2 := advance_runs J 0 3 (J.call.trans (hcall.trans cur)) rd
    have K := J.regs (t := v.put (port S 0) (row 3)) (h' := {h1 with call := nxt}) rfl
      (by simp [Store.put, r3]) (by simp [Store.put, J.gone]) (by simp [Store.put, J.reports])
      (by simp [Store.put, J.cursor])
      (by intro i hi; exact Function.update_of_ne (fun eq => by simp only [port_eq] at eq; subst i; omega) ..)
    obtain ⟨t, d, h', T, done, sh', bt⟩ := ih K rest
    refine ⟨t, d, h', T, done, ?_, ?_⟩
    · simp only [RecordKeys.run, sh]; exact sh'
    · apply (b1.seq b2 le_rfl rfl).loop bt
      · simp [Comparison.target, I.call, cur, I.nil]
      · have := call_time (D := D) E j m c
        simp only [RecordKeys.run, sh, runRate, Nat.mul_add, Nat.add_mul]
        omega
      · simp [runArcs]

/-- Execute a tail-tracked primary call chain. All rows in the frame, including
the call pool and its release spine, are unchanged. The capacity inequality
telescopes over successive runs because the initial node charge is subtracted. -/
theorem polyNavRun_runs (I : RunInv E a m s h) {j cs callRows addrs tail}
    (deg : E.degree = Kinetic.degree j)
    (hc : CallChain12 E.tk E.lines E.tag E.tickets callRows addrs h.call tail cs)
    (sub : ∀ i row, callRows.lookup i = some row → E.frame.lookup i = some row) :
    let z := RecordKeys.run hp.toVerticalHeap E.point j m cs
    let zC := RecordKeys.run (costHeap D) E.point j ⟨m.tree, shadowDB m.db, m.bounds⟩ cs
    ∃ (t : RunStore S) (b : RunImage S) (h' : Cursors) (work : ℕ),
      (polyNavRun S).Runs s t work (runPeak E a b (runArcs cs)) ∧
      t.heap = b.owned ∪ E.frame ∧ b.owned.Disjoint E.frame ∧
      RunInv E b z.ret.data t h' ∧ h'.call = .nil ∧ zC.ret.data = costState z.ret.data ∧
      work + fleetCredit b.l.res b.slot ≤ fleetCredit a.l.res a.slot + runRate S * zC.time + runConst S ∧
      a.nf ≤ b.nf ∧
      b.cap + S.spaceC * a.l.res.card ≤ a.cap + S.spaceC * b.l.res.card + S.spaceC * runArcs cs := by
  obtain ⟨t, b, h', J, done, sh, r⟩ := polyNavRun_list I deg (hc.mono sub).toList
  obtain ⟨work, run, cost⟩ := r.exec
  refine ⟨t, b, h', work, run, J.heap, J.dis, J, done, sh, ?_, r.growth, ?_⟩
  · rw [Nat.add_assoc]; exact cost
  · rw [J.capacity, I.capacity]
    have := r.history
    omega

/-- Once the caller has consumed the result, the saved arena head in port 9
allows a hardware release sweep. Port 0 is scratch after traversing the calls. -/
theorem RunInv.freePool (I : RunInv E a m s h) {pool rest : Rows 12} {order}
    (frame : E.frame = pool ∪ rest) (dis : pool.Disjoint rest)
    (owned : CallPool12 E.tickets pool E.poolHead order) :
    ∃ t, (freeCallList12 (port S 9) (port S 0) (port S 8)).Runs s t (4 * pool.keys.card + 1) s.size ∧
      t.heap = a.owned ∪ rest ∧ t.reg (port S 9) = .nil ∧ t.reg (port S 8) = .nil ∧
      ∀ r, r ≠ port S 9 → r ≠ port S 0 → t.reg r = s.reg r := by
  have hd := I.dis
  rw [frame, Finmap.disjoint_union_right] at hd
  apply freeCallList12_runs (tickets := E.tickets) (order := order) (by simp) (by simp) (by simp)
  · rw [I.heap, frame, ← Finmap.union_assoc, Finmap.union_comm_of_disjoint hd.1, Finmap.union_assoc]
  · exact (Finmap.disjoint_union_right ..).mpr ⟨Finmap.Disjoint.symm _ _ hd.1, dis⟩
  · rw [I.pool]; exact owned
  · exact I.nil

end DCH.Unified.Bootstrap.PolyNav
