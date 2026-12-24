module

public import DCH.Unified.Bootstrap.PolyNav
import Mathlib.Tactic

/-! Polymorphic 12-field chunk writer (`polyNavWriteChunk`), canonical split
migration (`polyNavSplit` / `polyNavSplits`), and node/line allocators
(`allocLineRec` / `allocDirNode`) over `PolyNav.NavRep S`. -/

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

section Helpers
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

private theorem finmap_eq_empty_of_keys {h : Rows 12} (hk : h.keys = ∅) : h = ∅ := by
  apply Finmap.ext_lookup; intro a
  have hnm : a ∉ h := fun hm => by
    have : a ∈ h.keys := Finmap.mem_keys.mpr hm
    rw [hk] at this; exact Finset.notMem_empty a this
  rw [Finmap.lookup_eq_none.mpr hnm, Finmap.lookup_empty]

private theorem mem_of_mem_erase {h : Rows 12} {a b : ℕ} (hm : b ∈ h.erase a) : b ∈ h :=
  (Finmap.mem_erase.mp hm).2

private theorem erase_union_left {p r : Rows 12} {a : ℕ}
    (haP : a ∈ p) (hdis : p.Disjoint r) :
    (p ∪ r).erase a = (p.erase a) ∪ r := by
  apply Finmap.ext_lookup; intro x
  by_cases hx : x = a
  · subst x
    have h1 : a ∉ p.erase a := fun h => (Finmap.mem_erase.mp h).1 rfl
    have h2 : a ∉ r := fun h => hdis a haP h
    rw [Finmap.lookup_erase, Finmap.lookup_union_right h1, Finmap.lookup_eq_none.mpr h2]
  · rw [Finmap.lookup_erase_ne hx]
    by_cases hxp : x ∈ p
    · rw [Finmap.lookup_union_left hxp,
        Finmap.lookup_union_left (Finmap.mem_erase.mpr ⟨hx, hxp⟩), Finmap.lookup_erase_ne hx]
    · have hxnp : x ∉ p.erase a := fun h => hxp (Finmap.mem_erase.mp h).2
      rw [Finmap.lookup_union_right hxp, Finmap.lookup_union_right hxnp]

private theorem union_card_of_disjoint {a b : Rows 12} (hdis : a.Disjoint b) :
    (a ∪ b).keys.card = a.keys.card + b.keys.card := by
  rw [Finmap.keys_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]; intro x h1 h2
  exact hdis x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)

/-- Set `flagReg := if curReg = nilReg then .scalar 1 else .nil`. -/
def setFlag (S : PhysSecondary hp X) (curReg nilReg flagReg : Fin (NavRegs S)) :
    Routine (NavRegs S) 12 :=
  .branch (.equal curReg nilReg)
    ((assign (.constant 1 flagReg) : Script (NavRegs S) 12).code (nR S 17))
    ((assign (.clear flagReg) : Script (NavRegs S) 12).code (nR S 17))

theorem setFlag_runs (S : PhysSecondary hp X) (curReg nilReg flagReg : Fin (NavRegs S))
    (s : Store (NavRegs S) 12) (hnil : s.reg nilReg = .nil) :
    let t := s.put flagReg (if s.reg curReg = .nil then .scalar 1 else .nil)
    (setFlag S curReg nilReg flagReg).Runs s t 3 s.size := by
  by_cases hc : s.reg curReg = .nil
  · have hbr : (Comparison.equal curReg nilReg).target s = some true := by
      simp [Comparison.target, hc, hnil]
    have hev : (assign (.constant 1 flagReg) : Script (NavRegs S) 12).exec s =
        some (s.put flagReg (.scalar 1)) := rfl
    have hrun := Routine.branch_runs
      (Q := (assign (.clear flagReg) : Script (NavRegs S) 12).code (nR S 17)) hbr
      ((assign (.constant 1 flagReg) : Script (NavRegs S) 12).sound (nR S 17) hev).1
    dsimp only; rw [ite_eq_left hc]
    exact hrun.mono (by simp [assign, Script.cost]) (max_self s.size).le
  · have hbr : (Comparison.equal curReg nilReg).target s = some false := by
      simp [Comparison.target, hc, hnil]
    have hev : (assign (.clear flagReg) : Script (NavRegs S) 12).exec s =
        some (s.put flagReg .nil) := rfl
    have hrun := Routine.branch_runs
      (P := (assign (.constant 1 flagReg) : Script (NavRegs S) 12).code (nR S 17)) hbr
      ((assign (.clear flagReg) : Script (NavRegs S) 12).sound (nR S 17) hev).1
    dsimp only; rw [ite_eq_right hc]
    exact hrun.mono (by simp [assign, Script.cost]) (max_self s.size).le

private theorem side_ret2_le_time (lo hi a b : RecordKeys.Key) :
    (RecordKeys.side lo hi a b).ret.2 ≤ (RecordKeys.side lo hi a b).time := by
  simp only [RecordKeys.side]
  split <;> dsimp only <;> omega

private theorem shared_ret2_le_time {α : Type*} (lo hi : RecordKeys.Key) (p : RecordKeys.Page α) :
    (RecordKeys.Page.shared lo hi p).ret.2 ≤ (RecordKeys.Page.shared lo hi p).time := by
  induction p with
  | tip _ => simp [RecordKeys.Page.shared]
  | fork _ _ a b l r il ir =>
    simp only [RecordKeys.Page.shared]
    have hs := side_ret2_le_time lo hi a b
    cases (RecordKeys.side lo hi a b).ret.1 <;> dsimp only <;> omega

private theorem locate_ret2_le_time (lo hi : RecordKeys.Key) (h : ℕ) (t : RecordKeys.Tree h) :
    (RecordKeys.locate lo hi h t).ret.2 ≤ (RecordKeys.locate lo hi h t).time := by
  induction h with
  | zero => simp [RecordKeys.locate]
  | succ h ih =>
    simp only [RecordKeys.locate]
    have hs := shared_ret2_le_time lo hi t.2.dir
    cases (RecordKeys.Page.shared lo hi t.2.dir).ret.1 with
    | none => dsimp only; omega
    | some c => have hc := ih c.data; dsimp only; omega

private theorem location_clock_le_time (m : RecordKeys.Mutable V) (lo hi : RecordKeys.Key) :
    (RecordKeys.location m lo hi).ret.clock ≤ (RecordKeys.location m lo hi).time := by
  cases hrt : m.tree.root with
  | empty => simp [RecordKeys.location, hrt]
  | live h t =>
    simp only [RecordKeys.location, hrt]
    have := locate_ret2_le_time lo hi h t
    omega

private theorem shared_mem_pageItems {α : Type*} (lo hi : RecordKeys.Key) (p : RecordKeys.Page α)
    {c : RecordKeys.Item α} (hc : (RecordKeys.Page.shared lo hi p).ret.1 = some c) :
    c ∈ pageItems p := by
  induction p with
  | tip e =>
    simp only [RecordKeys.Page.shared, Option.some.injEq] at hc
    subst hc; simp [pageItems]
  | fork _ _ a b l r il ir =>
    simp only [RecordKeys.Page.shared] at hc
    cases hs : (RecordKeys.side lo hi a b).ret.1 with
    | left =>
      simp only [hs] at hc
      exact List.mem_append_left _ (il hc)
    | right =>
      simp only [hs] at hc
      exact List.mem_append_right _ (ir hc)
    | middle =>
      simp only [hs] at hc; cases hc

private theorem locate_mem_treeNodes (lo hi : RecordKeys.Key) (h : ℕ) (t : RecordKeys.Tree h) :
    (RecordKeys.locate lo hi h t).ret.1.addr ∈ treeNodes h t := by
  induction h with
  | zero => simp [RecordKeys.locate, RecordKeys.self, treeNodes]
  | succ h ih =>
    simp only [RecordKeys.locate]
    cases hsh : (RecordKeys.Page.shared lo hi t.2.dir).ret.1 with
    | none => simp [RecordKeys.self, treeNodes]
    | some c =>
      have hm := shared_mem_pageItems lo hi t.2.dir hsh
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hm, ih c.data⟩)

private theorem location_mem_rootNodes (m : RecordKeys.Mutable V) (lo hi : RecordKeys.Key) {u : ℕ}
    (hu : (RecordKeys.location m lo hi).ret.data = some u) :
    u ∈ rootNodes m.tree.root := by
  cases hrt : m.tree.root with
  | empty => simp [RecordKeys.location, hrt] at hu
  | live h t =>
    simp only [RecordKeys.location, hrt, Option.some.injEq] at hu
    subst hu; exact locate_mem_treeNodes lo hi h t

/-! #### Fleet-Capacity & Count Bounds -/

theorem actual_count_le_lines {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m}
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (_hval : BucketMemory.Valid hp.toVerticalHeap point m.db) (u : ℕ) :
    m.db.links.actual.count u ≤ lineSet.card := by
  obtain ⟨b, rb, sb⟩ := hn.bkt.reg.books .actual
  have hlen : m.db.links.actual.count u = (b u).length := rb.size u
  have hnd : (b u).Nodup := rb.unique u
  rw [hlen, ← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card fun i hi => ?_
  have hiB : i ∈ b u := List.mem_toFinset.mp hi
  exact (hn.liveLines i).mp (sb u i hiB).2

theorem canonical_count_le_lines {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m}
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m) (u : ℕ) :
    m.db.links.canonical.count u ≤ lineSet.card := by
  obtain ⟨b, rb, sb⟩ := hn.bkt.reg.books .canonical
  have hlen : m.db.links.canonical.count u = (b u).length := rb.size u
  have hnd : (b u).Nodup := rb.unique u
  rw [hlen, ← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card fun i hi => ?_
  have hiB : i ∈ b u := List.mem_toFinset.mp hi
  exact (hn.liveLines i).mp (sb u i hiB).2

/-- Total history across active nodes `U`. -/
def fleetHistory (U : Finset ℕ) (db : BucketMemory.State V) : ℕ :=
  ∑ u ∈ U, (db.heaps u).epoch.history

theorem fleetCap_eq_history {S : PhysSecondary hp X}
    {c e addr point owned resSet slot db}
    (hb : BucketRep S c e addr point owned resSet slot db)
    (U : Finset ℕ) (hres : resSet = U.image addr)
    (hlive : ∀ u ∈ U, Incidence.Ref.head u ∈ c.nodes.live) :
    fleetCap resSet slot = S.spaceC * U.card + S.spaceC * fleetHistory U db := by
  have hinj : Set.InjOn addr (U : Set ℕ) := fun u hu v hv eq =>
    hb.pageInj u v (hlive u hu) (hlive v hv) eq
  unfold fleetCap fleetHistory
  rw [hres, Finset.sum_image hinj]
  have h1 : ∑ u ∈ U, S.spaceC * (1 + S.history (slot (addr u)).state) =
      ∑ u ∈ U, (S.spaceC + S.spaceC * (db.heaps u).epoch.history) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [(hb.pages u (hlive u hu)).2.2.2.2, Nat.mul_add, Nat.mul_one]
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm U.card S.spaceC,
    ← Finset.mul_sum]

private theorem history_place_le (point : ℕ → Point) (U : Finset ℕ) (db : BucketMemory.State V)
    (i : ℕ) (dest : Option ℕ) :
    fleetHistory U (BucketMemory.place hp.toVerticalHeap point db i dest).ret ≤
      fleetHistory U db + 1 := by
  cases dest with
  | none => exact Nat.le_succ _
  | some w =>
    unfold fleetHistory
    have h1 : ∑ u ∈ U, ((BucketMemory.place hp.toVerticalHeap point db i (some w)).ret.heaps u).epoch.history ≤
        ∑ u ∈ U, ((db.heaps u).epoch.history + if u = w then 1 else 0) := by
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hu : u = w
      · subst hu
        simp only [BucketMemory.place, Function.update_self, SecondaryStore.put, ite_true]
        split
        · dsimp only; omega
        · dsimp only [SecondaryStore.insert, Rebuild.Epoch.insert]; omega
      · simp [BucketMemory.place, hu]
    rw [Finset.sum_add_distrib] at h1
    have h2 : (∑ u ∈ U, if u = w then 1 else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']; split <;> omega
    omega

private theorem history_erase_le (point : ℕ → Point) (U : Finset ℕ) (db : BucketMemory.State V)
    (i : ℕ) :
    fleetHistory U (BucketMemory.erase hp.toVerticalHeap point db i).ret ≤ fleetHistory U db := by
  cases hown : db.links.actual.owner i with
  | none => simp [BucketMemory.erase, hown]
  | some w =>
    unfold fleetHistory
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : u = w
    · subst u
      simp only [BucketMemory.erase, hown, Function.update_self, SecondaryStore.erase]
      split
      · dsimp only [Rebuild.Epoch.delete]
        split <;> (dsimp only; have := (db.heaps w).epoch.subset; omega)
      · dsimp only [Rebuild.Epoch.delete]
        split <;> (dsimp only; have := (db.heaps w).epoch.subset; omega)
    · simp [BucketMemory.erase, hown, hu]

private theorem history_replenish_le (point : ℕ → Point) (U : Finset ℕ) (db : BucketMemory.State V)
    (is : List ℕ) :
    fleetHistory U (BucketMemory.replenish hp.toVerticalHeap point db is).ret ≤
      fleetHistory U db + is.length := by
  induction is generalizing db with
  | nil => simp [BucketMemory.replenish]
  | cons j js ih =>
    simp only [BucketMemory.replenish, List.length_cons]
    have h1 := ih (BucketMemory.place hp.toVerticalHeap point db j (db.links.canonical.owner j)).ret
    have h2 := history_place_le (hp := hp) point U db j (db.links.canonical.owner j)
    omega

theorem history_clean_le {S : PhysSecondary hp X}
    {c e addr point owned resSet slot db}
    (hb : BucketRep S c e addr point owned resSet slot db)
    (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (U : Finset ℕ) {u : ℕ} (hu : u ∈ U) :
    fleetHistory U (BucketMemory.clean hp.toVerticalHeap point db u).ret ≤ fleetHistory U db := by
  have hclrOk := BucketMemory.clear_ok hp.toVerticalHeap point db hval u
  have hlen : (BucketMemory.clear hp.toVerticalHeap db u).ret.2.length ≤ (db.heaps u).epoch.history := by
    rw [hclrOk.2.2.2.1, hb.count_eq_live hval]
    exact (db.heaps u).epoch.subset
  have hclrH : fleetHistory U (BucketMemory.clear hp.toVerticalHeap db u).ret.1 + (db.heaps u).epoch.history =
      fleetHistory U db := by
    unfold fleetHistory
    rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ hu]
    have h0 : ((BucketMemory.clear hp.toVerticalHeap db u).ret.1.heaps u).epoch.history = 0 := by
      simp [BucketMemory.clear, SecondaryStore.empty]
    have hrest : ∑ v ∈ U.erase u, ((BucketMemory.clear hp.toVerticalHeap db u).ret.1.heaps v).epoch.history =
        ∑ v ∈ U.erase u, (db.heaps v).epoch.history := by
      refine Finset.sum_congr rfl fun v hv => ?_
      simp [BucketMemory.clear, (Finset.mem_erase.mp hv).1]
    omega
  have hrep := history_replenish_le (hp := hp) point U
    (BucketMemory.clear hp.toVerticalHeap db u).ret.1 (BucketMemory.clear hp.toVerticalHeap db u).ret.2
  simp only [BucketMemory.clean]; omega

theorem fleetCap_clean_le {S : PhysSecondary hp X}
    {c e addr point owned owned' resSet slot slot' db u}
    (hb : BucketRep S c e addr point owned resSet slot db)
    (hb' : BucketRep S c e addr point owned' resSet slot' (BucketMemory.clean hp.toVerticalHeap point db u).ret)
    (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (U : Finset ℕ) (hres : resSet = U.image addr)
    (hlive : ∀ v ∈ U, Incidence.Ref.head v ∈ c.nodes.live) (hu : u ∈ U) :
    fleetCap resSet slot' ≤ fleetCap resSet slot := by
  rw [fleetCap_eq_history hb' U hres hlive, fleetCap_eq_history hb U hres hlive]
  have h := history_clean_le hb hval U hu
  have := Nat.mul_le_mul_left S.spaceC h
  omega

theorem fleetCap_write_le {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned owned' resSet lineSet
      slot slot' rootW nodeArW lineArW nodeOrder lineOrder m i d}
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hn' : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
      resSet lineSet slot' rootW nodeArW lineArW nodeOrder lineOrder
      (RecordKeys.write hp.toVerticalHeap point m i d).ret.data)
    (hval : BucketMemory.Valid hp.toVerticalHeap point m.db) :
    fleetCap resSet slot' ≤ fleetCap resSet slot + S.spaceC := by
  let U := (rootNodes m.tree.root).toFinset
  have hlive : ∀ v ∈ U, Incidence.Ref.head v ∈ c.nodes.live := fun v hv =>
    (hn.liveHeads v).mpr (List.mem_toFinset.mp hv)
  rw [fleetCap_eq_history hn'.bkt U hn.resEq hlive, fleetCap_eq_history hn.bkt U hn.resEq hlive]
  let adj := RecordKeys.adjust hp.toVerticalHeap point m.tree m.db i (d.map RecordKeys.Target.placement)
  let destOpt := (d.map RecordKeys.Target.placement).map RecordKeys.Placement.node
  let dbHome := (BucketMemory.editHome adj.ret.data i destOpt).ret
  have hAdjH : fleetHistory U adj.ret.data ≤ fleetHistory U m.db + 1 := by
    cases d with
    | none => exact Nat.le_succ _
    | some tg =>
      cases hown : m.db.links.actual.owner i with
      | none =>
        simp only [adj, Option.map_some, RecordKeys.adjust, hown]
        exact history_place_le point U m.db i (some tg.placement.node)
      | some u =>
        simp only [adj, Option.map_some, RecordKeys.adjust, hown]
        split
        · exact Nat.le_succ _
        · have h1 := history_erase_le (hp := hp) point U m.db i
          have h2 := history_place_le (hp := hp) point U
            (BucketMemory.erase hp.toVerticalHeap point m.db i).ret i (some tg.placement.node)
          dsimp only; omega
  have hHomeH : fleetHistory U dbHome = fleetHistory U adj.ret.data := rfl
  have hTidyH : fleetHistory U (RecordKeys.write hp.toVerticalHeap point m i d).ret.data.db ≤
      fleetHistory U dbHome := by
    change fleetHistory U (BucketMemory.tidy hp.toVerticalHeap point dbHome (m.db.links.actual.owner i)).ret ≤ _
    cases hown : m.db.links.actual.owner i with
    | none => exact le_rfl
    | some u =>
      simp only [BucketMemory.tidy, BucketMemory.repair]
      split
      · have hvalAdj : BucketMemory.Valid hp.toVerticalHeap point adj.ret.data := by
          cases d with
          | none => exact hval
          | some tg =>
            cases hown' : m.db.links.actual.owner i with
            | none => rw [hown] at hown'; cases hown'
            | some u' =>
              simp only [adj, Option.map_some, RecordKeys.adjust, hown']
              split
              · exact hval
              · have h1 := BucketMemory.erase_ok hp.toVerticalHeap point m.db hval hn.bkt.distinct i
                exact (BucketMemory.place_ok hp.toVerticalHeap point _ h1.1 i
                  (by rw [h1.2.2.2.1, Function.update_self]) (some tg.placement.node)).1
        have hvalHome : BucketMemory.Valid hp.toVerticalHeap point dbHome :=
          (BucketMemory.editHome_ok hp.toVerticalHeap point adj.ret.data hvalAdj i destOpt).1
        have hclrOk := BucketMemory.clear_ok hp.toVerticalHeap point dbHome hvalHome u
        have huMem : u ∈ U := List.mem_toFinset.mpr ((hn.liveHeads u).mp (hn.bkt.reg.room .actual i u hown))
        have hcntEq : dbHome.links.actual.count u = (dbHome.heaps u).epoch.live := by
          obtain ⟨hnd, hlen, hmem, _⟩ := Registry.counts hvalHome.1 u
          have himg : (Incidence.enumerate dbHome.links.actual u).ret.toFinset.image point =
              BucketMemory.contents dbHome u := by
            ext p; simp only [Finset.mem_image, hvalHome.2.2, List.mem_toFinset, hmem]
          have hdisHome : BucketMemory.Distinct point dbHome := by
            intro a b ha hb eq
            have ha1 : a ∈ lineSet := by
              obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp ha
              have : a = i ∨ m.db.links.actual.owner a = some w := by
                have h1 : dbHome.links.actual = adj.ret.data.links.actual := rfl
                rw [h1] at hw
                cases d with
                | none => exact .inr hw
                | some tg =>
                  simp only [adj, Option.map_some, RecordKeys.adjust, hown] at hw
                  split at hw
                  · exact .inr hw
                  · have hEr := BucketMemory.erase_ok hp.toVerticalHeap point m.db hval hn.bkt.distinct i
                    have hPl := BucketMemory.place_ok hp.toVerticalHeap point _ hEr.1 i
                      (by rw [hEr.2.2.2.1, Function.update_self]) (some tg.placement.node)
                    rw [hPl.2.2.1] at hw
                    by_cases hai : a = i
                    · exact .inl hai
                    · rw [Function.update_of_ne hai, hEr.2.2.2.1, Function.update_of_ne hai] at hw
                      exact .inr hw
              rcases this with rfl | h2
              · exact (hn.liveLines a).mp (by
                  obtain ⟨b0, rb0, sb0⟩ := hn.bkt.reg.books .actual
                  exact (sb0 u a ((rb0.owns a u).mp hown)).2)
              · obtain ⟨b0, rb0, sb0⟩ := hn.bkt.reg.books .actual
                exact (hn.liveLines a).mp (sb0 w a ((rb0.owns a w).mp h2)).2
            have hb1 : b ∈ lineSet := by
              obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hb
              have : b = i ∨ m.db.links.actual.owner b = some w := by
                have h1 : dbHome.links.actual = adj.ret.data.links.actual := rfl
                rw [h1] at hw
                cases d with
                | none => exact .inr hw
                | some tg =>
                  simp only [adj, Option.map_some, RecordKeys.adjust, hown] at hw
                  split at hw
                  · exact .inr hw
                  · have hEr := BucketMemory.erase_ok hp.toVerticalHeap point m.db hval hn.bkt.distinct i
                    have hPl := BucketMemory.place_ok hp.toVerticalHeap point _ hEr.1 i
                      (by rw [hEr.2.2.2.1, Function.update_self]) (some tg.placement.node)
                    rw [hPl.2.2.1] at hw
                    by_cases hbi : b = i
                    · exact .inl hbi
                    · rw [Function.update_of_ne hbi, hEr.2.2.2.1, Function.update_of_ne hbi] at hw
                      exact .inr hw
              rcases this with rfl | h2
              · exact (hn.liveLines b).mp (by
                  obtain ⟨b0, rb0, sb0⟩ := hn.bkt.reg.books .actual
                  exact (sb0 u b ((rb0.owns b u).mp hown)).2)
              · obtain ⟨b0, rb0, sb0⟩ := hn.bkt.reg.books .actual
                exact (hn.liveLines b).mp (sb0 w b ((rb0.owns b w).mp h2)).2
            exact hn.bkt.pointInj a b ((hn.liveLines a).mpr ha1) ((hn.liveLines b).mpr hb1) eq
          have hinjP : Set.InjOn point ((Incidence.enumerate dbHome.links.actual u).ret.toFinset : Set ℕ) := by
            intro a ha b hb eq
            have haO : dbHome.links.actual.owner a = some u := (hmem a).mp (List.mem_toFinset.mp ha)
            have hbO : dbHome.links.actual.owner b = some u := (hmem b).mp (List.mem_toFinset.mp hb)
            exact hdisHome a b (by simp [haO]) (by simp [hbO]) eq
          have hcard := (hvalHome.2.1 u).2.1
          change (BucketMemory.contents dbHome u).card = (dbHome.heaps u).epoch.live at hcard
          rw [← hcard, ← himg, Finset.card_image_of_injOn hinjP, List.toFinset_card_of_nodup hnd, hlen]
        have hlenL : (BucketMemory.clear hp.toVerticalHeap dbHome u).ret.2.length ≤ (dbHome.heaps u).epoch.history := by
          rw [hclrOk.2.2.2.1, hcntEq]; exact (dbHome.heaps u).epoch.subset
        have hclrH : fleetHistory U (BucketMemory.clear hp.toVerticalHeap dbHome u).ret.1 + (dbHome.heaps u).epoch.history =
            fleetHistory U dbHome := by
          unfold fleetHistory
          rw [← Finset.add_sum_erase _ _ huMem, ← Finset.add_sum_erase _ _ huMem]
          have h0 : ((BucketMemory.clear hp.toVerticalHeap dbHome u).ret.1.heaps u).epoch.history = 0 := by
            simp [BucketMemory.clear, SecondaryStore.empty]
          have hrest : ∑ v ∈ U.erase u, ((BucketMemory.clear hp.toVerticalHeap dbHome u).ret.1.heaps v).epoch.history =
              ∑ v ∈ U.erase u, (dbHome.heaps v).epoch.history := by
            refine Finset.sum_congr rfl fun v hv => ?_
            simp [BucketMemory.clear, (Finset.mem_erase.mp hv).1]
          omega
        have hrep := history_replenish_le (hp := hp) point U
          (BucketMemory.clear hp.toVerticalHeap dbHome u).ret.1 (BucketMemory.clear hp.toVerticalHeap dbHome u).ret.2
        simp only [BucketMemory.clean]; omega
      · exact le_rfl
  have htot : fleetHistory U (RecordKeys.write hp.toVerticalHeap point m i d).ret.data.db ≤ fleetHistory U m.db + 1 := by
    omega
  have hmul := Nat.mul_le_mul_left S.spaceC htot
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

private theorem shadowDB_clean (point : ℕ → Point) (db : BucketMemory.State V)
    (hval : BucketMemory.Valid hp.toVerticalHeap point db) (u : ℕ) :
    shadowDB (BucketMemory.clean hp.toVerticalHeap point db u).ret =
      (BucketMemory.clean (costHeap D) point (shadowDB db) u).ret := by
  have hclrOk := BucketMemory.clear_ok hp.toVerticalHeap point db hval u
  have hshClr : shadowDB (BucketMemory.clear hp.toVerticalHeap db u).ret.1 =
      (BucketMemory.clear (costHeap D) (shadowDB db) u).ret.1 := by
    simp only [BucketMemory.clear, shadowDB]
    congr 1; funext v
    by_cases hvu : v = u
    · rw [hvu]; simp only [Function.update_self]; exact shadowStore_empty hp.toVerticalHeap
    · simp [hvu]
  have hrepEq : ∀ (db0 : BucketMemory.State V) (is : List ℕ),
      BucketMemory.Valid hp.toVerticalHeap point db0 →
      (∀ j ∈ is, db0.links.actual.owner j = none) → is.Nodup →
      shadowDB (BucketMemory.replenish hp.toVerticalHeap point db0 is).ret =
        (BucketMemory.replenish (costHeap D) point (shadowDB db0) is).ret := by
    intro db0 is
    induction is generalizing db0 with
    | nil => intro _ _ _; rfl
    | cons j js ih =>
      intro hv0 hfr0 hnd0
      obtain ⟨hjNot, hnd'⟩ := List.nodup_cons.mp hnd0
      have hplOk := BucketMemory.place_ok hp.toVerticalHeap point db0 hv0 j
        (hfr0 j (.head _)) (db0.links.canonical.owner j)
      have hshPl : shadowDB (BucketMemory.place hp.toVerticalHeap point db0 j (db0.links.canonical.owner j)).ret =
          (BucketMemory.place (costHeap D) point (shadowDB db0) j (db0.links.canonical.owner j)).ret := by
        cases hc0 : db0.links.canonical.owner j with
        | none => rfl
        | some w =>
          simp only [BucketMemory.place, shadowDB]
          congr 1; funext v
          by_cases hvw : v = w
          · rw [hvw]; simpa using shadowStore_put hp.toVerticalHeap (db0.heaps w) (hv0.2.1 w).1 (point j)
          · simp [hvw]
      simp only [BucketMemory.replenish]
      change shadowDB (BucketMemory.replenish hp.toVerticalHeap point
        (BucketMemory.place hp.toVerticalHeap point db0 j (db0.links.canonical.owner j)).ret js).ret =
        (BucketMemory.replenish (costHeap D) point
          (BucketMemory.place (costHeap D) point (shadowDB db0) j (db0.links.canonical.owner j)).ret js).ret
      rw [← hshPl]
      refine ih _ hplOk.1 (fun x hx => ?_) hnd'
      rw [hplOk.2.2.1, Function.update_of_ne (fun eq => hjNot (by rw [← eq]; exact hx))]
      exact hfr0 x (.tail _ hx)
  simp only [BucketMemory.clean]
  have hret2 : (BucketMemory.clear (costHeap D) (shadowDB db) u).ret.2 =
      (BucketMemory.clear hp.toVerticalHeap db u).ret.2 := rfl
  rw [hret2, ← hshClr]
  refine hrepEq _ _ hclrOk.1 (fun j hj => ?_) hclrOk.2.2.1
  rw [hclrOk.2.2.2.2.2.1 j, ite_eq_left ((hclrOk.2.2.2.2.1 j).mp hj)]

private theorem shadowDB_write (point : ℕ → Point) (m : RecordKeys.Mutable V)
    (hval : BucketMemory.Valid hp.toVerticalHeap point m.db)
    (hdis : BucketMemory.Distinct point m.db) (i : ℕ) (d : Option RecordKeys.Target) :
    shadowDB (RecordKeys.write hp.toVerticalHeap point m i d).ret.data.db =
      (RecordKeys.write (costHeap D) point ⟨m.tree, shadowDB m.db, m.bounds⟩ i d).ret.data.db := by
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
          have hvalEr := (BucketMemory.erase_ok hp.toVerticalHeap point m.db hval hdis i).1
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
        · have h1 := BucketMemory.erase_ok hp.toVerticalHeap point m.db hval hdis i
          exact (BucketMemory.place_ok hp.toVerticalHeap point _ h1.1 i
            (by rw [h1.2.2.2.1, Function.update_self]) (some tg.placement.node)).1
  let destOpt := (d.map RecordKeys.Target.placement).map RecordKeys.Placement.node
  have hvalHome : BucketMemory.Valid hp.toVerticalHeap point (BucketMemory.editHome adj.ret.data i destOpt).ret :=
    (BucketMemory.editHome_ok hp.toVerticalHeap point adj.ret.data hvalAdj i destOpt).1
  have hshHome : shadowDB (BucketMemory.editHome adj.ret.data i destOpt).ret =
      (BucketMemory.editHome adjC.ret.data i destOpt).ret := by
    simp only [BucketMemory.editHome, shadowDB, ← hshAdj]
  change shadowDB (BucketMemory.tidy hp.toVerticalHeap point (BucketMemory.editHome adj.ret.data i destOpt).ret
    (m.db.links.actual.owner i)).ret =
    (BucketMemory.tidy (costHeap D) point (BucketMemory.editHome adjC.ret.data i destOpt).ret
      (m.db.links.actual.owner i)).ret
  rw [← hshHome]
  cases hown : m.db.links.actual.owner i with
  | none => rfl
  | some u =>
    simp only [BucketMemory.tidy, BucketMemory.repair]
    by_cases hdt : (BucketMemory.editHome adj.ret.data i destOpt).ret.links.dirty u
    · have hdtS : (shadowDB (BucketMemory.editHome adj.ret.data i destOpt).ret).links.dirty u := hdt
      simp only [hdt, hdtS, ↓reduceIte]
      exact shadowDB_clean point _ hvalHome u
    · have hdtS : ¬ (shadowDB (BucketMemory.editHome adj.ret.data i destOpt).ret).links.dirty u := hdt
      simp only [hdt, hdtS, ↓reduceIte]

private theorem write_valid_db (point : ℕ → Point) (m : RecordKeys.Mutable V)
    (hval : BucketMemory.Valid hp.toVerticalHeap point m.db)
    (hdis : BucketMemory.Distinct point m.db) (i : ℕ) (d : Option RecordKeys.Target) :
    BucketMemory.Valid hp.toVerticalHeap point (RecordKeys.write hp.toVerticalHeap point m i d).ret.data.db := by
  let adj := RecordKeys.adjust hp.toVerticalHeap point m.tree m.db i (d.map RecordKeys.Target.placement)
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
        · have h1 := BucketMemory.erase_ok hp.toVerticalHeap point m.db hval hdis i
          exact (BucketMemory.place_ok hp.toVerticalHeap point _ h1.1 i
            (by rw [h1.2.2.2.1, Function.update_self]) (some tg.placement.node)).1
  let destOpt := (d.map RecordKeys.Target.placement).map RecordKeys.Placement.node
  have hvalHome : BucketMemory.Valid hp.toVerticalHeap point (BucketMemory.editHome adj.ret.data i destOpt).ret :=
    (BucketMemory.editHome_ok hp.toVerticalHeap point adj.ret.data hvalAdj i destOpt).1
  change BucketMemory.Valid hp.toVerticalHeap point
    (BucketMemory.tidy hp.toVerticalHeap point (BucketMemory.editHome adj.ret.data i destOpt).ret
      (m.db.links.actual.owner i)).ret
  cases m.db.links.actual.owner i with
  | none => exact hvalHome
  | some u =>
    simp only [BucketMemory.tidy, BucketMemory.repair]
    split
    · exact (BucketMemory.clean_ok hp.toVerticalHeap point _ hvalHome u).1
    · exact hvalHome

private theorem pktChain_erase {pktRows : Rows 12} {c : Registry.Native.Directory}
    {w : Word} {xs : List Registry.Native.Entry} {a : ℕ}
    (hch : PktChain pktRows c w xs) (hnot : a ∉ xs.map Registry.Native.Entry.address) :
    PktChain (pktRows.erase a) c w xs := by
  induction xs generalizing w with
  | nil => exact hch
  | cons y ys ih =>
    obtain ⟨hw, ⟨row, rd, r0, r1⟩, tail⟩ := hch
    have hne : y.address ≠ a := fun eq => hnot (eq ▸ .head _)
    have hnot' : a ∉ ys.map Registry.Native.Entry.address := fun hm => hnot (.tail _ hm)
    exact ⟨hw, ⟨row, (Finmap.lookup_erase_ne hne).trans rd, r0, r1⟩, ih tail hnot'⟩

private theorem pktChain_of_listAt {pktRows rest : Rows 12} {c : Registry.Native.Directory}
    {xs : List Registry.Native.Entry} {w : Word}
    {descFn : ℕ → ℕ} {ptFn : ℕ → Point}
    (hpktKeys : pktRows.keys = (xs.map Registry.Native.Entry.address).toFinset)
    (_hnd : (xs.map Registry.Native.Entry.address).Nodup)
    (hdesc : ∀ x ∈ xs, descFn x.address = c.nodes.address x.site)
    (hlist : ListAt (pktRows ∪ rest) descFn ptFn w (xs.map Registry.Native.Entry.address)) :
    PktChain pktRows c w xs := by
  have aux : ∀ (ys : List Registry.Native.Entry) (w0 : Word),
      (∀ y ∈ ys, y.address ∈ pktRows.keys) →
      (∀ y ∈ ys, descFn y.address = c.nodes.address y.site) →
      ListAt (pktRows ∪ rest) descFn ptFn w0 (ys.map Registry.Native.Entry.address) →
      PktChain pktRows c w0 ys := by
    intro ys
    induction ys with
    | nil => intro w0 _ _ hl; exact hl
    | cons y ys' ih =>
      intro w0 hsub hd0 hl
      obtain ⟨hhead, ⟨⟨row, rd, r0, r1⟩, _⟩, htail⟩ := hl
      have hyIn : y.address ∈ pktRows := Finmap.mem_keys.mp (hsub y (.head _))
      rw [Finmap.lookup_union_left hyIn] at rd
      exact ⟨hhead, ⟨row, rd, hd0 y (.head _) ▸ r0, r1⟩,
        ih _ (fun z hz => hsub z (.tail _ hz)) (fun z hz => hd0 z (.tail _ hz)) htail⟩
  exact aux xs w (fun y hy => hpktKeys ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hy)) hdesc hlist

end Helpers

/-! ### 1. Chunk Writing (`polyNavWriteChunk`) -/

section WriteChunk
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Linked list of `RecordKeys.Arc` cells living in `frame`.
Each cell `aPtr` stores:
- `aPtr[0] = .ptr (tkAddr a.line.ticket)` (so reading `[6]` yields `.ptr (c.nodes.address (.line i))`)
- `aPtr[1] = .ptr uALo` (`KeyAt12 frame uALo a.lo`)
- `aPtr[2] = .ptr uAHi` (`KeyAt12 frame uAHi a.hi`)
- `aPtr[3] = nextW` (next arc cell or `.nil`). -/
def ArcListAt12 (tkAddr : ℕ → ℕ) (lineSet : Finset ℕ) (tag : Point → ℕ) (frame : Rows 12) :
    Word → List RecordKeys.Arc → Prop
  | w, [] => w = .nil
  | w, a :: as =>
    ∃ ptr row uALo uAHi nextW,
      w = .ptr ptr ∧ frame.lookup ptr = some row ∧
      row 0 = .ptr (tkAddr a.line.ticket) ∧
      row 1 = .ptr uALo ∧ row 2 = .ptr uAHi ∧ row 3 = nextW ∧
      a.line.ticket ∈ lineSet ∧
      KeyAt12 frame uALo a.lo ∧ KeyAt12 frame uAHi a.hi ∧
      (∀ r ∈ a.lo.origin, r.Valid tag) ∧ (∀ r ∈ a.hi.origin, r.Valid tag) ∧
      ArcListAt12 tkAddr lineSet tag frame nextW as

/-- Physical `RecordKeys.Report` cell in `frame`:
- `rPtr[0] = .ptr uRLo` (`KeyOwned12 tickets frame uRLo r.lo`)
- `rPtr[1] = .ptr uRHi` (`KeyOwned12 tickets frame uRHi r.hi`)
- `rPtr[2] = arcsW` (`ArcListAt12 tkAddr lineSet tag frame arcsW r.arcs`). -/
structure ReportAt12 (tkAddr : ℕ → ℕ) (lineSet : Finset ℕ) (tag : Point → ℕ)
    (tickets frame : Rows 12) (rPtr : ℕ) (r : RecordKeys.Report) : Prop where
  hdr : ∃ row uRLo uRHi arcsW,
    frame.lookup rPtr = some row ∧
    row 0 = .ptr uRLo ∧ row 1 = .ptr uRHi ∧ row 2 = arcsW ∧
    KeyOwned12 tickets frame uRLo r.lo ∧ KeyOwned12 tickets frame uRHi r.hi ∧
    (∀ q ∈ r.lo.origin, q.Valid tag) ∧ (∀ q ∈ r.hi.origin, q.Valid tag) ∧
    ArcListAt12 tkAddr lineSet tag frame arcsW r.arcs

/-- One iteration of the arc-writing loop:
`nR 13 = ptr (addr u)`, `nR 14 = ptr uRLo`, `nR 15 = ptr uRHi`, `nR 16 = ptr curArc`,
`nR 18 = ptr uFb`, `nR 19 = .nil`. Updates `nR 16 := nextArc` and `nR 10 := notNilFlag`. -/
def writeChunkBody (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((ops [.read (nR S 16) 0 (nR S 0),
           .read (nR S 0) 6 (nR S 0),
           .read (nR S 16) 1 (nR S 2),
           .read (nR S 16) 2 (nR S 3),
           .read (nR S 16) 3 (nR S 16),
           .assignment (.copy (nR S 13) (nR S 1)),
           .assignment (.copy (nR S 14) (nR S 4)),
           .assignment (.copy (nR S 15) (nR S 5))] : Script (NavRegs S) 12).code (nR S 17))
    (.seq (nR S 17) (polyNavWrite S) (setFlag S (nR S 16) (nR S 19) (nR S 10)))

/-- Full 12-field `RecordKeys.writeChunk`:
Inputs: `nR 11 = .ptr rPtr`, `nR 12 = rootW`, `nR 18 = .ptr uFb`, `nR 19 = .nil`.
Preserves `nR 11, 12, 18, 19` and `frame`. -/
def polyNavWriteChunk (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((ops [.assignment (.copy (nR S 12) (nR S 0)),
           .read (nR S 11) 0 (nR S 1),
           .read (nR S 11) 1 (nR S 2)] : Script (NavRegs S) 12).code (nR S 17))
    (.seq (nR S 17) (polyNavLocate S)
      (.branch (.equal (nR S 0) (nR S 19))
        (Routine.skip (NavRegs S) 12)
        (.seq (nR S 17)
          ((ops [.assignment (.copy (nR S 0) (nR S 13)),
                 .read (nR S 11) 0 (nR S 14),
                 .read (nR S 11) 1 (nR S 15),
                 .read (nR S 11) 2 (nR S 16)] : Script (NavRegs S) 12).code (nR S 17))
          (.seq (nR S 17) (setFlag S (nR S 16) (nR S 19) (nR S 10))
            (.repeatWhile (.equal (nR S 10) (nR S 19)) (nR S 17) (writeChunkBody S))))))

private theorem writeChunkLoop_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m u uRLo uRHi uFb}
    {cLo cHi : RecordKeys.Key} {fb : RecordKeys.Row}
    (arcs : List RecordKeys.Arc)
    (s : Store (NavRegs S) 12) (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hval : BucketMemory.Valid hp.toVerticalHeap point m.db)
    (huMem : u ∈ rootNodes m.tree.root)
    (hfbV : fb.Valid tag) (hfb : PointAt12 frame uFb fb)
    (vexts : ∀ v ∈ rootNodes m.tree.root,
      (∀ r ∈ (m.tree.extents v).lo.origin, r.Valid tag) ∧
      (∀ r ∈ (m.tree.extents v).hi.origin, r.Valid tag))
    (hCLo : KeyOwned12 tickets frame uRLo cLo) (hCHi : KeyOwned12 tickets frame uRHi cHi)
    (harcs : ArcListAt12 tkAddr lineSet tag frame (s.reg (nR S 16)) arcs)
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
      hheap, hdis, hn, rfl, by omega, by simp [RecordKeys.writeAll, Sentinels.Symbolic.walk]; omega, fun _ _ => rfl⟩
  | cons a rest ih =>
    obtain ⟨aPtr, aRow, uALo, uAHi, nextW, h16, haRd, ha0, ha1, ha2, ha3, hiMem,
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
    obtain ⟨s2, owned2, slot2, wWr, runWr, hs2h, hdis2, hn2, hnf2, hcred2, hs2keep⟩ :=
      polyNavWrite_runs S (d := some tg) (i := a.line.ticket) s1 hheap hdis hn hval hiMem hfbV hfbS1 vexts
        ⟨huMem, vALo, vAHi, hALo, hAHi, hCLo, hCHi⟩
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
    obtain ⟨t, owned', slot', wRest, runRest, hth, hdis', hn', hnf', hcap', hcred', htkeep⟩ :=
      ih s3 hs2h hdis2 hn2 hval2 (htree2.symm ▸ huMem) (htree2.symm ▸ vexts)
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
      hnf'.trans hnf2, by simp only [List.length_cons]; omega, ?_,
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

theorem polyNavWriteChunk_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m rPtr uFb}
    {r : RecordKeys.Report} {fb : RecordKeys.Row}
    (s : Store (NavRegs S) 12) (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hval : BucketMemory.Valid hp.toVerticalHeap point m.db)
    (vroot : match m.tree.root with | .empty => True | .live h t => treeValidKeys tag h t)
    (vexts : ∀ v ∈ rootNodes m.tree.root,
      (∀ q ∈ (m.tree.extents v).lo.origin, q.Valid tag) ∧
      (∀ q ∈ (m.tree.extents v).hi.origin, q.Valid tag))
    (hfbV : fb.Valid tag) (hfb : PointAt12 frame uFb fb)
    (hr : ReportAt12 tkAddr lineSet tag tickets frame rPtr r)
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
      fleetCap resSet slot' ≤ fleetCap resSet slot + S.spaceC * r.arcs.length ∧
      work + fleetCredit resSet slot' ≤
        fleetCredit resSet slot + (polyNavRate S + 30) * zC.time ∧
      (∀ k : Fin 20, k = 11 ∨ k = 12 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  obtain ⟨rRow, uRLo, uRHi, arcsW, hrRd, hr0, hr1, hr2, hRLo, hRHi, vRLo, vRHi, harcs⟩ := hr.hdr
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
      hs2h.trans hheap, hdis, by simpa [RecordKeys.writeChunk, hloc] using hn, rfl, by omega,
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
    obtain ⟨t, owned', slot', wLoop, runLoop, hth, hdis', hn', hnf', hcap', hcred', htkeep⟩ :=
      writeChunkLoop_runs S r.arcs s4 (hs2h.trans hheap) hdis hn hval huMem hfbV hfb vexts hRLo hRHi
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
      hnf', hcap', ?_, fun k hk => (htkeep k hk).trans (hs4keep k hk)⟩
    rw [hzc, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    dsimp only [RecordKeys.edits] at *
    omega

end WriteChunk

/-! ### 2. Canonical Split Migration (`polyNavSplit` & `polyNavSplits`) -/

section SplitOps
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- One iteration of `polyNavSplit`'s packet-popping loop:
`nR 5 = curPkt`, `nR 11 = headOld`, `nR 12 = headSib`, `nR 13 = headPar`,
`nR 14 = leftHi`, `nR 15 = rightLo`, `nR 18 = uFb`, `nR 19 = .nil`.
Pops and hardware-`.release`s `curPkt`, computes `side12`, calls `polyEditHome S`,
and updates `nR 10 := notNilFlag`. -/
def splitPktBody (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((ops [.read (nR S 5) 0 (nR S 0),
           .read (nR S 5) 1 (nR S 1)] : Script (NavRegs S) 12).code (nR S 17))
    (.seq (nR S 17) (Barrier.freeReg (nR S 5))
      (.seq (nR S 17)
        ((ops [.assignment (.copy (nR S 1) (nR S 5)),
               .read (nR S 0) 6 (nR S 2),
               .read (nR S 0) 7 (nR S 3),
               .assignment (.copy (nR S 2) (embPage S (pReg 1))),
               .assignment (.copy (nR S 3) (embPage S (pReg 2))),
               .assignment (.copy (nR S 14) (embPage S (pReg 3))),
               .assignment (.copy (nR S 15) (embPage S (pReg 4))),
               .assignment (.copy (nR S 18) (embPage S (pReg 18))),
               .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).code (nR S 17))
        (.seq (nR S 17) (RegisterMap.program side12 (embPage S))
          (.seq (nR S 17)
            ((ops [.assignment (.copy (embPage S (pReg 0)) (nR S 6)),
                   .assignment (.constant 0 (nR S 8)),
                   .assignment (.constant 1 (nR S 9))] : Script (NavRegs S) 12).code (nR S 17))
            (.seq (nR S 17)
              (.branch (.equal (nR S 6) (nR S 8))
                ((assign (.copy (nR S 11) (nR S 7)) : Script (NavRegs S) 12).code (nR S 17))
                (.branch (.equal (nR S 6) (nR S 9))
                  ((assign (.copy (nR S 12) (nR S 7)) : Script (NavRegs S) 12).code (nR S 17))
                  ((assign (.copy (nR S 13) (nR S 7)) : Script (NavRegs S) 12).code (nR S 17))))
              (.seq (nR S 17) (navCallEditHome S)
                (setFlag S (nR S 5) (nR S 19) (nR S 10))))))))

/-- Full 12-field `RecordKeys.split`:
Inputs: `nR 11 = headOld`, `nR 12 = headSib`, `nR 13 = headPar`, `nR 14 = leftHi`,
`nR 15 = rightLo`, `nR 18 = uFb`, `nR 19 = .nil`.
Preserves `nR 16, 18, 19` and `frame`. -/
def polyNavSplit (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((assign (.copy (nR S 11) (embRegN S 0)) : Script (NavRegs S) 12).code (nR S 17))
    (.seq (nR S 17) (RegisterMap.program (regEnum12 .canonical) (embRegN S))
      (.seq (nR S 17)
        ((assign (.copy (embRegN S 4) (nR S 5)) : Script (NavRegs S) 12).code (nR S 17))
        (.seq (nR S 17) (setFlag S (nR S 5) (nR S 19) (nR S 10))
          (.seq (nR S 17)
            (.repeatWhile (.equal (nR S 10) (nR S 19)) (nR S 17) (splitPktBody S))
            (.seq (nR S 17)
              ((assign (.copy (nR S 11) (embFl S (hi S 1))) : Script (NavRegs S) 12).code (nR S 17))
              (RegisterMap.program (polyClean S) (embFl S)))))))

/-- Linked list of split-event cells in `evRows` (disjoint from `owned` and `frame`).
Each event cell `evPtr` stores:
- `evPtr[0] = .ptr (c.nodes.address (.head ev.old))`
- `evPtr[1] = .ptr (c.nodes.address (.head ev.sibling))`
- `evPtr[2] = .ptr (c.nodes.address (.head ev.parent))`
- `evPtr[3] = nextEv`
- `evPtr[4] = .ptr (hiExt ev.old)` (`ev.leftHigh`)
- `evPtr[5] = .ptr (loExt ev.sibling)` (`ev.rightLow`). -/
def EventChain (c : Registry.Native.Directory) (loExt hiExt : ℕ → ℕ)
    (evRows : Rows 12) : Word → List RecordKeys.Event → List ℕ → Prop
  | w, [], [] => w = .nil
  | w, ev :: evs, p :: ps =>
    ∃ row nextW,
      w = .ptr p ∧ evRows.lookup p = some row ∧
      row 0 = .ptr (c.nodes.address (.head ev.old)) ∧
      row 1 = .ptr (c.nodes.address (.head ev.sibling)) ∧
      row 2 = .ptr (c.nodes.address (.head ev.parent)) ∧
      row 3 = nextW ∧
      row 4 = .ptr (hiExt ev.old) ∧
      row 5 = .ptr (loExt ev.sibling) ∧
      EventChain c loExt hiExt evRows nextW evs ps
  | _, _, _ => False

private theorem eventChain_erase {c loExt hiExt evRows w evs ps a}
    (hch : EventChain c loExt hiExt evRows w evs ps) (hnot : a ∉ ps) :
    EventChain c loExt hiExt (evRows.erase a) w evs ps := by
  induction evs generalizing w ps with
  | nil => cases ps with | nil => exact hch | cons _ _ => exact hch.elim
  | cons ev evs' ih =>
    cases ps with
    | nil => exact hch.elim
    | cons p ps' =>
      obtain ⟨row, nextW, hw, hrd, r0, r1, r2, r3, r4, r5, htail⟩ := hch
      have hne : p ≠ a := fun eq => hnot (eq ▸ List.mem_cons_self)
      have hnot' : a ∉ ps' := fun hm => hnot (List.mem_cons_of_mem _ hm)
      exact ⟨row, nextW, hw, (Finmap.lookup_erase_ne hne).trans hrd, r0, r1, r2, r3, r4, r5, ih htail hnot'⟩

/-- One iteration of `polyNavSplits`: pop & `.release` event cell `nR 16`, run `polyNavSplit S`,
and refresh flag `nR 10`. -/
def splitsBody (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((ops [.read (nR S 16) 0 (nR S 11),
           .read (nR S 16) 1 (nR S 12),
           .read (nR S 16) 2 (nR S 13),
           .read (nR S 16) 3 (nR S 0),
           .read (nR S 16) 4 (nR S 14),
           .read (nR S 16) 5 (nR S 15)] : Script (NavRegs S) 12).code (nR S 17))
    (.seq (nR S 17) (Barrier.freeReg (nR S 16))
      (.seq (nR S 17)
        ((assign (.copy (nR S 0) (nR S 16)) : Script (NavRegs S) 12).code (nR S 17))
        (.seq (nR S 17) (polyNavSplit S) (setFlag S (nR S 16) (nR S 19) (nR S 10)))))

/-- Full 12-field `RecordKeys.splits` on a bottom-up event chain `evHead` in `nR 16`
(where the chain lists `es.reverse`), hardware-`.release`ing every event cell. -/
def polyNavSplits (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17) (setFlag S (nR S 16) (nR S 19) (nR S 10))
    (.repeatWhile (.equal (nR S 10) (nR S 19)) (nR S 17) (splitsBody S))

private theorem splitPktLoop_runs (S : PhysSecondary hp X)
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
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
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
      NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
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
      -- Step 1: read `pRow 0` → `nR 0`, `pRow 1` → `nR 1`
      let nxtW := Arena.front (xs'.map Registry.Native.Entry.address) .nil
      let s1 := (s.put (nR S 0) (.ptr (c.nodes.address (.line i)))).put (nR S 1) nxtW
      have hev1 : (ops [.read (nR S 5) 0 (nR S 0), .read (nR S 5) 1 (nR S 1)] : Script (NavRegs S) 12).exec s = some s1 := by
        simp [ops, Script.exec, Atom.exec, Store.put, h5, hlkP, hp0_eq, p1,
          nR_ne (by decide : (5 : Fin 20) ≠ 0), s1, nxtW]
      have step1 := ((ops [.read (nR S 5) 0 (nR S 0), .read (nR S 5) 1 (nR S 1)] : Script (NavRegs S) 12).sound (nR S 17) hev1).1
      have hcost1 : (ops [.read (nR S 5) 0 (nR S 0), .read (nR S 5) 1 (nR S 1)] : Script (NavRegs S) 12).cost ≤ 4 := by
        simp [ops, Script.cost]
      -- Step 2: hardware `.release (nR 5)` (`x.address`)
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
      -- Step 3: load `loBnd i, hiBnd i` and set args for `side12`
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
      -- Step 4: `side12`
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
      -- Step 5: dispatch `sideWord` into `nR 7` = `head dest`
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
      -- Step 7: `navCallEditHome S`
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
        polyEditHome_runs S (RegisterMap.gather (embFl S) s6a) (hs4h.trans hs2h') hdisO_PF hn.bkt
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
      -- Step 8: `setFlag` on `nR 5` → `nR 10`
      have step8 := setFlag_runs S (nR S 5) (nR S 19) (nR S 10) s7 ((hs7keep 19 (by omega)).trans r19)
      let s8 := s7.put (nR S 10) (if s7.reg (nR S 5) = .nil then .scalar 1 else .nil)
      have hbody := Routine.seq_runs (nR S 17) step1
        (Routine.seq_runs (nR S 17) stepFree
          (Routine.seq_runs (nR S 17) step3
            (Routine.seq_runs (nR S 17) runSideL
              (Routine.seq_runs (nR S 17) step5
                (Routine.seq_runs (nR S 17) step6
                  (Routine.seq_runs (nR S 17) step7 step8))))))
      -- Preserve `hLHi` and `hRLo` across `hkept1`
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

theorem polyNavSplit_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m uLeftHi uRightLo uFb}
    {ev : RecordKeys.Event} {fb : RecordKeys.Row}
    (s : Store (NavRegs S) 12) (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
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
      NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
        resSet lineSet slot' rootW nodeArW lineArW nodeOrder lineOrder { m with db := z.ret.data } ∧
      nonFleet owned' resSet slot' = nonFleet owned resSet slot ∧
      NonFleetKept c resSet slot slot' owned owned' ∧
      fleetCap resSet slot' ≤ fleetCap resSet slot ∧
      work + fleetCredit resSet slot' ≤
        fleetCredit resSet slot + polyNavRate S * zC.time ∧
      (∀ k : Fin 20, k = 16 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  have holdLive : Incidence.Ref.head ev.old ∈ c.nodes.live := (hn.liveHeads ev.old).mpr hevOld
  -- Step 1: copy `nR 11` → `embRegN 0`
  let s1 := s.put (embRegN S 0) (.ptr (c.nodes.address (.head ev.old)))
  have hev1 : (assign (.copy (nR S 11) (embRegN S 0)) : Script (NavRegs S) 12).exec s = some s1 := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, r11, s1]
  have step1 := ((assign (.copy (nR S 11) (embRegN S 0)) : Script (NavRegs S) 12).sound (nR S 17) hev1).1
  -- Step 2: `regEnum12 .canonical`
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
  -- Step 3 & 4: copy `embRegN 4` → `nR 5`, `setFlag` → `nR 10`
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
  -- Step 5: packet loop (`splitPktLoop_runs`)
  have hs4_5 : s4.reg (nR S 5) = frontW := by
    simp [s4, s3, Store.put, nR_ne (by decide : (5 : Fin 20) ≠ 10)]
  obtain ⟨s5, owned5, wLoop, runLoop, hs5h, hdis5, hn5, hnf5, hkept5, hwLoop, hs5keep⟩ :=
    splitPktLoop_runs S xs (book ev.old) s4 htEnumH hpktDisO hpktDisF hdis hpktKeys hxsNd horder hisLive
      hn hevOld hevSib hevPar vbnd vLHi vRLo hLHi hRLo hLHiOut hRLoOut hLHiNF hRLoNF hfbV hfb
      (hs4_5.symm ▸ hpktCh) (by rw [hs4_5]; simp [s4, s3, Store.put])
      ((hs4keep 11 (by omega)).trans r11) ((hs4keep 12 (by omega)).trans r12)
      ((hs4keep 13 (by omega)).trans r13) ((hs4keep 14 (by omega)).trans r14)
      ((hs4keep 15 (by omega)).trans r15) ((hs4keep 18 (by omega)).trans r18)
      ((hs4keep 19 (by omega)).trans r19)
  -- Step 6: `polyClean S` on `ev.old`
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
    polyClean_runs S (RegisterMap.gather (embFl S) s5a) hs5h hdis5 hn5.bkt hval5 holdLive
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
    fleetCap_clean_le hn5.bkt hbkt' hval5 (rootNodes m.tree.root).toFinset hn.resEq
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
    rw [← hrepB.size ev.old]; exact canonical_count_le_lines hn ev.old
  have hactLenLe : links5.actual.count ev.old ≤ lineSet.card :=
    actual_count_le_lines hn5 hval5 ev.old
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

/-- Helper: `RecordKeys.splits` on `es ++ [e]` runs `split` on `e` first, then `splits` on `es`. -/
private theorem splits_append_singleton {H : Type} {hp0 : VerticalHeap H D} (point : ℕ → Point)
    (bounds : RecordKeys.Bounds) (db : BucketMemory.State H)
    (es : List RecordKeys.Event) (e : RecordKeys.Event) :
    let first := RecordKeys.split hp0 point bounds db e
    let rest := RecordKeys.splits hp0 point bounds first.ret.data es
    (RecordKeys.splits hp0 point bounds db (es ++ [e])).ret.data = rest.ret.data ∧
    (RecordKeys.splits hp0 point bounds db (es ++ [e])).time = first.time + rest.time + 1 := by
  induction es with
  | nil => simp [RecordKeys.splits]; omega
  | cons a es' ih =>
    simp only [List.cons_append, RecordKeys.splits]
    obtain ⟨hd, ht⟩ := ih
    rw [hd]; exact ⟨rfl, by omega⟩

private theorem split_valid_db (point : ℕ → Point) (bounds : RecordKeys.Bounds)
    (db : BucketMemory.State V) (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (ev : RecordKeys.Event) :
    BucketMemory.Valid hp.toVerticalHeap point (RecordKeys.split hp.toVerticalHeap point bounds db ev).ret.data := by
  have auxV : ∀ (st : Registry.State) (js : List ℕ),
      BucketMemory.Valid hp.toVerticalHeap point { db with links := st } →
      BucketMemory.Valid hp.toVerticalHeap point { db with links := (RecordKeys.setHomes bounds ev st js).ret.data } := by
    intro st js
    induction js generalizing st with
    | nil => intro h; exact h
    | cons j js' ih =>
      intro hv
      simp only [RecordKeys.setHomes]
      exact ih _ (BucketMemory.editHome_ok hp.toVerticalHeap point { db with links := st } hv j
        (some (ev.dest (bounds j).1 (bounds j).2).ret)).1
  have h1 := auxV db.links (Incidence.enumerate db.links.canonical ev.old).ret hval
  exact (BucketMemory.clean_ok hp.toVerticalHeap point _ h1 ev.old).1

private theorem shadowDB_split (point : ℕ → Point) (bounds : RecordKeys.Bounds)
    (db : BucketMemory.State V) (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (ev : RecordKeys.Event) :
    shadowDB (RecordKeys.split hp.toVerticalHeap point bounds db ev).ret.data =
      (RecordKeys.split (costHeap D) point bounds (shadowDB db) ev).ret.data := by
  have auxV : ∀ (st : Registry.State) (js : List ℕ),
      BucketMemory.Valid hp.toVerticalHeap point { db with links := st } →
      BucketMemory.Valid hp.toVerticalHeap point { db with links := (RecordKeys.setHomes bounds ev st js).ret.data } := by
    intro st js
    induction js generalizing st with
    | nil => intro h; exact h
    | cons j js' ih =>
      intro hv
      simp only [RecordKeys.setHomes]
      exact ih _ (BucketMemory.editHome_ok hp.toVerticalHeap point { db with links := st } hv j
        (some (ev.dest (bounds j).1 (bounds j).2).ret)).1
  have h1 := auxV db.links (Incidence.enumerate db.links.canonical ev.old).ret hval
  exact shadowDB_clean point { db with links := (RecordKeys.splitHomes bounds ev db.links).ret.data } h1 ev.old

private theorem splitsLoop_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned evRows frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m uFb}
    {fb : RecordKeys.Row}
    (evs : List RecordKeys.Event) (evAddrs : List ℕ)
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = evRows ∪ (owned ∪ frame))
    (hevDisO : evRows.Disjoint owned) (hevDisF : evRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hevKeys : evRows.keys = evAddrs.toFinset) (hevNd : evAddrs.Nodup)
    (hevCh : EventChain c loExt hiExt evRows (s.reg (nR S 16)) evs evAddrs)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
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
      NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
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
      -- Step 1: read event fields into `nR 11..15` and `nextW` into `nR 0`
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
      -- Step 2: hardware `.release (nR 16)` (`p`)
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
      -- Step 3: copy `nR 0` → `nR 16`
      let s3 := s2.put (nR S 16) nextW
      have hev3 : (assign (.copy (nR S 0) (nR S 16)) : Script (NavRegs S) 12).exec s2 = some s3 := by
        simp [assign, Script.exec, Atom.exec, Assignment.eval, s2, s1, Store.put,
          nR_ne (by decide : (0 : Fin 20) ≠ 15), nR_ne (by decide : (0 : Fin 20) ≠ 14), s3]
      have step3 := ((assign (.copy (nR S 0) (nR S 16)) : Script (NavRegs S) 12).sound (nR S 17) hev3).1
      -- Step 4: `polyNavSplit S`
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
        polyNavSplit_runs S s3 hs2h hdisO_EF hn hval hevOld hevSib hevPar vbnd vLHi vRLo hLHi hRLo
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
      -- Step 5: `setFlag` on `nR 16` → `nR 10`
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
      -- Re-pack heap for recursive call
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

theorem polyNavSplits_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned evRows frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m uFb}
    {fb : RecordKeys.Row}
    (evs : List RecordKeys.Event) (evAddrs : List ℕ)
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = evRows ∪ (owned ∪ frame))
    (hevDisO : evRows.Disjoint owned) (hevDisF : evRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hevKeys : evRows.keys = evAddrs.toFinset) (hevNd : evAddrs.Nodup)
    (hevCh : EventChain c loExt hiExt evRows (s.reg (nR S 16)) evs evAddrs)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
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
      NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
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
    splitsLoop_runs S evs evAddrs s1 hheap hevDisO hevDisF hdisOF hevKeys hevNd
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

end SplitOps

end DCH.Unified.Bootstrap.PolyNavSplit
