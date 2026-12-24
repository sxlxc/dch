module

public import DCH.Unified.Bootstrap.Functor.NavPairJoin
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


theorem safe_arity_mul18_le_nonFleet {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {h u : ℕ} {st : RecordKeys.Store (RecordKeys.Tree h)}
    (hst : SafeStruct S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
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

theorem safe_liveNodes_card_le_nonFleet {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m}
    (hn : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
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

theorem safe_fleetCap_balance_of_same_db {S : PhysSecondary hp X}
    {c c' e e' addr addr' loExt loExt' hiExt hiExt' loBnd hiBnd tkAddr pgSlot pgSlot' point tag
      tickets owned owned' resSet resSet' lineSet slot slot' rootW rootW' nodeArW nodeArW'
      lineArW nodeOrder nodeOrder' lineOrder m tree'}
    (hn : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hn' : SafeNav S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
      resSet' lineSet slot' rootW' nodeArW' lineArW nodeOrder' lineOrder { m with tree := tree' }) :
    fleetCap resSet' slot' + S.spaceC * (rootNodes m.tree.root).toFinset.card ≤
      fleetCap resSet slot + S.spaceC * (rootNodes tree'.root).toFinset.card := by
  have h1 := fleetCap_eq_history hn.bkt.toBucketRep (rootNodes m.tree.root).toFinset hn.resEq
    (fun u hu => (hn.liveHeads u).mpr (List.mem_toFinset.mp hu))
  have h2 := fleetCap_eq_history hn'.bkt.toBucketRep (rootNodes tree'.root).toFinset hn'.resEq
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

theorem safe_fleetCap_le_of_same_db {S : PhysSecondary hp X}
    {c c' e e' addr addr' loExt loExt' hiExt hiExt' loBnd hiBnd tkAddr pgSlot pgSlot' point tag
      tickets owned owned' resSet resSet' lineSet slot slot' rootW rootW' nodeArW nodeArW'
      lineArW nodeOrder nodeOrder' lineOrder m tree'}
    (hn : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hn' : SafeNav S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
      resSet' lineSet slot' rootW' nodeArW' lineArW nodeOrder' lineOrder { m with tree := tree' }) :
    fleetCap resSet' slot' ≤ fleetCap resSet slot + S.spaceC * nonFleet owned' resSet' slot' := by
  have h := safe_fleetCap_balance_of_same_db hn hn'
  have hm := Nat.mul_le_mul_left S.spaceC (safe_liveNodes_card_le_nonFleet hn')
  dsimp only at hm
  clear * - h hm; omega

end DCH.Unified.Bootstrap.PolyNav
