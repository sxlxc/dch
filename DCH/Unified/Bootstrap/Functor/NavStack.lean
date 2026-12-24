module

public import DCH.Unified.Bootstrap.Functor.NavLimits
public import DCH.Unified.Bootstrap.PolyNavPutStep
import all DCH.Unified.Bootstrap.PolyNavPutStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyNavPutStep
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open Cslib.Algorithms.Lean
open IntervalTree.Sentinels.Symbolic RecordKeys
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (nodeId)
open DCH.IntervalTree.BTree (Growth)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open DCH.Unified.Bootstrap.CostShadow
open DCH.Unified.Bootstrap.PolyFleet
open DCH.Unified.Bootstrap.PolyPage
open DCH.Unified.Bootstrap.PolyPageOps
open DCH.Unified.Bootstrap.PolyPageEdit
open DCH.Unified.Bootstrap.PolyPageRepair
open DCH.Unified.Bootstrap.PolyNav
open DCH.Unified.Bootstrap.PolyNavSplit
open DCH.Unified.Bootstrap.PolyNavAlloc
open DCH.Unified.Bootstrap.PolyNavZipper
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}


theorem safe_ascentStack_card_le_nonFleet {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      nodeArW lineArW nodeOrder lineOrder db bounds liveNodes extents}
    {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
    {up : AscentPath h cur hRoot tRoot} {stkRows : Rows 12} {stkW : Word}
    (hst : SafeStruct S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes)
    (hsub : ∀ u ∈ up.outsideNodes, u ∈ liveNodes)
    (hnd : up.outsideNodes.Nodup)
    (hanc : AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned extents up)
    (hastk : AscentStack addr pgSlot tickets stkRows stkW up) :
    stkRows.keys.card ≤ nonFleet owned resSet slot := by
  have hsum : stkRows.keys.card ≤ ∑ u ∈ up.outsideNodes.toFinset, (pgSlot u).rows.keys.card := by
    induction hastk with
    | top => simp [AscentPath.outsideNodes]
    | @step h0 hRoot0 cur0 tRoot0 u st focus hcur hclose up0 sf tipNd tipSet sfRow
        pgStkRows restStkRows pgStkW prevSfW pgStkAddrs
        _ hsfDisPg hsfDisRest hdisPgRest hpgStkKeys htip hpgStk _ ih =>
      obtain ⟨_, _, _, _, _, hpgAt, _, _, hanc0⟩ := hanc
      simp only [AscentPath.outsideNodes, List.cons_append] at hnd hsub ⊢
      obtain ⟨huNotRest, hrestNd⟩ := List.nodup_cons.mp hnd
      have hupNd : up0.outsideNodes.Nodup := (List.nodup_append.mp hrestNd).2.1
      have hih := ih (fun v hv => hsub v (List.mem_cons_of_mem _ (List.mem_append_right _ hv))) hupNd hanc0
      have hdis1 : (Finmap.singleton sf sfRow).Disjoint (pgStkRows ∪ restStkRows) := fun x hx1 hx2 => by
        have hxeq : x = sf := Finset.mem_singleton.mp (Finmap.keys_singleton .. ▸ Finmap.mem_keys.mpr hx1)
        subst hxeq
        exact (Finmap.mem_union.mp hx2).elim
          (fun hm => hsfDisPg (Finmap.mem_keys.mpr hm))
          (fun hm => hsfDisRest (Finmap.mem_keys.mpr hm))
      have hcardStk : (Finmap.singleton sf sfRow ∪ (pgStkRows ∪ restStkRows)).keys.card =
          1 + pgStkAddrs.length + restStkRows.keys.card := by
        rw [rows_union_card hdis1, rows_union_card hdisPgRest, Finmap.keys_singleton, Finset.card_singleton,
          hpgStkKeys, List.toFinset_card_of_nodup hpgStk.meta_.1]
        omega
      have hlenLe : 1 + pgStkAddrs.length ≤ (pgSlot u).rows.keys.card := by
        have h1 := seekStack_len_le_card hpgStk
        have h2 : pgStkAddrs.length = focus.path.length := hpgStk.meta_.2.1
        have h3 : 1 ≤ tipSet.card := Finset.card_pos.mpr ⟨tipNd, htip.root_mem⟩
        rw [hpgAt.keys]; omega
      have huNotUp : u ∉ up0.outsideNodes.toFinset := fun hm =>
        huNotRest (List.mem_append_right _ (List.mem_toFinset.mp hm))
      have hsubSet : insert u up0.outsideNodes.toFinset ⊆
          (u :: (focus.path.flatMap (fun f => (frameItems f).flatMap (fun c => treeNodes h0 c.data)) ++
            up0.outsideNodes)).toFinset := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxUp
        · exact List.mem_toFinset.mpr List.mem_cons_self
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_toFinset.mp hxUp)))
      have hsumLe := Finset.sum_le_sum_of_subset (f := fun v => (pgSlot v).rows.keys.card) hsubSet
      rw [Finset.sum_insert huNotUp] at hsumLe
      omega
  have hdis : Set.PairwiseDisjoint (↑up.outsideNodes.toFinset : Set ℕ) (fun u => (pgSlot u).rows.keys) := by
    intro u hu v hv hne
    exact (hst.nodeOwnDisj u (hsub u (List.mem_toFinset.mp hu)) v (hsub v (List.mem_toFinset.mp hv)) hne).mono
      Finset.subset_union_right Finset.subset_union_right
  refine hsum.trans ?_
  rw [← Finset.card_biUnion hdis, nonFleet, hst.ownedPartition]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨u, hu, hxU⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr (hsub u (List.mem_toFinset.mp hu)),
      Finset.mem_union_right _ hxU⟩)))

end DCH.Unified.Bootstrap.PolyNavPutStep
