module

public import DCH.Hull.ChartBucketArchive
import Mathlib.Tactic

/-! The history bound for a completed write also covers the intermediate
attachment. Evacuating a different page can only add to the destination.
If the destination equals the old owner, editing its canonical link
cannot make a dense bucket dirty. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets
open PointerMachine HeapFrame IntervalTree Parametric
open IntervalTree.Sentinels.Symbolic.RecordKeys
open IntervalTree.BucketMemory (Valid Distinct)
open IntervalTree.BucketMemory.Native (UniqueAt absent put_epoch)
open scoped Classical

private theorem replenish_history (point : ℕ→Point) (db : DB) (xs : List ℕ) (v : ℕ) :
    (db.heaps v).epoch.history≤
      ((BucketMemory.replenish baseHeap.toVerticalHeap point db xs).ret.heaps v).epoch.history := by
  induction xs generalizing db with
  | nil => exact le_rfl
  | cons i xs ih =>
    apply LE.le.trans _ (ih (BucketMemory.place baseHeap.toVerticalHeap point db i (db.links.canonical.owner i)).ret)
    cases db.links.canonical.owner i with
    | none => exact le_rfl
    | some u =>
      by_cases eq : v=u
      · subst v
        simp only [BucketMemory.place,Function.update_self,SecondaryStore.put]
        split
        · exact le_rfl
        · exact Nat.le_succ _
      · simp [BucketMemory.place,eq]

private theorem repair_history (point : ℕ→Point) (db : DB) {u v : ℕ} (diff : v≠u) :
    (db.heaps v).epoch.history≤
      ((BucketMemory.repair baseHeap.toVerticalHeap point db u).ret.heaps v).epoch.history := by
  by_cases dirty : db.links.dirty u
  · simp only [BucketMemory.repair,dirty,ite_true,BucketMemory.clean]
    apply LE.le.trans _ (replenish_history ..)
    simp [BucketMemory.clear,diff]
  · simp [BucketMemory.repair,dirty]

private theorem same_dense {s t : Registry.State} {i u : ℕ}
    (ok : s.Valid) (next : t.Valid) (clean : ¬s.dirty u)
    (same : t.actual.owner=s.actual.owner)
    (home_ : t.canonical.owner=Function.update s.canonical.owner i (some u)) :
    ¬t.dirty u := by
  have before := Registry.populations ok u
  have after_ := Registry.populations next u
  have sub : Registry.extra t u ⊆ Registry.extra s u := by
    intro j hj
    obtain ⟨live,wrong⟩ := (after_.2.2.1 j).mp hj
    rw [home_] at wrong
    by_cases eq : j=i
    · simp [eq] at wrong
    rw [Function.update_of_ne eq] at wrong
    exact (before.2.2.1 j).mpr ⟨same ▸ live,wrong⟩
  have more : Registry.fixed s u ⊆ Registry.fixed t u := by
    intro j hj
    obtain ⟨live,home_0⟩ := (before.2.2.2.1 j).mp hj
    apply (after_.2.2.2.1 j).mpr
    rw [same,home_]
    refine ⟨live,?_⟩
    by_cases eq : j=i <;> simp [eq,home_0]
  exact (Registry.dense_iff next u).mpr ((Finset.card_le_card sub).trans
    (((Registry.dense_iff ok u).mp clean).trans (Finset.card_le_card more)))

variable {c : Config} {h q : Rows 6} {m : Fleet} {epoch : Epoch} {fb : Row} {i u : ℕ}

private theorem history_put (valid : Valid baseHeap.toVerticalHeap c.point epoch.db)
    (unique : UniqueAt c.point epoch.db i) (fresh : epoch.db.links.actual.owner i=none) (v : ℕ) :
    ((placed c epoch i v).db.heaps v).epoch.history=(epoch.db.heaps v).epoch.history+1 := by
  have put := put_epoch (valid.2.1 v) (c.point i) (absent valid fresh unique v)
  simp only [placed,BucketMemory.place,Function.update_self,put,Rebuild.Epoch.insert]

private theorem same_history (a : Archive c h m epoch q fb) (own : epoch.db.links.actual.owner i=some u) :
    let mid := (home (moved c epoch i u) i (some u)).db
    (BucketMemory.repair baseHeap.toVerticalHeap c.point mid u).ret=mid := by
  have erased := BucketMemory.erase_ok _ _ _ a.index.valid a.index.distinct i
  have put := BucketMemory.place_ok _ _ _ erased.1 i (a.index.removed_fresh own).1 (some u)
  have edit := BucketMemory.editHome_ok _ _ _ put.1 i (some u)
  have live := put.2.2.1
  rw [erased.2.2.2.1,Function.update_idem] at live
  have stable : Function.update epoch.db.links.actual.owner i (some u)=epoch.db.links.actual.owner := by
    funext j
    by_cases eq : j=i <;> simp [eq,own]
  rw [stable] at live
  have canon := edit.2.2.1
  rw [put.2.1,erased.2.2.1] at canon
  have good : ¬(home (moved c epoch i u) i (some u)).db.links.dirty u :=
    same_dense a.index.valid.1 edit.1.1 (a.dense u) live canon
  simp [BucketMemory.repair,good]

theorem Archive.insertion_room (a : Archive c h m epoch q fb) {v : IntervalTree.Sentinels.Symbolic.Target}
    (unique : UniqueAt c.point epoch.db i) (fresh : epoch.db.links.actual.owner i=none)
    (bound : Bounded c (written c epoch i (some v))) :
    (epoch.db.heaps v.placement.node).epoch.history+1≤c.exponent^4 := by
  have same : changed c epoch i (some v)=placed c epoch i v.placement.node := by
    rw [changed,←effect_output]
    simp only [packet,Option.map_some,effect,fresh];rfl
  have limit := bound v.placement.node
  unfold written revised reassigned at limit
  rw [fresh,same] at limit
  rw [←history_put a.index.valid unique fresh]
  exact limit

theorem Archive.transfer_room (a : Archive c h m epoch q fb) {v : IntervalTree.Sentinels.Symbolic.Target}
    (own : epoch.db.links.actual.owner i=some u)
    (fail : fits c epoch u (Placement.named c.tag v.placement)=false)
    (bound : Bounded c (written c epoch i (some v))) :
    ((removed c epoch i).db.heaps v.placement.node).epoch.history+1≤c.exponent^4 := by
  have same : changed c epoch i (some v)=moved c epoch i v.placement.node := by
    rw [changed,←effect_output]
    simp only [packet,Option.map_some,effect,own,decideChange,fail];rfl
  have limit := bound v.placement.node
  unfold written revised reassigned at limit
  rw [own,same] at limit
  have valid := (BucketMemory.erase_ok _ _ _ a.index.valid a.index.distinct i).1
  obtain ⟨empty,uniq⟩ := a.index.removed_fresh own
  rw [←history_put (epoch:=removed c epoch i) valid uniq empty]
  change ((BucketMemory.repair baseHeap.toVerticalHeap c.point
    (home (moved c epoch i v.placement.node) i (some v.placement.node)).db u).ret.heaps
      v.placement.node).epoch.history≤_ at limit
  generalize v.placement.node = j at limit ⊢
  by_cases eq : j=u
  · subst j
    rw [same_history a own] at limit
    exact limit
  · exact (repair_history c.point (home (moved c epoch i j) i (some j)).db eq).trans limit

end DCH.Primal.Physical.ChartIndex.Buckets
