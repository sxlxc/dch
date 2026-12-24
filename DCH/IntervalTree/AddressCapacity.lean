module

public import DCH.IntervalTree.AddressLayout
public import DCH.IntervalTree.MaintainedPacking
public import DCH.IntervalTree.DensityEdit
import Mathlib.Tactic

/-! The dynamic tree's actual addresses determine their separating cuts.
Half-full resident heaps on maintained partitions meet the fourth-power
bound on historical (not just current) secondary size. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed
open Set Sentinels
open scoped Classical

theorem address_cuts {g} (hg : 2≤g) (s : State) (v : s.Valid g)
    (within : ∀ x ∈ s.root.forget.keys, x ∈ Set.Icc (-1) 1) (u : ℕ) :
    ∃ cuts : Finset ℝ, cuts.card ≤ 2*g ∧ ∀ I : Range, I.lo<I.hi →
      s.root.Owns (encode I.lo) (encode I.hi) u → ∃ x ∈ cuts, x ∈ I.points := by
  cases s with | mk rt n =>
    cases rt with
    | empty => exact ⟨∅,Nat.zero_le _,fun I _ no => no.elim⟩
    | live h t =>
      let rs := Cached.records h (forget h t)
      have names : (rs.map Prod.fst).Nodup := by rw [Cached.records_names]; exact Cached.route_unique _ v.1
      have ids : ((sites h t).map Site.addr).Nodup := sites_labels h t ▸ v.2.1
      by_cases hit : ∃ site ∈ sites h t, site.addr=u
      · obtain ⟨z,hz,atU⟩ := hit
        have find (I : Range) (positive : I.lo<I.hi) (old : Owner (encode I.lo) (encode I.hi) h t u) :
            ∃ ks : Finset ℝ, (z.name,ks) ∈ rs ∧ ∃ k ∈ ks, encode I.lo≤k ∧ k≤encode I.hi := by
          have lt := strict positive
          let placed :=  (locate (encode I.lo) (encode I.hi) h t).ret
          have equal : placed=z := List.inj_on_of_nodup_map ids (locate_present ..) hz ((old.locate v.1 lt.le).trans atU.symm)
          have c := Cached.owner_cut (forget h t) v.1 _ _ lt old.both.1 old.both.2
          rw [locate_sim] at c; change ∃ ks, (placed.name,ks) ∈ rs ∧ _ at c; rwa [equal] at c
        by_cases recorded : ∃ ks, (z.name,ks) ∈ rs
        · obtain ⟨ks,rec⟩ := recorded
          obtain ⟨cap,interior⟩ := Cached.record_size hg (forget h t) v.1 within _ _ rec
          refine ⟨ks.image decode,Finset.card_image_le.trans cap.le,?_⟩
          intro I pos old
          obtain ⟨fs,seen,k,hk,l,r⟩ := find I pos old
          have member := (unique_fields rs names seen rec) ▸ hk
          refine ⟨decode k,Finset.mem_image_of_mem _ member,?_⟩
          rw [←range_correct I,finite_decode (interior k member)]
          exact ⟨EReal.coe_le_coe_iff.mpr l,EReal.coe_le_coe_iff.mpr r⟩
        · exact ⟨∅,Nat.zero_le _,fun I pos old => by obtain ⟨ks,rec,_⟩ := find I pos old; exact (recorded ⟨ks,rec⟩).elim⟩
      · exact ⟨∅,Nat.zero_le _,fun I pos old => by
          have o : Owner (encode I.lo) (encode I.hi) h t u := old
          exact (hit ⟨_,locate_present ..,o.locate v.1 (strict pos).le⟩).elim⟩

end DCH.IntervalTree.BTree.Addressed

namespace DCH.IntervalTree.Maintenance
open BTree Parametric Kinetic Finset Sentinels
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

def State.Origin {h} (s : State H) (point : ℕ → Point) (bs : Finset (Finset Point)) (parts : ∀ B, Maintained.Partition B h) :=
  ∀ i u, s.db.links.canonical.owner i=some u → ∃ B ∈ bs, ∃ c ∈ Maintained.pieces (parts B).chunks,
    point i ∈ c.lines ∧ s.bounds i=(encode c.range.lo,encode c.range.hi)

def State.Inj (s : State H) (point : ℕ → Point) :=
  ∀ i j, s.db.links.canonical.owner i≠none → s.db.links.canonical.owner j≠none → point i=point j → i=j

theorem canonical_size {g h} (hg : 2≤g) (s : State H) (wf : s.endpoints.Valid g)
    (within : ∀ x ∈ s.endpoints.root.forget.keys, x ∈ Set.Icc (-1) 1) (homes : s.Canonical)
    (registry : s.db.links.Valid) (point : ℕ → Point) (inj : s.Inj point) (bs : Finset (Finset Point))
    (parts : ∀ B, Maintained.Partition B h) (origin : s.Origin point bs parts) (u : ℕ) :
    s.db.links.canonical.count u ≤ bs.card*(2*(2*g)*(2*h)) := by
  obtain ⟨cuts,size,bound⟩ := Addressed.address_cuts hg s.endpoints wf within u
  let rows B := (Maintained.pieces (parts B).chunks).filter (fun c => decide (s.endpoints.root.Owns (encode c.range.lo) (encode c.range.hi) u))
  obtain ⟨book,good⟩ := registry.2.1
  have pops := Registry.occupants_ok good u
  let ids := Registry.occupants s.db.links.canonical u
  have small (B) : ((rows B).toFinset.biUnion Chunk.lines).card ≤ 2*(2*g)*(2*h) := by
    have sub : (rows B).Sublist (Maintained.pieces (parts B).chunks) := List.filter_sublist
    have spec := Maintained.valid (parts B)
    have nr := block_chunk_count (rows B) (spec.1.sublist sub) (fun c hc => (spec.2 c (sub.mem hc)).1) cuts
      (fun c hc => bound _ (spec.2 c (sub.mem hc)).1 (of_decide_eq_true (List.mem_filter.mp hc).2))
    have card : ((rows B).toFinset.biUnion Chunk.lines).card ≤ _ := Finset.card_biUnion_le
    have line := Finset.sum_le_sum (s := (rows B).toFinset) (fun c hc => ((spec.2 c (sub.mem (List.mem_toFinset.mp hc))).2.1).le)
    simp only [Finset.sum_const,smul_eq_mul] at line
    exact (card.trans line).trans (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (nr.trans (Nat.mul_le_mul_left _ size))))
  have included : ids.image point ⊆ bs.biUnion (fun B => (rows B).toFinset.biUnion Chunk.lines) := by
    rintro p hp; obtain ⟨i,inside,rfl⟩ := mem_image.mp hp
    have own := (pops.2 i).mp inside
    obtain ⟨B,hB,c,hc,line,ends⟩ := origin _ _ own
    have geo := (homes i u own).2; rw [ends] at geo
    exact mem_biUnion.mpr ⟨B,hB,mem_biUnion.mpr ⟨c,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc,decide_eq_true geo⟩),line⟩⟩
  have one : (ids.image point).card=ids.card := card_image_of_injOn (fun a ha b hb eq => inj a b ((pops.2 a).mp ha ▸ by simp) ((pops.2 b).mp hb ▸ by simp) eq)
  have cap := (card_le_card included).trans ((card_biUnion_le).trans (sum_le_sum (fun B _ => small B)))
  simpa [one,ids,pops.1] using cap

theorem secondary_history {j : ℕ} (hj : 256≤j) (hp : VerticalHeap H D) (s : State H) (wf : s.endpoints.Valid (degree j))
    (within : ∀ x ∈ s.endpoints.root.forget.keys, x ∈ Set.Icc (-1) 1) (homes : s.Canonical)
    (point : ℕ → Point) (store : BucketMemory.Valid hp point s.db) (inj : s.Inj point) (bs : Finset (Finset Point))
    (few : bs.card ≤ blockCap j) (parts : ∀ B, Maintained.Partition B (chunkSize j)) (origin : s.Origin point bs parts)
    (u : ℕ) (dense : ¬s.db.links.dirty u) : (s.db.heaps u).epoch.history ≤ j^4 := by
  have params := epoch_parameters hj
  have canon := canonical_size params.1 s wf within homes store.1 point inj bs parts origin u
  have pop := Registry.populations store.1 u
  obtain ⟨book,rep⟩ := store.1.2.1
  have key := Registry.occupants_ok rep u
  have sub : Registry.fixed s.db.links u ⊆ Registry.occupants s.db.links.canonical u := fun i hi =>
    (key.2 i).mpr ((pop.2.2.2.1 i).mp hi).2
  have fixed := Finset.card_le_card sub
  have actual : (BucketMemory.contents s.db u).card ≤ s.db.links.actual.count u := by
    obtain ⟨_,r⟩ := store.1.1
    have loc := Registry.occupants_ok r u
    have subset : BucketMemory.contents s.db u ⊆ (Registry.occupants s.db.links.actual u).image point := by
      intro p mem; obtain ⟨i,atU,eq⟩ := (store.2.2 _ _).mp mem; exact mem_image.mpr ⟨i,(loc.2 i).mpr atU,eq⟩
    exact (card_le_card subset).trans (card_image_le.trans loc.1.le)
  have n := (s.db.heaps u).epoch.density
  have live := (store.2.1 u).2.1
  change (BucketMemory.contents s.db u).card = _ at live
  unfold Registry.State.dirty at dense
  have rate := Nat.mul_le_mul_right (2*(2*degree j)*(2*chunkSize j)) few
  have bound := params.2.2.2.2
  rw [pop.2.1,key.1] at fixed
  nlinarith

end DCH.IntervalTree.Maintenance
