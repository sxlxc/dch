module

public import DCH.Merger.CertificateSideEvents
public import DCH.Merger.Machine.CertificateChanges
public import DCH.Merger.Machine.BridgeIndexInvariant

/-! Connect the native difference queues to Phase I. Every changed
finite event has one addressed row. In an ordinary neighbor-guarded slab
the end rays remain unchanged, so these are the full event differences. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CertificateDifference
open PointerMachine FingerTree.Code SourceSplice Overlay CertificateEventDelta Historical Set
open scoped Classical

/-- The local stream represents every certificate column in order.
Adjacent bands may share a row for their common boundary. -/
structure Resident {S T H} (h : Storage) (bs : List (SiteBand S T H)) (xs : List Row) : Prop where
  ordered : Ordered xs
  columns : ∀ x, x∈xs.map Prod.snd ↔ x∈CertificateEventDelta.columns bs
  volume : xs.length≤(CertificateEventDelta.columns bs).length
  stream : Stream h xs
  distinct : (addresses xs).Nodup

theorem Resident.occurrences {S T H U lo hi h xs} {bs : List (SiteBand S T H)} (tile : SiteBand.Tiling U lo hi bs)
    (same : xs.map Prod.snd=CertificateEventDelta.columns bs) (stream : Stream h xs) (distinct : (addresses xs).Nodup) :
    Resident h bs xs :=
  ⟨List.pairwise_map.mp (same ▸ (column_order tile).1),fun _ => by rw [same],
    by simp [←same],stream,distinct⟩

theorem Resident.unique_columns {S T H h xs} {bs : List (SiteBand S T H)} (ordered : Ordered xs)
    (keys : ∀ x, x∈xs.map Prod.snd ↔ x∈CertificateEventDelta.columns bs) (unique : (xs.map Prod.snd).Nodup)
    (stream : Stream h xs) (distinct : (addresses xs).Nodup) : Resident h bs xs := by
  have subsets : (xs.map Prod.snd).toFinset ⊆ (CertificateEventDelta.columns bs).toFinset :=
    fun x hx => List.mem_toFinset.mpr ((keys x).mp (List.mem_toFinset.mp hx))
  have size := (Finset.card_le_card subsets).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup unique,List.length_map] at size
  exact ⟨ordered,keys,size,stream,distinct⟩

def labelled (S : Finset Point) (xs : List Row) := xs.map (fun x => (x.1,atColumn S x.2))

theorem labelled_keys (S : Finset Point) (xs : List Row) :
    (labelled S xs).map Prod.snd=(xs.map Prod.snd).map (atColumn S) := by
  simp [labelled,List.map_map,Function.comp_def]

private theorem labels {S V T G H U W lo hi} {prior : List (SiteBand S V G)} {next : List (SiteBand S T H)}
    (old : SiteBand.Tiling U lo hi prior) (now : SiteBand.Tiling W lo hi next) {h xs ys}
    (rx : Resident h prior xs) (ry : Resident h next ys) :
    let out := labelled S (changed xs ys)
    (out.map Prod.snd).Nodup ∧ (out.map Prod.snd).toFinset = bandTags lo hi prior \ bandTags lo hi next := by
  have ox : Ordered xs := rx.ordered
  have oy : Ordered ys := ry.ordered
  obtain ⟨nd,mem⟩ := changed_columns xs ys ox oy
  have inj : Function.Injective (atColumn S) := fun x y same => congrArg (fun z : Tagged => z.point.1) same
  dsimp only
  rw [labelled_keys,columns_tags old,columns_tags now]
  refine ⟨nd.map inj,?_⟩
  ext z
  simp only [List.mem_toFinset,List.mem_map,Finset.mem_sdiff,mem,rx.columns,ry.columns]
  grind

/-- Both queues from the native extractor, with no repeated tag and
with the changed rows linked through scratch field four. -/
structure Queues (s t : Mem) (S : Finset Point) (xs ys : List Row) (lost fresh : Finset Tagged) : Prop where
  run : both.Runs s t (90*(xs.length+ys.length)+23) s.size
  keys : t.heap.keys=s.heap.keys
  lostHead : t.reg 42=nextAt (addresses (changed xs ys)) .nil
  lostLinks : Links t.heap 4 (addresses (changed xs ys)) .nil
  newHead : t.reg 20=nextAt (addresses (changed ys xs)) .nil
  newLinks : Links t.heap 4 (addresses (changed ys xs)) .nil
  frame : ∀ a f, f≠4 → read t.heap a f=read s.heap a f
  nil_ : t.reg 5=s.reg 5
  zero : t.reg 19=s.reg 19
  pivot : t.reg 0=s.reg 0
  successor : t.reg 3=s.reg 3
  lostLabels : ((labelled S (changed xs ys)).map Prod.snd).toFinset=lost
  freshLabels : ((labelled S (changed ys xs)).map Prod.snd).toFinset=fresh
  lostOnce : ((labelled S (changed xs ys)).map Prod.snd).Nodup
  freshOnce : ((labelled S (changed ys xs)).map Prod.snd).Nodup

/-- Run on the complete unfiltered pair of certificate streams. -/
theorem extract {S V T G H U W lo hi} {prior : List (SiteBand S V G)} {next : List (SiteBand S T H)}
    (old : SiteBand.Tiling U lo hi prior) (now : SiteBand.Tiling W lo hi next) (s : Mem) {xs ys}
    (rx : Resident s.heap prior xs) (ry : Resident s.heap next ys)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (cur : s.reg 36=Incidence.head xs) (opp : s.reg 38=Incidence.head ys) :
    ∃ t, Queues s t S xs ys (bandTags lo hi prior \ bandTags lo hi next) (bandTags lo hi next \ bandTags lo hi prior) := by
  have ox : Ordered xs := rx.ordered
  have oy : Ordered ys := ry.ordered
  obtain ⟨t,run,keys,hd,links,hd',links',frame,nilEq,zeroEq,pivot,successor,_⟩ := both_run s xs ys ox oy rx.stream ry.stream rx.distinct ry.distinct nil_ zero cur opp
  have a := labels old now rx ry
  have b := labels now old ry rx
  exact ⟨t,run,keys,hd,links,hd',links',frame,nilEq,zeroEq,pivot,successor,a.2,b.2,a.1,b.1⟩

/-- A public archive address map can identify the retained representative
of each multiply-reported boundary. Then the physical queues satisfy
the index's row-and-tag membership predicate directly. -/
theorem queue_names (S : Finset Point) (xs ys : List Row) (ox : Ordered xs) (oy : Ordered ys)
    (addr : Tagged→ℕ) (located : ∀ x∈uniqueRows xs, addr (atColumn S x.2)=x.1) :
    EventIndex.Names (labelled S (changed xs ys)) addr ((labelled S (changed xs ys)).map Prod.snd).toFinset := by
  intro i z
  have has (j : ℕ) (y : Tagged) (m : (j,y)∈labelled S (changed xs ys)) : addr y=j := by
    obtain ⟨x,ind,eq⟩ := List.mem_map.mp m
    have same := located x ((minus_mem _ _ (ox.sublist (unique_sublist xs)) oy x).mp (List.mem_reverse.mp ind)).1
    exact (congrArg addr (congrArg Prod.snd eq)).symm.trans (same.trans (congrArg Prod.fst eq))
  constructor
  · intro m
    exact ⟨has i z m,List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Prod.snd) m)⟩
  · rintro ⟨rfl,member⟩
    obtain ⟨⟨j,_⟩,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    exact (has j _ m).symm ▸ m

end DCH.Merger.Physical.BridgeCode.CertificateDifference
