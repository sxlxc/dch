module

public import DCH.Merger.Machine.BridgeSeedCover

/-! Separation of the actual per-source lookup keys follows from the
disjoint open spans of the two old public edges. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set BypassTable Overlay
open scoped Classical
namespace IncidentSeed

def inSpan (k e : Point×Point) := e.1.1≤min k.1.1 k.2.1 ∧ max k.1.1 k.2.1≤e.2.1

theorem fixed_bounds {V S p} (u : IncidentSeed V S p) (pv : p∈V) : inSpan u.fixedPair u.edge := by
  cases u with
  | left r a b own edge ev =>
    obtain ⟨_,_,lo,gap,hi,_,_⟩ := ev.sources edge pv own
    exact ⟨le_min (lo.trans (gap.le)) edge.2.2.1.le,max_le hi le_rfl⟩
  | right l a b own edge ev =>
    obtain ⟨_,_,lo,gap,hi,_,_⟩ := ev.sources edge own pv
    exact ⟨le_min lo le_rfl,max_le (gap.le.trans hi) edge.2.2.1.le⟩

theorem edited_bounds {V S T : Finset Point} {v : SpliceView} (h : v.Valid V T) (pv : v.old∈V)
    (u : IncidentSeed V S v.old) {k : Point×Point} (m : u.editedPair v=some k) : inSpan k u.edge := by
  cases u with
  | left r a b own edge ev =>
    by_cases dead : a=v.old
    · simp [editedPair,dead] at m
    obtain ⟨t,neighbor,rfl⟩ := Option.map_eq_some_iff.mp (show v.rightEnd.map (a,·)=some k by simpa [editedPair,dead] using m)
    obtain ⟨av,_,lo,gap,hi,_,_⟩ := ev.sources edge pv own
    have pivot := (h.before.vertices v.old).mp (by simp [SpliceView.oldList])
    have strict := lt_of_le_of_ne lo (fun eq => dead (upperVertex_x_injective av pivot eq.symm))
    have rel := h.right_target_covers neighbor av strict
    exact ⟨le_min lo (h.right_target_bounds neighbor).le,max_le (gap.le.trans hi) (rel.trans (gap.le.trans hi))⟩
  | right l a b own edge ev =>
    by_cases dead : b=v.old
    · simp [editedPair,dead] at m
    obtain ⟨t,neighbor,rfl⟩ := Option.map_eq_some_iff.mp (show v.leftEnd.map (b,·)=some k by simpa [editedPair,dead] using m)
    obtain ⟨_,bv,lo,gap,hi,_,_⟩ := ev.sources edge own pv
    have pivot := (h.before.vertices v.old).mp (by simp [SpliceView.oldList])
    have strict := lt_of_le_of_ne hi (fun eq => dead (upperVertex_x_injective bv pivot eq))
    have rel := h.left_target_covers neighbor bv strict
    exact ⟨le_min (lo.trans gap.le) ((lo.trans gap.le).trans rel),max_le hi (h.left_target_bounds neighbor).le⟩

end IncidentSeed

theorem SeedPacket.separated {V S T : Finset Point} {v : SpliceView} (P : SeedPacket V S v.old)
    (h : v.Valid V T) (pv : v.old∈V) (d g : Bool) : GeometricallySeparated (P.pairs v d g) := by
  let entry (u : IncidentSeed V S v.old) := if g=d then u.editedPair v else some u.fixedPair
  have recorded (k) (m : k∈P.pairs v d g) : ∃ u∈P.rows, entry u=some k ∧ IncidentSeed.inSpan k u.edge := by
    have raw := (Finset.mem_filter.mp m).1
    by_cases eq : g=d
    · obtain ⟨u,member,stored⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp (show k∈P.edited v by simpa only [eq,ite_true] using raw))
      exact ⟨u,member,by simpa only [entry,eq,ite_true] using stored,u.edited_bounds h pv stored⟩
    · obtain ⟨u,member,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (show k∈P.fixed by simpa only [eq,ite_false] using raw))
      exact ⟨u,member,by simp [entry,eq],u.fixed_bounds pv⟩
  intro a am b bm ne
  obtain ⟨u,um,ue,ul,ur⟩ := recorded a am
  obtain ⟨w,wm,we,wl,wr⟩ := recorded b bm
  have distinct : u.edge≠w.edge := by
    intro eq
    have same := (List.nodup_map_iff_inj_on P.unique.of_map).mp P.unique u um w wm eq
    exact ne (Option.some.inj (ue.symm.trans (same ▸ we)))
  exact (DCH.Merger.edges_ordered upperVertex_x_injective u.adjacent w.adjacent distinct).imp
    (fun e => ur.trans (e.trans wl)) (fun e => wr.trans (e.trans ul))

end DCH.Merger.Physical.BridgeCode
