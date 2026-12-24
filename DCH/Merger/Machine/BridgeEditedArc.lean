module

public import DCH.Merger.Machine.BridgeSurvivingArc
public import DCH.Merger.SpliceBypass
public import DCH.Merger.SpliceLocality
public import DCH.Merger.LiveBypasses

/-! Protection of the edited source. A saved arc whose strict interior
preserves its old neighboring links contains no new public contact. On
the reverse approach, the surviving opposite old contact bounds the walk. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set BypassTable
open scoped Classical

structure EditedArc (S T : Finset Point) (src dst : Point) : Prop where
  source : src∈upperVertices S
  target : dst∈upperVertices S
  unequal : ∀ q∈upperHull S∩upperHull T,q.1∉Ioo (min src.1 dst.1) (max src.1 dst.1)
  hidden : ∀ q∈S,q∈upperVertices (S∪T : Finset Point) → q.1∉Ioo (min src.1 dst.1) (max src.1 dst.1)
  leftBarrier : src.1<dst.1 → ∀ l r : Point, Adjacent (upperVertices (S∪T : Finset Point)) l r → l∈S → dst.1<r.1 → dst.1≤l.1
  rightBarrier : dst.1<src.1 → ∀ l r : Point, Adjacent (upperVertices (S∪T : Finset Point)) l r → r∈S → l.1<dst.1 → r.1≤dst.1

theorem Origin.left_edited_skipped {S T a b L R e src dst} (origin : Origin e S T a b (savedLookups S T a b L R))
    (arc : EditedArc S T src dst) (pair : (src,dst)∈savedPairs L) (sep : GeometricallySeparated (savedPairs L))
    (ev : BridgeEvent S T e.finish.1 e.finish.2 a b) (edge : Adjacent (upperVertices (S∪T : Finset Point)) e.finish.1 e.finish.2)
    (ls : e.finish.1∈S) (rt : e.finish.2∈T) {i} (moved : (false,i)∈e.result.departures) :
    (e.A.node i).point.1∉Ioo (min src.1 dst.1) (max src.1 dst.1) := by
  intro inside
  have avoid := arc.unequal
  have hidden := arc.hidden e.finish.1 ls edge.1
  rcases le_total dst.1 src.1 with le|le
  · rw [min_eq_right le,max_eq_left le] at inside avoid hidden
    have start := ev.starts_avoid.1 dst src arc.source avoid
    obtain ⟨after,hi⟩ := origin.left_overshoot arc.source arc.target pair sep start moved inside
    exact hidden ⟨inside.1.trans after,hi⟩
  · rw [min_eq_left le,max_eq_right le] at inside avoid
    have start := ev.starts_avoid.1 src dst arc.target avoid
    have pos := (origin.left_position moved).2
    have beyond : dst.1≤a.1 := le_of_not_gt (fun before => start ⟨inside.1.trans_le pos,before⟩)
    obtain ⟨_,_,_,ab,br,_,_⟩ := ev.sources edge ls rt
    have goal := arc.leftBarrier (inside.1.trans inside.2) _ _ edge ls (beyond.trans_lt (ab.trans_le br))
    exact origin.left_far arc.source arc.target pair sep start goal moved inside

theorem Origin.right_edited_skipped {S T a b L R e src dst} (origin : Origin e T S a b (savedLookups T S a b L R))
    (arc : EditedArc S T src dst) (pair : (src,dst)∈savedPairs R) (sep : GeometricallySeparated (savedPairs R))
    (ev : BridgeEvent T S e.finish.1 e.finish.2 a b) (edge : Adjacent (upperVertices (T∪S : Finset Point)) e.finish.1 e.finish.2)
    (lt_ : e.finish.1∈T) (rs : e.finish.2∈S) {i} (moved : (true,i)∈e.result.departures) :
    (e.B.node i).point.1∉Ioo (min src.1 dst.1) (max src.1 dst.1) := by
  intro inside
  have avoid (q) (m : q∈upperHull T∩upperHull S) := arc.unequal q ⟨m.2,m.1⟩
  have swapped : Adjacent (upperVertices (S∪T : Finset Point)) e.finish.1 e.finish.2 := Finset.union_comm T S ▸ edge
  have hidden := arc.hidden e.finish.2 rs swapped.2.1
  rcases le_total src.1 dst.1 with le|le
  · rw [min_eq_left le,max_eq_right le] at inside avoid hidden
    have start := ev.starts_avoid.2 src dst arc.source avoid
    obtain ⟨lo,before⟩ := origin.right_overshoot arc.source arc.target pair sep start moved inside
    exact hidden ⟨lo,before.trans inside.2⟩
  · rw [min_eq_right le,max_eq_left le] at inside avoid
    have start := ev.starts_avoid.2 dst src arc.target avoid
    have pos := (origin.right_position moved).2
    have before : b.1≤dst.1 := le_of_not_gt (fun after => start ⟨after,pos.trans_lt inside.2⟩)
    obtain ⟨_,_,la,ab,_,_,_⟩ := ev.sources edge lt_ rs
    have goal := arc.rightBarrier (inside.1.trans inside.2) _ _ swapped rs (la.trans_lt (ab.trans_le before))
    exact origin.right_far arc.source arc.target pair sep start goal moved inside

theorem old_front {S T : Finset Point} {v : SpliceView} (h : v.Valid S T) {q} (outside : v.Outside q.1)
    (now : q∈upperHull T) : q∈upperHull S := by
  have refl := (h.outside_clipped ∅ outside).2.2
  simpa [upperHull,clippedRegion] using refl.mpr (by simpa [clippedRegion,upperHull] using now)

theorem new_vertex {S T : Finset Point} {v : SpliceView} (h : v.Valid S T) {q : Point} (now : q∈T) : q∈upperVertices T :=
  (h.after.vertices q).mp ((h.after.inputs q).mpr now)

theorem EditedArc.deleted_left {S V T : Finset Point} {v : SpliceView} (h : v.Valid V S)
    (shrink : upperClosure S⊆upperClosure V) (dis : Disjoint S T) {src b r dst : Point}
    (before : BridgeEvent V T v.old r src b) (edge : Adjacent (upperVertices (V∪T : Finset Point)) v.old r)
    (pivot : v.old∈V) (other : r∈T) (neighbor : v.rightEnd=some dst) (live : src≠v.old) :
    EditedArc S T src dst := by
  obtain ⟨arc⟩ := SurvivingArc.left before edge pivot other
  obtain ⟨_,_,base,ab,br,_,_⟩ := before.sources edge pivot other
  have strict : v.old.1<src.1 := lt_of_le_of_ne base (fun eq => live (upperVertex_x_injective arc.source arc.own_tip eq.symm))
  have low := h.right_target_bounds neighbor
  have le := h.right_target_covers neighbor arc.source strict
  have high := ab.trans_le br
  have out : ∀ x∈Ioo dst.1 src.1,v.Outside x := fun x m => .inr ⟨dst,neighbor,m.1⟩
  refine ⟨new_vertex h (h.keeps_input (upperVertices_subset _ arc.source) live),new_vertex h (h.old_right_survives neighbor),?_,?_,?_,?_⟩
  · intro q mq within
    rw [min_eq_right le,max_eq_left le] at within
    have avoid := arc.avoid (T:=T) Subset.rfl q ⟨old_front h (out _ within) mq.1,mq.2⟩
    rw [min_eq_right base,max_eq_left base] at avoid
    exact avoid ⟨low.trans within.1,within.2⟩
  · intro q input visible within
    rw [min_eq_right le,max_eq_left le] at within
    obtain ⟨n,eq,old,now⟩ := h.after_right_target neighbor input within.1
    have prev := (unchanged_neighbors_visibility old now (B:=T)).mpr (eq ▸ visible)
    exact (within.2.trans high).not_ge (edge.2.2.2 q (eq ▸ prev) (low.trans within.1))
  · intro wrong;exact (wrong.not_ge le).elim
  · intro _ l k current input lcol
    exact h.right_neighbor_barrier shrink edge other (fun mem => Finset.disjoint_left.mp dis mem other) neighbor
      (lcol.trans (le.trans_lt high)) current input

theorem EditedArc.deleted_right {S V T : Finset Point} {v : SpliceView} (h : v.Valid V S)
    (shrink : upperClosure S⊆upperClosure V) (dis : Disjoint S T) {a src l dst : Point}
    (before : BridgeEvent T V l v.old a src) (edge : Adjacent (upperVertices (T∪V : Finset Point)) l v.old)
    (other : l∈T) (pivot : v.old∈V) (neighbor : v.leftEnd=some dst) (live : src≠v.old) :
    EditedArc S T src dst := by
  obtain ⟨arc⟩ := SurvivingArc.right before edge other pivot
  obtain ⟨_,_,la,ab,base,_,_⟩ := before.sources edge other pivot
  have strict : src.1<v.old.1 := lt_of_le_of_ne base (fun eq => live (upperVertex_x_injective arc.source arc.own_tip eq))
  have high := h.left_target_bounds neighbor
  have le := h.left_target_covers neighbor arc.source strict
  have low := la.trans_lt ab
  have out : ∀ x∈Ioo src.1 dst.1,v.Outside x := fun x m => .inl ⟨dst,neighbor,m.2⟩
  have swapped : Adjacent (upperVertices (V∪T : Finset Point)) l v.old := Finset.union_comm T V ▸ edge
  refine ⟨new_vertex h (h.keeps_input (upperVertices_subset _ arc.source) live),new_vertex h (h.old_left_survives neighbor),?_,?_,?_,?_⟩
  · intro q mq within
    rw [min_eq_left le,max_eq_right le] at within
    have avoid := arc.avoid (T:=T) Subset.rfl q ⟨old_front h (out _ within) mq.1,mq.2⟩
    rw [min_eq_left base,max_eq_right base] at avoid
    exact avoid ⟨within.1,within.2.trans high⟩
  · intro q input visible within
    rw [min_eq_left le,max_eq_right le] at within
    obtain ⟨n,eq,old,now⟩ := h.before_left_target neighbor input within.2
    have prev := (unchanged_neighbors_visibility old now (B:=T)).mpr (eq ▸ visible)
    exact (within.2.trans high).not_ge (swapped.2.2.2 q (eq ▸ prev) (low.trans within.1))
  · intro _ g k current input kcol
    exact h.left_neighbor_barrier shrink swapped other (fun mem => Finset.disjoint_left.mp dis mem other) neighbor
      ((low.trans_le le).trans kcol) current input
  · intro wrong;exact (wrong.not_ge le).elim

end DCH.Merger.Physical.BridgeCode
