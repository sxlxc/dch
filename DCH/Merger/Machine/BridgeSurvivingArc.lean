module

public import DCH.Merger.Machine.BridgeProtectedArc

/-! Old mixed bridges on the unedited source. A surviving contact still
bounds the new public hull. The two genuine event sources establish the
polarity and rule out new equality starts strictly inside the saved arc. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set BypassTable
open scoped Classical

structure SurvivingArc (S V : Finset Point) (src dst : Point) where
  other : Point
  source : src∈upperVertices S
  target : dst∈S
  opposite : other∈V
  exterior : src∉upperClosure V
  bridge : Adjacent (upperVertices (S∪V : Finset Point)) dst other ∨ Adjacent (upperVertices (S∪V : Finset Point)) other dst
  between : src.1∈uIcc other.1 dst.1

theorem SurvivingArc.left {S V : Finset Point} {a b l r : Point} (ev : BridgeEvent S V l r a b)
    (edge : Adjacent (upperVertices (S∪V : Finset Point)) l r) (ls : l∈S) (rv : r∈V) : Nonempty (SurvivingArc S V a l) := by
  obtain ⟨av,_,la,ab,br,out,_⟩ := ev.sources edge ls rv
  exact ⟨⟨r,av,ls,rv,out,.inl edge,(uIcc_of_ge edge.2.2.1.le) ▸ ⟨la,ab.le.trans br⟩⟩⟩

theorem SurvivingArc.right {V S : Finset Point} {a b l r : Point} (ev : BridgeEvent V S l r a b)
    (edge : Adjacent (upperVertices (V∪S : Finset Point)) l r) (lv : l∈V) (rs : r∈S) : Nonempty (SurvivingArc S V b r) := by
  obtain ⟨_,bv,la,ab,br,_,out⟩ := ev.sources edge lv rs
  exact ⟨⟨l,bv,rs,lv,out,.inr (Finset.union_comm V S ▸ edge),(uIcc_of_le edge.2.2.1.le) ▸ ⟨la.trans ab.le,br⟩⟩⟩

namespace SurvivingArc
variable {S V T : Finset Point} {src dst : Point} (arc : SurvivingArc S V src dst)
include arc

theorem old_tip : dst∈upperVertices (S∪V : Finset Point) := arc.bridge.elim (fun e => e.1) (fun e => e.2.1)

theorem own_tip : dst∈upperVertices S :=
  upperVertex_persists (upperClosure_mono (show (S : Set Point) ⊆ ↑(S∪V : Finset Point) from Finset.subset_union_left))
    arc.old_tip arc.target

theorem kept (shrink : upperClosure T⊆upperClosure V) : dst∈upperVertices (S∪T : Finset Point) :=
  upperVertex_persists (upperClosure_union_mono Subset.rfl shrink) arc.old_tip (Finset.mem_union_left _ arc.target)

theorem avoid (shrink : upperClosure T⊆upperClosure V) :
    ∀ q∈upperHull S∩upperHull T, q.1∉Ioo (min src.1 dst.1) (max src.1 dst.1) := by
  intro q ⟨ours,theirs⟩
  have support {x y : Point} (edge : Adjacent (upperVertices (S∪V : Finset Point)) x y) (p : Point) (hp : p∈S∪V) :
      dual x (edgeSlope x y) ≤ dual p (edgeSlope x y) :=
    (le_edgeHeight_iff _ _ _).mp (upperEdge_support edge _ (subset_upperClosure _ hp))
  rcases arc.bridge with edge|edge
  · exact no_equality_in_protected_arc arc.target arc.opposite arc.source.1 arc.exterior
      (fun p m => support edge p (Finset.mem_union_left _ m))
      (fun p m => (dual_eq_slope edge.2.2.1).symm.le.trans (support edge p (Finset.mem_union_right _ m)))
      arc.between shrink ours theirs
  · exact no_equality_in_protected_arc arc.target arc.opposite arc.source.1 arc.exterior
      (fun p m => (dual_eq_slope edge.2.2.1).symm.le.trans (support edge p (Finset.mem_union_left _ m)))
      (fun p m => support edge p (Finset.mem_union_right _ m)) arc.between shrink ours theirs

theorem left_credit (shrink : upperClosure T⊆upperClosure V) (old new_ : Finset Point) (csp : ℕ) {g q : Point}
    (contact : g∈upperVertices (S∪T : Finset Point)) (input : g∈S) (own : q∈upperVertices S)
    (lo : dst.1<q.1) (step : q.1<g.1) (within : g.1<src.1) :
    (phase S T new_ q).credit csp+1=(phase S V old q).credit csp := by
  rcases arc.bridge with edge|edge
  · have span := (uIcc_of_ge edge.2.2.1.le) ▸ arc.between
    exact bridge_arc_credit csp shrink edge ⟨le_rfl,within.le.trans span.2⟩ (arc.kept shrink) arc.target contact input own lo step
      (fun b m x => bridge_outer_left edge arc.target arc.opposite arc.source.1 arc.exterior span b m ⟨x.1,x.2.trans within.le⟩)
  · have span := (uIcc_of_le edge.2.2.1.le) ▸ arc.between
    exact ((lo.trans (step.trans within)).not_ge span.2).elim

theorem right_credit (shrink : upperClosure T⊆upperClosure V) (old new_ : Finset Point) (csp : ℕ) {g q : Point}
    (contact : g∈upperVertices (S∪T : Finset Point)) (input : g∈S) (own : q∈upperVertices S)
    (within : src.1<g.1) (step : g.1<q.1) (hi : q.1<dst.1) :
    (phase S T new_ q).credit csp+1=(phase S V old q).credit csp := by
  rcases arc.bridge with edge|edge
  · have span := (uIcc_of_ge edge.2.2.1.le) ▸ arc.between
    exact ((within.trans (step.trans hi)).not_ge span.1).elim
  · have span := (uIcc_of_le edge.2.2.1.le) ▸ arc.between
    exact bridge_arc_credit csp shrink edge ⟨span.1.trans within.le,le_rfl⟩ contact input (arc.kept shrink) arc.target own step hi
      (fun b m x => bridge_outer_right edge arc.opposite arc.target arc.source.1 arc.exterior span b m ⟨within.le.trans x.1,x.2⟩)

end SurvivingArc

theorem Origin.left_position {S T a b j e} (origin : Origin e S T a b j) {i} (moved : (false,i)∈e.result.departures) :
    (e.A.node i).point∈upperVertices S ∧ (e.A.node i).point.1≤a.1 := by
  obtain ⟨p,rfl⟩ := origin.plan
  exact chainL_member (((p.execution j).result_spec.2.initial _ moved).2.trans_le p.valid.2.2.1)

theorem Origin.right_position {S T a b j e} (origin : Origin e S T a b j) {i} (moved : (true,i)∈e.result.departures) :
    (e.B.node i).point∈upperVertices T ∧ b.1≤(e.B.node i).point.1 := by
  obtain ⟨p,rfl⟩ := origin.plan
  exact chainR_member (((p.execution j).result_spec.2.initial _ moved).2.trans_le p.valid.2.2.2.2.2)

theorem Origin.left_surviving_charge {S V T a b L R e src dst} (origin : Origin e S T a b (savedLookups S T a b L R))
    (arc : SurvivingArc S V src dst) (shrink : upperClosure T⊆upperClosure V) (old new_ : Finset Point) (csp : ℕ)
    (pair : (src,dst)∈savedPairs L) (sep : GeometricallySeparated (savedPairs L))
    (ev : BridgeEvent S T e.finish.1 e.finish.2 a b) (edge : Adjacent (upperVertices (S∪T : Finset Point)) e.finish.1 e.finish.2)
    (ls : e.finish.1∈S) (rt : e.finish.2∈T) {i} (moved : (false,i)∈e.result.departures)
    (inside : (e.A.node i).point.1∈Ioo (min src.1 dst.1) (max src.1 dst.1)) :
    let q := (e.A.node i).point
    (phase S T new_ q).credit csp+1=(phase S V old q).credit csp := by
  have avoid := arc.avoid shrink
  have pos := origin.left_position moved
  rcases le_total dst.1 src.1 with le|le
  · rw [min_eq_right le,max_eq_left le] at avoid inside
    have start := ev.starts_avoid.1 dst src arc.source avoid
    have pay := origin.left_overshoot arc.source arc.own_tip pair sep start moved inside
    exact arc.left_credit shrink old new_ csp edge.1 ls pos.1 inside.1 pay.1 pay.2
  · rw [min_eq_left le,max_eq_right le] at avoid inside
    have start := ev.starts_avoid.1 src dst arc.own_tip avoid
    have beyond : dst.1≤a.1 := le_of_not_gt (fun before => start ⟨inside.1.trans_le pos.2,before⟩)
    obtain ⟨_,_,_,ab,br,_,_⟩ := ev.sources edge ls rt
    have goal := surviving_left_barrier edge (arc.kept shrink) (beyond.trans_lt (ab.trans_le br))
    exact (origin.left_far arc.source arc.own_tip pair sep start goal moved inside).elim

theorem Origin.right_surviving_charge {S V T a b L R e src dst} (origin : Origin e T S a b (savedLookups T S a b L R))
    (arc : SurvivingArc S V src dst) (shrink : upperClosure T⊆upperClosure V) (old new_ : Finset Point) (csp : ℕ)
    (pair : (src,dst)∈savedPairs R) (sep : GeometricallySeparated (savedPairs R))
    (ev : BridgeEvent T S e.finish.1 e.finish.2 a b) (edge : Adjacent (upperVertices (T∪S : Finset Point)) e.finish.1 e.finish.2)
    (lt_ : e.finish.1∈T) (rs : e.finish.2∈S) {i} (moved : (true,i)∈e.result.departures)
    (inside : (e.B.node i).point.1∈Ioo (min src.1 dst.1) (max src.1 dst.1)) :
    let q := (e.B.node i).point
    (phase S T new_ q).credit csp+1=(phase S V old q).credit csp := by
  have avoid (q : Point) (h : q∈upperHull T∩upperHull S) := arc.avoid shrink q ⟨h.2,h.1⟩
  have pos := origin.right_position moved
  have swapped : Adjacent (upperVertices (S∪T : Finset Point)) e.finish.1 e.finish.2 := Finset.union_comm T S ▸ edge
  rcases le_total src.1 dst.1 with le|le
  · rw [min_eq_left le,max_eq_right le] at avoid inside
    have start := ev.starts_avoid.2 src dst arc.source avoid
    have pay := origin.right_overshoot arc.source arc.own_tip pair sep start moved inside
    exact arc.right_credit shrink old new_ csp swapped.2.1 rs pos.1 pay.1 pay.2 inside.2
  · rw [min_eq_right le,max_eq_left le] at avoid inside
    have start := ev.starts_avoid.2 dst src arc.own_tip avoid
    have before : b.1≤dst.1 := le_of_not_gt (fun later => start ⟨later,pos.2.trans_lt inside.2⟩)
    obtain ⟨_,_,la,ab,_,_,_⟩ := ev.sources edge lt_ rs
    have goal := surviving_right_barrier swapped (arc.kept shrink) (la.trans_lt (ab.trans_le before))
    exact (origin.right_far arc.source arc.own_tip pair sep start goal moved inside).elim

end DCH.Merger.Physical.BridgeCode
