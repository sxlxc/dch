module
public import DCH.Merger.Machine.BridgeGeneralBudget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open DCH.Merger DCH.Merger.Physical.BridgeCode
open BypassTable Overlay Set
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096


/-- An executed bridge search with its actual geometric divider. The queue
can start at any verified separating abscissa in the open gap. -/
structure Pass (e : ExecutedSearch) (S T : Finset Point) (a b : Point) (j : Bypasses) : Prop where
  plan : ∃ z, ∃ p : Plan (chainL S a) (chainR T b) z, e=p.execution j
  leftTip : ((chainL S a).node ((chainL S a).length-1)).point=a
  rightTip : ((chainR T b).node 0).point=b

theorem Pass.left_overshoot {S T a b L R e} (origin : Pass e S T a b (savedLookups S T a b L R))
    {src dst : Point} (source : src∈upperVertices S) (dest : dst∈upperVertices S)
    (pair : (src,dst)∈savedPairs L) (sep : GeometricallySeparated (savedPairs L))
    (avoid : a.1∉Ioo dst.1 src.1) {i : ℕ} (moved : (false,i)∈e.result.departures)
    (inside : (e.A.node i).point.1∈Ioo dst.1 src.1) : (e.A.node i).point.1 < e.finish.1.1 ∧ e.finish.1.1 < src.1 := by
  obtain ⟨⟨_,p,rfl⟩,_,_⟩ := origin
  let j := savedLookups S T a b L R
  let e := p.execution j
  let C := chainL S a
  have hi : i<C.length := (e.result_spec.2.initial _ moved).2.trans_le p.valid.2.2.1
  have hg : p.gi<C.length := p.valid.2.1.2.trans_le p.valid.2.2.1
  have position := (chainL_member hi).2
  change (C.node i).point.1∈Ioo dst.1 src.1 at inside
  have tip : src.1≤a.1 := le_of_not_gt (fun early => avoid ⟨inside.1.trans_le position,early⟩)
  obtain ⟨u,hu,atU⟩ := chainL_contains source tip
  obtain ⟨v,hv,atV⟩ := chainL_contains dest ((inside.1.trans inside.2).le.trans tip)
  have key : (u,v)∈restrictPairs C (savedPairs L) := (mem_restrictPairs C).mpr ⟨hu,hv,by simpa only [C,atU,atV] using pair⟩
  have span : v < i ∧ i < u :=
    ⟨(C.ordered _ hv _ hi).mpr (by simpa only [C,atV] using inside.1),
      (C.ordered _ hi _ hu).mpr (by simpa only [C,atU] using inside.2)⟩
  have result : i < p.gi ∧ p.gi < u :=
    p.facing_entry j false rfl (separated_restriction C sep) key hu hv (span.1.trans span.2) moved span
  have l := (C.ordered _ hi _ hg).mp result.1
  have r := (C.ordered _ hg _ hu).mp result.2
  change (C.node i).point.1 < (C.node p.gi).point.1 ∧ (C.node p.gi).point.1 < src.1
  exact ⟨l,by simpa only [C,atU] using r⟩

theorem Pass.left_far {S T a b L R e} (origin : Pass e S T a b (savedLookups S T a b L R))
    {src dst : Point} (source : src∈upperVertices S) (dest : dst∈upperVertices S)
    (pair : (src,dst)∈savedPairs L) (sep : GeometricallySeparated (savedPairs L))
    (avoid : a.1∉Ioo src.1 dst.1) (goal : dst.1 ≤ e.finish.1.1) {i : ℕ} (moved : (false,i)∈e.result.departures)
    (inside : (e.A.node i).point.1∈Ioo src.1 dst.1) : False := by
  obtain ⟨⟨_,p,rfl⟩,_,_⟩ := origin
  let j := savedLookups S T a b L R
  let e := p.execution j
  let C := chainL S a
  have hi : i<C.length := (e.result_spec.2.initial _ moved).2.trans_le p.valid.2.2.1
  have hg : p.gi<C.length := p.valid.2.1.2.trans_le p.valid.2.2.1
  have position := (chainL_member hi).2
  change (C.node i).point.1∈Ioo src.1 dst.1 at inside
  have tip : dst.1≤a.1 := le_of_not_gt (fun early => avoid ⟨inside.1.trans_le position,early⟩)
  obtain ⟨u,hu,atU⟩ := chainL_contains source ((inside.1.trans inside.2).le.trans tip)
  obtain ⟨v,hv,atV⟩ := chainL_contains dest tip
  have key : (u,v)∈restrictPairs C (savedPairs L) := (mem_restrictPairs C).mpr ⟨hu,hv,by simpa only [C,atU,atV] using pair⟩
  have span : u < i ∧ i < v :=
    ⟨(C.ordered _ hu _ hi).mpr (by simpa only [C,atU] using inside.1),
      (C.ordered _ hi _ hv).mpr (by simpa only [C,atV] using inside.2)⟩
  change dst.1 ≤ (C.node p.gi).point.1 at goal
  have target : v ≤ p.gi := le_of_not_gt (fun bad => by
    have badCol := (C.ordered _ hg _ hv).mp bad
    apply goal.not_gt
    simpa only [C,atV] using badCol)
  have away : v ≤ i := p.far_side j false rfl (separated_restriction C sep) key hv (span.1.trans span.2) target moved
  omega

theorem Pass.right_overshoot {S T a b L R e} (origin : Pass e S T a b (savedLookups S T a b L R))
    {src dst : Point} (source : src∈upperVertices T) (dest : dst∈upperVertices T)
    (pair : (src,dst)∈savedPairs R) (sep : GeometricallySeparated (savedPairs R))
    (avoid : b.1∉Ioo src.1 dst.1) {i : ℕ} (moved : (true,i)∈e.result.departures)
    (inside : (e.B.node i).point.1∈Ioo src.1 dst.1) : src.1 < e.finish.2.1 ∧ e.finish.2.1 < (e.B.node i).point.1 := by
  obtain ⟨⟨_,p,rfl⟩,_,_⟩ := origin
  let j := savedLookups S T a b L R
  let e := p.execution j
  let C := chainR T b
  have hi : i<C.length := (e.result_spec.2.initial _ moved).2.trans_le p.valid.2.2.2.2.2
  have hg : p.gj<C.length := p.valid.2.2.2.2.1.2.trans_le p.valid.2.2.2.2.2
  have position := (chainR_member hi).2
  change (C.node i).point.1∈Ioo src.1 dst.1 at inside
  have tip : b.1≤src.1 := le_of_not_gt (fun past => avoid ⟨past,position.trans_lt inside.2⟩)
  obtain ⟨u,hu,atU⟩ := chainR_contains source tip
  obtain ⟨v,hv,atV⟩ := chainR_contains dest (tip.trans (inside.1.trans inside.2).le)
  have key : (u,v)∈restrictPairs C (savedPairs R) := (mem_restrictPairs C).mpr ⟨hu,hv,by simpa only [C,atU,atV] using pair⟩
  have span : u < i ∧ i < v :=
    ⟨(C.ordered _ hu _ hi).mpr (by simpa only [C,atU] using inside.1),
      (C.ordered _ hi _ hv).mpr (by simpa only [C,atV] using inside.2)⟩
  have result : u < p.gj ∧ p.gj < i :=
    p.facing_entry j true rfl (separated_restriction C sep) key hu hv (span.1.trans span.2) moved span
  have l := (C.ordered _ hu _ hg).mp result.1
  have r := (C.ordered _ hg _ hi).mp result.2
  change src.1 < (C.node p.gj).point.1 ∧ (C.node p.gj).point.1 < (C.node i).point.1
  exact ⟨by simpa only [C,atU] using l,r⟩

theorem Pass.right_far {S T a b L R e} (origin : Pass e S T a b (savedLookups S T a b L R))
    {src dst : Point} (source : src∈upperVertices T) (dest : dst∈upperVertices T)
    (pair : (src,dst)∈savedPairs R) (sep : GeometricallySeparated (savedPairs R))
    (avoid : b.1∉Ioo dst.1 src.1) (goal : e.finish.2.1 ≤ dst.1) {i : ℕ} (moved : (true,i)∈e.result.departures)
    (inside : (e.B.node i).point.1∈Ioo dst.1 src.1) : False := by
  obtain ⟨⟨_,p,rfl⟩,_,_⟩ := origin
  let j := savedLookups S T a b L R
  let e := p.execution j
  let C := chainR T b
  have hi : i<C.length := (e.result_spec.2.initial _ moved).2.trans_le p.valid.2.2.2.2.2
  have hg : p.gj<C.length := p.valid.2.2.2.2.1.2.trans_le p.valid.2.2.2.2.2
  have position := (chainR_member hi).2
  change (C.node i).point.1∈Ioo dst.1 src.1 at inside
  have tip : b.1≤dst.1 := le_of_not_gt (fun past => avoid ⟨past,position.trans_lt inside.2⟩)
  obtain ⟨u,hu,atU⟩ := chainR_contains source (tip.trans (inside.1.trans inside.2).le)
  obtain ⟨v,hv,atV⟩ := chainR_contains dest tip
  have key : (u,v)∈restrictPairs C (savedPairs R) := (mem_restrictPairs C).mpr ⟨hu,hv,by simpa only [C,atU,atV] using pair⟩
  have span : v < i ∧ i < u :=
    ⟨(C.ordered _ hv _ hi).mpr (by simpa only [C,atV] using inside.1),
      (C.ordered _ hi _ hu).mpr (by simpa only [C,atU] using inside.2)⟩
  change (C.node p.gj).point.1 ≤ dst.1 at goal
  have target : p.gj ≤ v := le_of_not_gt (fun bad => by
    have badCol := (C.ordered _ hv _ hg).mp bad
    apply goal.not_gt
    simpa only [C,atV] using badCol)
  have away : i ≤ v := p.far_side j true rfl (separated_restriction C sep) key hv (span.1.trans span.2) target moved
  omega

theorem Pass.left_position {S T a b j e} (origin : Pass e S T a b j) {i} (moved : (false,i)∈e.result.departures) :
    (e.A.node i).point∈upperVertices S ∧ (e.A.node i).point.1≤a.1 := by
  obtain ⟨_,p,rfl⟩ := origin.plan
  exact chainL_member (((p.execution j).result_spec.2.initial _ moved).2.trans_le p.valid.2.2.1)

theorem Pass.right_position {S T a b j e} (origin : Pass e S T a b j) {i} (moved : (true,i)∈e.result.departures) :
    (e.B.node i).point∈upperVertices T ∧ b.1≤(e.B.node i).point.1 := by
  obtain ⟨_,p,rfl⟩ := origin.plan
  exact chainR_member (((p.execution j).result_spec.2.initial _ moved).2.trans_le p.valid.2.2.2.2.2)

theorem Pass.left_surviving_charge {S V T a b L R e src dst} (origin : Pass e S T a b (savedLookups S T a b L R))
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

theorem Pass.right_surviving_charge {S V T a b L R e src dst} (origin : Pass e T S a b (savedLookups T S a b L R))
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

theorem Pass.left_edited_skipped {S T a b L R e src dst} (origin : Pass e S T a b (savedLookups S T a b L R))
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

theorem Pass.right_edited_skipped {S T a b L R e src dst} (origin : Pass e T S a b (savedLookups T S a b L R))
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

private theorem between {U} (A : SearchChain U) {i j k : ℕ}
    (hi : i < A.length) (hj : j < A.length) (hk : k < A.length) (span : i ∈ uIcc j k) :
    (A.node i).point.1 ∈ uIcc (A.node j).point.1 (A.node k).point.1 := by
  have mono (v w : ℕ) (vlen : v<A.length) (wlen : w<A.length) (ord : v≤w) :
      (A.node v).point.1≤(A.node w).point.1 := by
    rcases ord.eq_or_lt with rfl|lt
    · exact le_rfl
    · exact ((A.ordered v vlen w wlen).mp lt).le
  rcases le_total j k with le|le
  · rw [uIcc_of_le le] at span
    exact (uIcc_of_le (mono j k hj hk le)) ▸ ⟨mono j i hj hi span.1,mono i k hi hk span.2⟩
  · rw [uIcc_of_ge le] at span
    exact (uIcc_of_ge (mono k j hk hj le)) ▸ ⟨mono k i hk hi span.1,mono i j hi hj span.2⟩

private theorem on_restricted {U} (A : SearchChain U) {P i} (hi : i<A.length)
    (on : ∃ k∈restrictPairs A P, i∈uIcc k.1 k.2) : onSaved P (A.node i).point := by
  obtain ⟨⟨v,w⟩,has,span⟩ := on
  obtain ⟨hv,hw,hp⟩ := (mem_restrictPairs A).mp has
  exact ⟨_,hp,between A hi hv hw span⟩

/-- For each departed point the actual stored table localizes every
exception to the ordinary-arc charge, including after an overshoot. -/
theorem Pass.departures {e S T a b L R l r}
    (origin : Pass e S T a b (savedLookups S T a b L R))
    (event : BridgeEvent S T l r a b) (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r)
    (ls : l∈S) (rt : r∈T) (finish : e.finish=(l,r)) {q} (moved : q∈e.departed) :
    (q∈upperVertices S ∧ ((q.1∈Ioo l.1 r.1 ∧ q∉upperClosure T) ∨ onSaved (savedPairs L) q)) ∨
    (q∈upperVertices T ∧ ((q.1∈Ioo l.1 r.1 ∧ q∉upperClosure S) ∨ onSaved (savedPairs R) q)) := by
  obtain ⟨⟨_,p,rfl⟩,tipL,tipR⟩ := origin
  let e := p.execution (savedLookups S T a b L R)
  change e.finish=(l,r) at finish
  have lgoal : (e.A.node e.gi).point=l := congrArg Prod.fst finish
  have rgoal : (e.B.node e.gj).point=r := congrArg Prod.snd finish
  have lv : e.gi<e.A.length := e.valid.2.1.2.trans_le e.valid.2.2.1
  have rv : e.gj<e.B.length := e.valid.2.2.2.2.1.2.trans_le e.valid.2.2.2.2.2
  obtain ⟨_,_,la,ab,br,_,_⟩ := event.sources edge ls rt
  obtain ⟨⟨axis,i⟩,hm,rfl⟩ := List.mem_map.mp moved
  change (axis,i)∈e.result.departures at hm
  have inside := e.result_spec.2.initial _ hm
  have ne := departure_ne_goal e axis hm
  cases axis
  · have hi := inside.2.trans_le e.valid.2.2.1
    have member : (e.A.node i).point∈upperVertices S := by
      have h := upperVertices_subset _ (e.A.valid i hi).vertex
      change _ ∈ (cutL S a).toFinset at h
      exact mem_upperChain.mp (List.mem_filter.mp (List.mem_toFinset.mp h)).1
    refine Or.inl ⟨member,?_⟩
    have loc := departure_span_or_jump e.A e.B e.left e.right e.jumps false
      (restrictPairs e.A (savedPairs L)) rfl e.goal e.valid e.result_spec.1 i hm
    rcases loc with span|jump
    · change i∈uIcc e.start.left.atIndex e.gi at span
      have ord := (uIcc_of_ge e.facing.1) ▸ span
      have strict := (e.A.ordered _ lv _ hi).mp (lt_of_le_of_ne ord.1 (Ne.symm ne))
      have source := between e.A hi (e.valid.1.2.trans_le e.valid.2.2.1) lv span
      change ((chainL S a).node i).point.1∈uIcc ((chainL S a).node ((chainL S a).length-1)).point.1 (e.A.node e.gi).point.1 at source
      rw [tipL,lgoal,uIcc_of_ge la] at source
      rw [lgoal] at strict
      exact Or.inl ⟨⟨strict,source.2.trans_lt (ab.trans_le br)⟩,(event.arc_outside edge ls rt).1 member source⟩
    · exact Or.inr (on_restricted e.A hi jump)
  · have hi := inside.2.trans_le e.valid.2.2.2.2.2
    have member : (e.B.node i).point∈upperVertices T := by
      have h := upperVertices_subset _ (e.B.valid i hi).vertex
      change _ ∈ (cutR T b).toFinset at h
      exact mem_upperChain.mp (List.mem_filter.mp (List.mem_toFinset.mp h)).1
    refine Or.inr ⟨member,?_⟩
    have loc := departure_span_or_jump e.A e.B e.left e.right e.jumps true
      (restrictPairs e.B (savedPairs R)) rfl e.goal e.valid e.result_spec.1 i hm
    rcases loc with span|jump
    · change i∈uIcc e.start.right.atIndex e.gj at span
      have ord := (uIcc_of_le e.facing.2) ▸ span
      have strict := (e.B.ordered _ hi _ rv).mp (lt_of_le_of_ne ord.2 ne)
      have source := between e.B hi (e.valid.2.2.2.1.2.trans_le e.valid.2.2.2.2.2) rv span
      change ((chainR T b).node i).point.1∈uIcc ((chainR T b).node 0).point.1 (e.B.node e.gj).point.1 at source
      rw [tipR,rgoal,uIcc_of_le br] at source
      rw [rgoal] at strict
      exact Or.inl ⟨⟨(la.trans_lt ab).trans_le source.1,strict⟩,(event.arc_outside edge ls rt).2 member source⟩
    · exact Or.inr (on_restricted e.B hi jump)

end DCH.Unified.Merger.PhysMergerFinal.Cost
