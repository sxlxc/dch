module

public import DCH.Merger.StreakGates
import Mathlib.Tactic

/-! Recognize every positive-width inner streak between real crossings,
including those bounded by an outer vertical side. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set
open scoped Classical

theorem finite_departure {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    {m : RoofContact} (hm : m ∈ meetings (UpperChain S) (UpperChain T)) {x : ℝ} (after : m.c.lo < x) :
    ∃ u, m.c.lo < u ∧ u ≤ x ∧
      (roof (UpperChain S) u < roof (UpperChain T) u ↔ edgeSlope m.a.l m.a.r < edgeSlope m.b.l m.b.r) := by
  obtain ⟨ma,mb,hit⟩ := record_info hm
  obtain ⟨a,b⟩ := RoofContact.on hm ⟨le_rfl,(intersect_bounds hit).2.1⟩
  have ca := (upperHull_iff_graph_or_ray _).mpr (.inl ⟨_,ma,a⟩)
  have cb := (upperHull_iff_graph_or_ray _).mpr (.inl ⟨_,mb,b⟩)
  have rev : GeneralPosition (T ∪ S : Finset Point) := by rwa [Finset.union_comm]
  have sa := (proper_edge gp dis ma a cb).2
  have sb := (proper_edge rev dis.symm mb b ca).2
  let u := min x (min m.a.r.1 m.b.r.1)
  have pos : m.c.lo < u := lt_min after (lt_min sa.2 sb.2)
  have ea := ((graph_roof (upperChain_increasing S) (u,edgeHeight m.a.l m.a.r u)).mp
    ⟨_,ma,⟨sa.1.le.trans pos.le,(min_le_right ..).trans (min_le_left ..)⟩,rfl⟩).2
  have eb := ((graph_roof (upperChain_increasing T) (u,edgeHeight m.b.l m.b.r u)).mp
    ⟨_,mb,⟨sb.1.le.trans pos.le,(min_le_right ..).trans (min_le_right ..)⟩,rfl⟩).2
  change edgeHeight _ _ u = _ at ea eb
  refine ⟨u,pos,min_le_left ..,?_⟩
  rw [←ea,←eb]
  have same := a.2.symm.trans b.2
  change edgeHeight _ _ m.c.lo = edgeHeight _ _ m.c.lo at same
  unfold edgeHeight at same ⊢
  constructor
  · intro h
    by_contra! neg
    nlinarith [mul_nonneg (sub_nonneg.mpr neg) (sub_nonneg.mpr pos.le)]
  · intro h
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr pos)]

def BetweenRoofs (A B : List Point) (a b : Gate) :=
  ∀ x ∈ Ioo a.point.1 b.point.1, roof A x < roof B x

theorem gate_polarity {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    {a b : Gate} (pair : (a,b) ∈ neighbors (gates (UpperChain S) (UpperChain T))) (width : a.point.1 < b.point.1) :
    a.opens=true ↔ BetweenRoofs (UpperChain S) (UpperChain T) a b := by
  let A := UpperChain S
  let B := UpperChain T
  obtain ⟨l,r,seq⟩ := neighbors_split pair
  have am : a ∈ gates A B := seq ▸ List.mem_append_right _ List.mem_cons_self
  have bm : b ∈ gates A B := seq ▸ List.mem_append_right _ (.tail _ List.mem_cons_self)
  obtain ⟨_,sa,sb⟩ := gate_valid gp dis am
  obtain ⟨_,ta,tb⟩ := gate_valid gp dis bm
  have span {L : List Point} {x : ℝ} (s : Spans L a.point.1) (t : Spans L b.point.1) (inb : x ∈ Ioo a.point.1 b.point.1) :
      Spans L x := ⟨let ⟨q,hq,h⟩ := s.1; ⟨q,hq,h.trans inb.1.le⟩,let ⟨q,hq,h⟩ := t.2; ⟨q,hq,inb.2.le.trans h⟩⟩
  have noeq {x : ℝ} (inb : x ∈ Ioo a.point.1 b.point.1) : roof A x ≠ roof B x := by
    intro same
    obtain ⟨j,mem,hit⟩ := (meetings_correct (upperChain_increasing S) (upperChain_increasing T) (x,roof A x)).mpr
      ⟨(graph_roof (upperChain_increasing S) _).mpr ⟨span sa ta inb,rfl⟩,
       (graph_roof (upperChain_increasing T) _).mpr ⟨span sb tb inb,same⟩⟩
    have one := meeting_single gp dis mem
    have col : x = j.c.lo := (hit.1.2.trans_eq one.symm).antisymm hit.1.1
    exact no_gate_between pair (gates_order gp dis) (gate_finite_mem.mpr mem) (show j.c.lo ∈ Ioo a.point.1 b.point.1 by rwa [←col])
  constructor
  · intro opens x inb
    have start : ∃ u, a.point.1 ≤ u ∧ u ≤ x ∧ roof A u < roof B u := by
      cases a with
      | finite m =>
        obtain ⟨u,lo,hi,iff⟩ := finite_departure gp dis (gate_finite_mem.mp am) inb.1
        exact ⟨u,lo.le,hi,iff.mpr (of_decide_eq_true opens)⟩
      | side d e =>
        obtain ⟨tip,atEnd,_,low,col⟩ := (sideHit_spec.mp (gate_side_mem.mp am)).2
        have eq := RoofSite.vertex_height ((endpoint_spec ..).mp atEnd).1
        refine ⟨tip.1,?_,?_,low.trans_eq eq⟩
        · simp [Gate.point,col]
        · simpa only [Gate.point,col] using inb.1.le
    obtain ⟨u,lo,hi,lower⟩ := start
    by_contra! flip
    obtain ⟨p,bt,one,two⟩ := sign_change (upperChain_increasing S) (upperChain_increasing T) hi (.inl ⟨lower.le,flip⟩)
    have roofEq := one.symm.trans two
    have u_lt : u < p.1 := lt_of_le_of_ne bt.1 (fun eq => lower.ne (eq ▸ roofEq))
    exact noeq ⟨lo.trans_lt u_lt,bt.2.trans_lt inb.2⟩ roofEq
  · intro good
    cases a with
    | side => rfl
    | finite m =>
      obtain ⟨x,left,right⟩ := exists_between width
      obtain ⟨u,lo,hi,iff⟩ := finite_departure gp dis (gate_finite_mem.mp am) left
      exact decide_eq_true (iff.mp (good u ⟨lo,hi.trans_lt right⟩))

theorem gate_ordinary {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    {a b : Gate} (pair : (a,b) ∈ neighbors (gates (UpperChain S) (UpperChain T)))
    (width : a.point.1 < b.point.1) (opens : a.opens=true) :
    Ordinary (S:=S) (T:=T) (H:=∅) (a.point.1,b.point.1) := by
  have good := (gate_polarity gp dis pair width).mp opens
  obtain ⟨l,r,seq⟩ := neighbors_split pair
  have am : a ∈ gates (UpperChain S) (UpperChain T) := seq ▸ List.mem_append_right _ List.mem_cons_self
  have bm : b ∈ gates (UpperChain S) (UpperChain T) := seq ▸ List.mem_append_right _ (.tail _ List.mem_cons_self)
  obtain ⟨⟨e,ea⟩,_,⟨q,mq,lq⟩,_⟩ := gate_valid gp dis am
  obtain ⟨⟨f,fb⟩,_,_,v,mv,rv⟩ := gate_valid gp dis bm
  refine ⟨e,f,by rw [ea,fb],by simpa only [ea,fb] using width,?_⟩
  intro z hz bound
  change z.1 ∈ Icc e.point.1 f.point.1 at bound
  have lo := lt_of_le_of_ne bound.1 (e.no_vertex hz).symm
  have hi := lt_of_le_of_ne bound.2 (f.no_vertex hz)
  rw [ea] at lo
  rw [fb] at hi
  have inner : InnerSpan (UpperChain T) z.1 := ⟨⟨q,mq,lq.trans_lt lo⟩,v,mv,hi.trans_le rv⟩
  simpa [clippedRegion] using (interior_iff_roof.mpr ⟨inner,(RoofSite.vertex_height hz).trans_lt (good z.1 ⟨lo,hi⟩)⟩ :
    z ∈ interior (upperClosure T))

end DCH.Merger.Overlay
