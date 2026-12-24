module

public import DCH.Merger.ContactOrder
public import DCH.Merger.StreakSpacing
public import DCH.Merger.OrdinaryStreak
import Mathlib.Tactic

/-! Reading finite ordinary streaks from the outputs of the edge overlay.
Consecutive meeting intervals leave an open gap. The slopes of the
departing edges determine the roof ordering throughout that gap. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set
open scoped Classical

def neighbors {α : Type*} : List α → List (α × α)
  | p::q::qs => (p,q)::neighbors (q::qs)
  | _ => []

theorem neighbors_split {α : Type*} {p q : α} {L : List α} (mem : (p,q) ∈ neighbors L) :
    ∃ l r, L = l++p::q::r := by
  induction L using neighbors.induct with
  | case1 a b bs ih =>
    rcases List.mem_cons.mp mem with eq | h
    · exact ⟨[],bs,by simpa using congrArg (fun z : α × α => z.1::z.2::bs) eq.symm⟩
    · obtain ⟨l,r,eq⟩ := ih h
      exact ⟨a::l,r,congrArg (a::·) eq⟩
  | case2 x h => cases x with
                 | nil => simp [neighbors] at mem
                 | cons a xs => cases xs <;> simp_all [neighbors]

theorem no_meeting_between {m n : RoofContact} {L : List RoofContact} (pair : (m,n) ∈ neighbors L)
    (ordered : L.Pairwise ClosedBefore) (mw : m.c.lo ≤ m.c.hi) (nw : n.c.lo ≤ n.c.hi) (j : RoofContact) (hj : j ∈ L) {x : ℝ}
    (between : x ∈ Ioo m.c.hi n.c.lo) : x ∉ Icc j.c.lo j.c.hi := by
  obtain ⟨l,r,rfl⟩ := neighbors_split pair
  obtain ⟨_,tail,cross⟩ := List.pairwise_append.mp ordered
  rcases List.mem_append.mp hj with hl | h
  · have endp := cross _ hl m List.mem_cons_self
    exact fun hit => between.1.not_ge (hit.2.trans (endp.trans mw))
  · rcases List.mem_cons.mp h with rfl | rest
    · exact fun hit => between.1.not_ge hit.2
    rcases List.mem_cons.mp rest with rfl | hr
    · exact fun hit => between.2.not_ge hit.1
    have after := (List.pairwise_cons.mp (List.pairwise_cons.mp tail).2).1 j hr
    exact fun hit => between.2.not_ge (nw.trans (after.trans hit.1))

def RoofContact.point (m : RoofContact) (x : ℝ) : Point := (x,edgeHeight m.c.edge.l m.c.edge.r x)

theorem RoofContact.on {S T : Finset Point} {m : RoofContact}
    (mem : m ∈ meetings (UpperChain S) (UpperChain T)) {x : ℝ} (hx : x ∈ Icc m.c.lo m.c.hi) :
    m.a.On (m.point x) ∧ m.b.On (m.point x) :=
  (intersect_spec _ _ _).mp ⟨m.c,(record_info mem).2.2,hx,rfl⟩

theorem RoofContact.record {S T : Finset Point} {m : RoofContact}
    (mem : m ∈ meetings (UpperChain S) (UpperChain T)) {x : ℝ} (hx : x ∈ Icc m.c.lo m.c.hi)
    (strict : x ∈ Ioo m.a.l.1 m.a.r.1) : ∃ e : EdgeEquality S T ∅, e.point = m.point x := by
  obtain ⟨ha,hb,_⟩ := record_info mem
  obtain ⟨onA,onB⟩ := RoofContact.on mem hx
  obtain ⟨_,same|adj⟩ := edge_shape (upperChain_increasing S) ha
  · exact (strict.1.trans strict.2).ne (congrArg Prod.fst same) |>.elim
  · have edge : Adjacent (upperVertices S) m.a.l m.a.r := by
      simpa only [Adjacent,Finset.mem_coe,List.mem_toFinset,mem_upperChain] using adj
    have front : m.point x ∈ upperHull T := (upperHull_iff_graph_or_ray _).mpr (.inl ⟨m.b,hb,onB⟩)
    exact ⟨⟨m.point x,_,_,edge,openSegment_subset_segment ℝ _ _ (mem_openSegment_of_edgeHeight strict.1 strict.2 onA.2),
      strict,by simpa [clippedRegion,upperHull] using front⟩,rfl⟩

def Opens (m n : RoofContact) : Prop :=
  m.c.hi < n.c.lo ∧ m.a.l.1 < m.c.hi ∧ m.c.hi < m.a.r.1 ∧ m.c.hi < m.b.r.1 ∧
    n.a.l.1 < n.c.lo ∧ n.c.lo < n.a.r.1 ∧ edgeSlope m.a.l m.a.r < edgeSlope m.b.l m.b.r

theorem opens_ordinary {S T : Finset Point} {m n : RoofContact}
    (pair : (m,n) ∈ neighbors (meetings (UpperChain S) (UpperChain T))) (ok : Opens m n) :
    Ordinary (S:=S) (T:=T) (H:=∅) (m.c.hi,n.c.lo) := by
  let A := UpperChain S
  let B := UpperChain T
  obtain ⟨l,r,seq⟩ := neighbors_split pair
  have hm : m ∈ meetings A B := seq ▸ List.mem_append_right _ List.mem_cons_self
  have hn : n ∈ meetings A B := seq ▸ List.mem_append_right _ (.tail _ List.mem_cons_self)
  obtain ⟨ma,mb,mi⟩ := record_info hm
  obtain ⟨na,nb,ni⟩ := record_info hn
  obtain ⟨_,mw,_,ml,_,_⟩ := intersect_bounds mi
  obtain ⟨_,nw,_,_,_,_⟩ := intersect_bounds ni
  obtain ⟨order,la,ar,br,ln,nr,sl⟩ := ok
  obtain ⟨e,ee⟩ := RoofContact.record hm ⟨mw,le_rfl⟩ ⟨la,ar⟩
  obtain ⟨f,ff⟩ := RoofContact.record hn ⟨le_rfl,nw⟩ ⟨ln,nr⟩
  have ea : e.point.1 = m.c.hi := congrArg Prod.fst ee
  have fa : f.point.1 = n.c.lo := congrArg Prod.fst ff
  refine ⟨e,f,by rw [ea,fa],ea ▸ fa ▸ order,?_⟩
  intro v hv range
  change e.point.1 ≤ v.1 ∧ v.1 ≤ f.point.1 at range
  have left : m.c.hi < v.1 := ea ▸ lt_of_le_of_ne range.1 (e.no_vertex hv).symm
  have right : v.1 < n.c.lo := fa ▸ lt_of_le_of_ne range.2 (f.no_vertex hv)
  obtain ⟨ev,ew⟩ := RoofContact.on hm ⟨mw,le_rfl⟩
  obtain ⟨fv,fw⟩ := RoofContact.on hn ⟨le_rfl,nw⟩
  have graphA := graph_roof (upperChain_increasing S)
  have graphB := graph_roof (upperChain_increasing T)
  have sa := ((graphA _).mp ⟨_,ma,ev⟩).1
  have sb := ((graphB _).mp ⟨_,mb,ew⟩).1
  have ta := ((graphA _).mp ⟨_,na,fv⟩).1
  have tb := ((graphB _).mp ⟨_,nb,fw⟩).1
  have spans {X : List Point} {z : ℝ} (sx : Spans X m.c.hi) (tx : Spans X n.c.lo)
      (bt : z ∈ Ioo m.c.hi n.c.lo) : InnerSpan X z :=
    ⟨let ⟨p,hp,h⟩ := sx.1; ⟨p,hp,h.trans_lt bt.1⟩, let ⟨p,hp,h⟩ := tx.2; ⟨p,hp,bt.2.trans_le h⟩⟩
  have closedSpan {X : List Point} {x : ℝ} (h : InnerSpan X x) : Spans X x :=
    ⟨let ⟨p,hp,h⟩ := h.1; ⟨p,hp,h.le⟩,let ⟨p,hp,h⟩ := h.2; ⟨p,hp,h.le⟩⟩
  let u := min v.1 (min m.a.r.1 m.b.r.1)
  have hu : m.c.hi < u := lt_min left (lt_min ar br)
  have uv : u ≤ v.1 := min_le_left ..
  have evalA := ((graphA (u,edgeHeight m.a.l m.a.r u)).mp ⟨_,ma,
    ⟨la.le.trans hu.le,(min_le_right ..).trans (min_le_left ..)⟩,rfl⟩).2
  have evalB := ((graphB (u,edgeHeight m.b.l m.b.r u)).mp ⟨_,mb,
    ⟨(ml.trans mw).trans hu.le,(min_le_right ..).trans (min_le_right ..)⟩,rfl⟩).2
  have eu : roof A u < roof B u := by
    change edgeHeight _ _ u = roof A u at evalA
    change edgeHeight _ _ u = roof B u at evalB
    rw [←evalA,←evalB]
    have same := ev.2.symm.trans ew.2
    change edgeHeight _ _ m.c.hi = edgeHeight _ _ m.c.hi at same
    unfold edgeHeight at same ⊢
    nlinarith [mul_pos (sub_pos.mpr sl) (sub_pos.mpr hu)]
  have good : roof A v.1 < roof B v.1 := by
    by_contra! flip
    obtain ⟨p,hx,yp,eq⟩ := sign_change (upperChain_increasing S) (upperChain_increasing T) uv (.inl ⟨eu.le,flip⟩)
    have hpos : p.1 ∈ Ioo m.c.hi n.c.lo := ⟨hu.trans_le hx.1,hx.2.trans_lt right⟩
    have both := (meetings_correct (upperChain_increasing S) (upperChain_increasing T) p).mpr
      ⟨(graphA p).mpr ⟨closedSpan (spans sa ta hpos),yp⟩,(graphB p).mpr ⟨closedSpan (spans sb tb hpos),eq⟩⟩
    obtain ⟨j,hj,hit⟩ := both
    exact no_meeting_between pair (meetings_ordered (upperChain_increasing S) (upperChain_increasing T)) mw nw j hj hpos hit.1
  have geom : v ∈ interior (upperClosure T) :=
    interior_iff_roof.mpr ⟨spans sb tb ⟨left,right⟩,(RoofSite.vertex_height hv).trans_lt good⟩
  simpa [clippedRegion] using geom

end DCH.Merger.Overlay
