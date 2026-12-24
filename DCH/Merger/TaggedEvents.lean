module

public import DCH.Merger.InitialShortcuts
public import DCH.Merger.StablePartner
import Mathlib.Tactic

/-! Directed equality records for the bridge table. A singleton above the
opposite roof has both a left-ray and a right-ray event at its column.
Each finite crossing and each vertical side is computed from the input. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set
open scoped Classical

structure Tagged where
  point : Point
  tag : EventTag

def endpoint (L : List Point) (left : Bool) : Option Point := if left then L.head? else L.getLast?

def sideHit (A B : List Point) (left : Bool) : Option Tagged := do
  let tip ← endpoint B left
  let x := tip.1
  if A.any (fun p => decide (p.1 < x)) && A.any (fun p => decide (x < p.1)) && decide (roof A x < tip.2)
    then return ⟨(x,roof A x),if left then .leftRay else .rightRay⟩ else none

def SideAt (A B : List Point) (left : Bool) (q : Point) := ∃ tip, endpoint B left=some tip ∧
  InnerSpan A tip.1 ∧ roof A tip.1 < tip.2 ∧ q=(tip.1,roof A tip.1)

theorem sideHit_spec {A B : List Point} {dir : Bool} {z : Tagged} :
    sideHit A B dir = some z ↔ z.tag=(if dir then .leftRay else .rightRay) ∧ SideAt A B dir z.point := by
  cases h : endpoint B dir with
  | none => simp [sideHit,SideAt,h]
  | some tip =>
    cases z with
    | mk p t =>
      simp [sideHit,SideAt,h,InnerSpan]
      split_ifs <;> grind

def finiteEvents (A B : List Point) : List Tagged := (meetings A B).map fun m => ⟨m.point m.c.lo,.finite⟩

def sideEvents (A B : List Point) : List Tagged :=
  [sideHit A B true,sideHit A B false,sideHit B A true,sideHit B A false].filterMap id

theorem sideEvents_spec {A B : List Point} {z : Tagged} :
    z ∈ sideEvents A B ↔ ∃ dir : Bool, z.tag=(if dir then .leftRay else .rightRay) ∧
      (SideAt A B dir z.point ∨ SideAt B A dir z.point) := by
  simp only [sideEvents,List.mem_filterMap,id_eq,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨o,h,rfl⟩
    rcases h with eq | eq | eq | eq
    · obtain ⟨t,h⟩ := sideHit_spec.mp eq.symm; exact ⟨true,t,.inl h⟩
    · obtain ⟨t,h⟩ := sideHit_spec.mp eq.symm; exact ⟨false,t,.inl h⟩
    · obtain ⟨t,h⟩ := sideHit_spec.mp eq.symm; exact ⟨true,t,.inr h⟩
    · obtain ⟨t,h⟩ := sideHit_spec.mp eq.symm; exact ⟨false,t,.inr h⟩
  · rintro ⟨dir,t,h|h⟩
    · have e := (sideHit_spec.mpr ⟨t,h⟩).symm
      cases dir with
      | false => exact ⟨_,.inr (.inl e),rfl⟩
      | true => exact ⟨_,.inl e,rfl⟩
    · have e := (sideHit_spec.mpr ⟨t,h⟩).symm
      cases dir with
      | false => exact ⟨_,.inr (.inr (.inr e)),rfl⟩
      | true => exact ⟨_,.inr (.inr (.inl e)),rfl⟩

theorem proper_edge {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    {e : Edge} {q : Point} (edge : e ∈ edges (UpperChain S)) (on_ : e.On q) (other : q ∈ upperHull T) :
    Adjacent (upperVertices S) e.l e.r ∧ q.1 ∈ Ioo e.l.1 e.r.1 := by
  have no : q ∉ S := fun h => no_partner_boundary gp h (Finset.disjoint_left.mp dis h) other
  obtain ⟨el,same|adj⟩ := edge_shape (upperChain_increasing S) edge
  · have x := on_.1
    rw [←same] at x
    exact (no (Edge.at_left on_ (x.2.antisymm x.1) ▸ upperVertices_subset _ (mem_upperChain.mp el))).elim
  · have raw : Adjacent (upperVertices S) e.l e.r := by
      simpa only [Adjacent,Finset.mem_coe,List.mem_toFinset,mem_upperChain] using adj
    refine ⟨raw,lt_of_le_of_ne on_.1.1 (fun ex => no (Edge.at_left on_ ex.symm ▸ upperVertices_subset _ raw.1)),?_⟩
    apply lt_of_le_of_ne on_.1.2
    intro ex
    have ey := on_.2
    rw [ex] at ey
    have right := (Edge.on_right (e:=e) (.inl raw.2.2.1)).2
    exact no ((Prod.ext ex (ey.trans right.symm)) ▸ upperVertices_subset _ raw.2.1)

theorem meeting_single {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    {m : RoofContact} (hm : m ∈ meetings (UpperChain S) (UpperChain T)) : m.c.lo=m.c.hi := by
  obtain ⟨ma,mb,hit⟩ := record_info hm
  have width := (intersect_bounds hit).2.1
  obtain ⟨al,bl⟩ := RoofContact.on hm ⟨le_rfl,width⟩
  obtain ⟨ar,br⟩ := RoofContact.on hm ⟨width,le_rfl⟩
  have fa := (upperHull_iff_graph_or_ray _).mpr (.inl ⟨m.a,ma,al⟩)
  have fb := (upperHull_iff_graph_or_ray _).mpr (.inl ⟨m.b,mb,bl⟩)
  have reverse : GeneralPosition (T ∪ S : Finset Point) := by rwa [Finset.union_comm]
  have trans := crossing_slopes gp dis (proper_edge gp dis ma al fb).1 (proper_edge reverse dis.symm mb bl fa).1 al.2 bl.2
  have l : edgeHeight m.a.l m.a.r m.c.lo=edgeHeight m.b.l m.b.r m.c.lo := al.2.symm.trans bl.2
  have r : edgeHeight m.a.l m.a.r m.c.hi=edgeHeight m.b.l m.b.r m.c.hi := ar.2.symm.trans br.2
  have zero : (edgeSlope m.a.l m.a.r-edgeSlope m.b.l m.b.r)*(m.c.lo-m.c.hi)=0 := by
    dsimp [edgeHeight] at l r
    linear_combination l-r
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr trans))

theorem finiteEvents_spec {S T : Finset Point} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T) {z : Tagged} :
    z ∈ finiteEvents (UpperChain S) (UpperChain T) ↔
      z.tag=.finite ∧ Graph (edges (UpperChain S)) z.point ∧ Graph (edges (UpperChain T)) z.point := by
  constructor
  · rintro h
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
    obtain ⟨ha,hb,meet⟩ := record_info hm
    obtain ⟨al,bl⟩ := RoofContact.on hm ⟨le_rfl,(intersect_bounds meet).2.1⟩
    exact ⟨rfl,⟨_,ha,al⟩,_,hb,bl⟩
  · rintro ⟨tag,ga,gb⟩
    obtain ⟨m,hm,on_⟩ := (meetings_correct (upperChain_increasing S) (upperChain_increasing T) z.point).mpr ⟨ga,gb⟩
    have eq := meeting_single gp dis hm
    have col : z.point.1=m.c.lo := le_antisymm (on_.1.2.trans_eq eq.symm) on_.1.1
    have point : z.point=m.point m.c.lo := Prod.ext col (by simpa [RoofContact.point,←col] using on_.2)
    exact List.mem_map.mpr ⟨m,hm,by cases z; simp_all⟩

end DCH.Merger.Overlay
