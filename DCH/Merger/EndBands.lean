module

public import DCH.Merger.MixedTiling
import Mathlib.Tactic

/-! Compute the two outermost bands from the input endpoints and the
actual crossing stream. A tip is admitted by strict geometric containment.
No externally provided endpoint or polarity is used. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Exterior
open Set Overlay MarkerGap
open scoped Classical
variable {S T : Finset Point}
local notation "C" => PointCertificate S T ∅
local notation "G" => MarkerGap S T ∅

def tipInside (A B : List Point) (d : Bool) : Option Point := do
  let u ← endpoint A d
  if B.any (fun p => decide (p.1<u.1)) && B.any (fun p => decide (u.1<p.1)) && decide (u.2<roof B u.1)
    then some u else none

theorem tipInside_spec {A : List Point} {d u} : tipInside A (UpperChain T) d=some u ↔
    endpoint A d=some u ∧ u ∈ interior (upperClosure T) := by
  rw [interior_iff_roof]
  cases h : endpoint A d with
  | none => simp [tipInside,h]
  | some p => simp [tipInside,h,InnerSpan]; grind

def firstLast {α : Type*} (xs : List α) (d : Bool) := if d then xs.head? else xs.getLast?

def endBand (A B : List Point) (hits : List Gate) (d : Bool) : Option (Point × Point) := do
  let _ ← tipInside A B d
  let l ← endpoint B d
  let g ← firstLast hits d
  return if d then (l,g.point) else (g.point,l)

def containedBand (A B : List Point) : Option (Point × Point) := do
  let _ ← tipInside A B true
  let _ ← tipInside A B false
  let l ← endpoint B true
  let r ← endpoint B false
  return (l,r)

def Tiled (Q : List C) (p : Point × Point) :=
  let vs := (Q.map Selected.ofCertificate).filter (inBand (p.1.1,p.2.1))
  let cols := gapColumns p.1.1 p.2.1 vs
  ColumnTiling p.1.1 p.2.1 cols ∧ (∃ gs : List G, gs.map (fun g => (g.lo.1,g.hi.1))=cols) ∧
    p.1 ∈ frontier (upperClosure T) ∧ p.2 ∈ frontier (upperClosure T)

theorem endBand_tiled (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T) (Q : List C)
    (maxim : PointCertificate.Maximal Q.toFinset) (order : Q.Pairwise (fun a b => a.origin.1<b.origin.1))
    (d : Bool) (p : Point × Point)
    (out : endBand (UpperChain S) (UpperChain T) (gates (UpperChain S) (UpperChain T)) d=some p) :
    Tiled Q p := by
  let A := UpperChain S
  let B := UpperChain T
  change endBand A B (gates A B) d=some p at out
  cases tut : tipInside A B d with
  | none => simp [endBand,tut] at out
  | some u =>
    obtain ⟨ut,ui⟩ := tipInside_spec.mp tut
    cases ext : endpoint B d with
    | none => simp [endBand,tut,ext] at out
    | some l =>
      have lf := tip_front ((endpoint_spec ..).mp ext).1
      cases edge : firstLast (gates A B) d with
      | none => simp [endBand,tut,ext,edge] at out
      | some g =>
        have data (mem : g ∈ gates A B)
            (ord : ∀ j ∈ gates A B, if d then g.point.1≤j.point.1 else j.point.1≤g.point.1) :=
          extreme_gate_inside gp dis d ut ui mem ord
        cases d with
        | true =>
          obtain ⟨mem,first⟩ := first_gate (gates_order gp dis) edge
          obtain ⟨⟨e,eg⟩,_,_⟩ := gate_valid gp dis mem
          have out' : (l,g.point)=p := by simpa [endBand,tut,ext,edge] using out
          obtain rfl := out'
          have x := mixed_left Q maxim order ext ut e (fun v hv h => by
            simpa [clippedRegion] using data mem first v hv (eg ▸ h))
          rw [eg] at x
          exact ⟨x.1,x.2,by simpa [clippedRegion] using lf,by simpa [←eg,clippedRegion] using e.facing⟩
        | false =>
          obtain ⟨mem,last⟩ := last_gate (gates_order gp dis) edge
          obtain ⟨⟨e,eg⟩,_,_⟩ := gate_valid gp dis mem
          have out' : (g.point,l)=p := by simpa [endBand,tut,ext,edge] using out
          obtain rfl := out'
          have x := mixed_right Q maxim order ext ut e (fun v hv h => by
            simpa [clippedRegion] using data mem last v hv (eg ▸ h))
          rw [eg] at x
          refine ⟨x.1,x.2,?_,by simpa [clippedRegion] using lf⟩
          simpa [←eg,clippedRegion] using e.facing

theorem no_meetings_enclosed {u v : Point} (left : endpoint (UpperChain S) true=some u)
    (right : endpoint (UpperChain S) false=some v) (ui : u ∈ interior (upperClosure T)) (vi : v ∈ interior (upperClosure T))
    (empty : gates (UpperChain S) (UpperChain T)=[]) (q : Point) (hq : q ∈ upperVertices S) : q ∈ interior (upperClosure T) := by
  obtain ⟨uv,le⟩ := (endpoint_spec ..).mp left
  obtain ⟨vv,ge⟩ := (endpoint_spec ..).mp right
  have uq := le q (upperVertices_subset _ hq)
  have qv := ge q (upperVertices_subset _ hq)
  obtain ⟨⟨⟨a,ha,au⟩,_⟩,lower⟩ := interior_iff_roof.mp ui
  obtain ⟨⟨_,b,hb,vb⟩,_⟩ := interior_iff_roof.mp vi
  apply interior_iff_roof.mpr
  refine ⟨⟨⟨a,ha,au.trans_le uq⟩,b,hb,qv.trans_lt vb⟩,?_⟩
  rw [RoofSite.vertex_height hq]
  by_contra! neg
  obtain ⟨p,bt,y,z⟩ := sign_change (upperChain_increasing S) (upperChain_increasing T) uq (.inl ⟨((RoofSite.vertex_height uv).symm.trans_lt lower).le,neg⟩)
  obtain ⟨j,member,_⟩ := (meetings_correct (upperChain_increasing S) (upperChain_increasing T) p).mpr
    ⟨(graph_roof (upperChain_increasing S) _).mpr ⟨⟨⟨u,mem_upperChain.mpr uv,bt.1⟩,q,mem_upperChain.mpr hq,bt.2⟩,y⟩,
     (graph_roof (upperChain_increasing T) _).mpr ⟨⟨⟨a,ha,au.le.trans bt.1⟩,b,hb,bt.2.trans (qv.trans vb.le)⟩,z⟩⟩
  exact List.not_mem_nil (empty ▸ gate_finite_mem.mpr member)

theorem containedBand_tiled (Q : List C) (maxim : PointCertificate.Maximal Q.toFinset)
    (order : Q.Pairwise (fun a b => a.origin.1<b.origin.1)) (empty : gates (UpperChain S) (UpperChain T)=[])
    {p : Point × Point} (out : containedBand (UpperChain S) (UpperChain T)=some p) : Tiled Q p := by
  cases ul : tipInside (UpperChain S) (UpperChain T) true with
  | none => simp [containedBand,ul] at out
  | some u =>
    cases vr : tipInside (UpperChain S) (UpperChain T) false with
    | none => simp [containedBand,ul,vr] at out
    | some v =>
      cases ll : endpoint (UpperChain T) true with
      | none => simp [containedBand,ul,vr,ll] at out
      | some l =>
        cases rr : endpoint (UpperChain T) false with
        | none => simp [containedBand,ul,vr,ll,rr] at out
        | some r =>
          obtain rfl : (l,r)=p := by simpa [containedBand,ul,vr,ll,rr] using out
          obtain ⟨ut,ui⟩ := tipInside_spec.mp ul
          obtain ⟨vt,vi⟩ := tipInside_spec.mp vr
          obtain ⟨tile,gs,coords⟩ := enclosed_tiling Q maxim order ll rr ut vt (fun q hq => by
            simpa [clippedRegion] using no_meetings_enclosed ut vt ui vi empty q hq)
          have filt : ((Q.map Selected.ofCertificate).filter (inBand (l.1,r.1)))=Q.map Selected.ofCertificate := by
            apply List.filter_eq_self.mpr
            intro s h
            obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
            exact decide_eq_true ⟨resident_interior c ll,resident_interior c rr⟩
          unfold Tiled
          dsimp only
          rw [filt]
          refine ⟨tile,⟨gs,coords⟩,?_,?_⟩
          · simpa [clippedRegion] using tip_front ((endpoint_spec ..).mp ll).1
          · simpa [clippedRegion] using tip_front ((endpoint_spec ..).mp rr).1

end DCH.Merger.Exterior
