module

public import DCH.Merger.TranslateBypasses
import Mathlib.Tactic

/-! # Geometric type of each reported equality in general position -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical

inductive EqualityGeometry (S T : Finset Point) (q : Point) : Prop where
  | finite (a b c d : Point)
      (ab : Adjacent (upperVertices S) a b) (cd : Adjacent (upperVertices T) c d)
      (ax : q.1 ∈ Ioo a.1 b.1) (bx : q.1 ∈ Ioo c.1 d.1)
      (ay : q.2=edgeHeight a b q.1) (by' : q.2=edgeHeight c d q.1)
      (transverse : edgeSlope a b ≠ edgeSlope c d)
  | side (left : Bool) (a b tip : Point) (ab : Adjacent (upperVertices S) a b)
      (ax : q.1 ∈ Ioo a.1 b.1) (height : q.2=edgeHeight a b q.1)
      (tv : tip ∈ upperVertices T) (col : tip.1=q.1) (above : tip ∉ upperClosure S)
      (extreme : if left then ∀ p ∈ T, tip.1 ≤ p.1 else ∀ p ∈ T, p.1 ≤ tip.1)

private theorem boundary_case {S : Finset Point} {p : Point} (hp : p ∈ upperHull S) (outside : p ∉ S) :
    (∃ a b, Adjacent (upperVertices S) a b ∧ p.1 ∈ Ioo a.1 b.1 ∧ p.2 = edgeHeight a b p.1) ∨
    ∃ c ∈ upperVertices S, c.1=p.1 ∧ p.2 < c.2 ∧ ((∀ x ∈ S, c.1 ≤ x.1) ∨ (∀ x ∈ S, x.1 ≤ c.1)) := by
  rcases (upperHull_iff_graph_or_ray _).mp hp with ⟨e,he,on⟩ | ray
  · obtain ⟨vl,shape⟩ := edge_shape (upperChain_increasing S) he
    have lS := upperVertices_subset _ (mem_upperChain.mp vl)
    rcases shape with flat | shape
    · have col := on.1
      rw [←flat] at col
      exact (outside (Edge.at_left on (col.2.antisymm col.1) ▸ lS)).elim
    · have adj : Adjacent (upperVertices S) e.l e.r := by
        simpa only [Adjacent,Finset.mem_coe,List.mem_toFinset,mem_upperChain] using shape
      refine .inl ⟨e.l,e.r,adj,⟨lt_of_le_of_ne on.1.1 (fun eq => outside (Edge.at_left on eq.symm ▸ lS)),?_⟩,on.2⟩
      apply lt_of_le_of_ne on.1.2
      intro eq
      have py := on.2
      rw [eq] at py
      have atR := (Edge.on_right (e := e) (Or.inl adj.2.2.1)).2
      exact outside ((Prod.ext eq (py.trans atR.symm)) ▸ upperVertices_subset _ adj.2.1)
  · obtain ⟨⟨⟨a,ha,ap⟩,b,hb,pb⟩,no,low⟩ := ray
    have av := mem_upperChain.mp ha
    have bv := mem_upperChain.mp hb
    have ce : p ∈ upperClosure S := (isClosed_upperClosure S).closure_eq ▸ hp.1
    have tip {c : Point} (cv : c ∈ upperVertices S) (eq : c.1=p.1) : p.2 < c.2 :=
      lt_of_le_of_ne (upperVertex_top cv (eq ▸ ce)) (fun ey => outside
        ((Prod.ext eq.symm ey) ▸ upperVertices_subset _ cv))
    by_cases earlier : ∃ x ∈ UpperChain S, x.1 < p.1
    · have last (x) (hx : x ∈ UpperChain S) := le_of_not_gt (fun lt => no ⟨earlier,x,hx,lt⟩)
      have eq := (last b hb).antisymm pb
      refine .inr ⟨b,bv,eq,tip bv eq,.inr (fun x hx => ?_)⟩
      obtain ⟨_,r,rv,xr⟩ := vertex_span_of_inputs hx hx
      exact xr.trans ((last r (mem_upperChain.mpr rv)).trans eq.ge)
    · have first (x) (hx : x ∈ UpperChain S) := le_of_not_gt (fun lt => earlier ⟨x,hx,lt⟩)
      have eq := ap.antisymm (first a ha)
      refine .inr ⟨a,av,eq,tip av eq,.inl (fun x hx => ?_)⟩
      obtain ⟨⟨l,lv,lx⟩,_⟩ := vertex_span_of_inputs hx hx
      exact eq.le.trans ((first l (mem_upperChain.mpr lv)).trans lx)

theorem crossing_slopes {S T : Finset Point} {a b c d q : Point}
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (ab : Adjacent (upperVertices S) a b) (cd : Adjacent (upperVertices T) c d)
    (ay : q.2=edgeHeight a b q.1) (by' : q.2=edgeHeight c d q.1) : edgeSlope a b ≠ edgeSlope c d := by
  intro same
  have ca : OnLine (joinLine a b) c := by
    unfold OnLine joinLine dual
    unfold edgeHeight at ay by'
    rw [←same] at by'
    linarith
  have ha := upperVertices_subset _ ab.1
  have hb := upperVertices_subset _ ab.2.1
  have hc := upperVertices_subset _ cd.1
  rcases gp.triples _ a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb) c (Finset.mem_union_right _ hc)
    (onLine_join_left ..) (onLine_join_right ab.2.2.1.ne) ca with eq | eq | eq
  · exact ab.2.2.1.ne (congrArg Prod.fst eq)
  · exact Finset.disjoint_left.mp dis ha (eq ▸ hc)
  · exact Finset.disjoint_left.mp dis hb (eq ▸ hc)

theorem classify_equality {S T : Finset Point} {q : Point}
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T) (qs : q ∈ upperHull S) (qt : q ∈ upperHull T) :
    EqualityGeometry S T q ∨ EqualityGeometry T S q := by
  have swap : GeneralPosition (T ∪ S : Finset Point) := by rwa [Finset.union_comm]
  have noS : q ∉ S := fun h => no_partner_boundary gp h (Finset.disjoint_left.mp dis h) qt
  have noT : q ∉ T := fun h => no_partner_boundary swap h (Finset.disjoint_left.mp dis.symm h) qs
  have side {U V : Finset Point} {a b tip : Point} (ab : Adjacent (upperVertices U) a b)
      (ax : q.1 ∈ Ioo a.1 b.1) (ay : q.2=edgeHeight a b q.1)
      (tv : tip ∈ upperVertices V) (col : tip.1=q.1) (low : q.2 < tip.2)
      (extreme : (∀ p ∈ V, tip.1 ≤ p.1) ∨ (∀ p ∈ V, p.1 ≤ tip.1)) : EqualityGeometry U V q := by
    have high : tip ∉ upperClosure U := fun yes => low.not_ge ((upperEdge_support ab _ yes).trans_eq (col ▸ ay.symm))
    rcases extreme with first | last
    · exact .side true a b tip ab ax ay tv col high first
    · exact .side false a b tip ab ax ay tv col high last
  rcases boundary_case qs noS with ⟨a,b,ab,ax,ay⟩ | ⟨c,cv,col,low,last⟩ <;>
    rcases boundary_case qt noT with ⟨c',d',cd,cx,cy⟩ | ⟨z,zv,zcol,zlow,zlast⟩
  · exact .inl (.finite a b c' d' ab cd ax cx ay cy (crossing_slopes gp dis ab cd ay cy))
  · exact .inl (side ab ax ay zv zcol zlow zlast)
  · exact .inr (side cd cx cy cv col low last)
  · have eq := gp.columns (Finset.mem_union_left T (upperVertices_subset _ cv))
      (Finset.mem_union_right S (upperVertices_subset _ zv)) (col.trans zcol.symm)
    exact (Finset.disjoint_left.mp dis (upperVertices_subset _ cv) (eq ▸ upperVertices_subset _ zv)).elim

end DCH.Merger
