module
public import DCH.Unified.Merger.PhysMergerFinal.ContactBand.Interior
import Mathlib.Tactic

/-! On the outside of an archived stationary interval, an equality
has a nonempty interval on which the edited roof is strictly lower. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.ContactBand
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open Set OracleArray TreeSplitter Contact

variable {S V T U : Finset Point} {H K : Finset Shortcut} {back : Bool}
  {a b : InitialEnd S T U H} {e : EdgeEquality S T H} {F : List (SiteBand S T H)}


variable {p q : Point} {d : BoundRec} {τ : Params} {v : EdgeEquality S V H}
  {l r : ℝ}

def Reversal (S T : Finset Point) (l r : ℝ) :=
  ∀ x ∈ Ioo l r, roof (UpperChain T) x < roof (UpperChain S) x

def Left (S T : Finset Point) (v : Point) :=
  v ∈ upperVertices S ∨ ∃ z < v.1, Reversal S T z v.1

def Right (S T : Finset Point) (v : Point) :=
  v ∈ upperVertices S ∨ ∃ z > v.1, Reversal S T v.1 z

private theorem unequal (gp : GeneralPosition (S ∪ V : Finset Point)) (dis : Disjoint S V)
    (adj : Adjacent (upperVertices V) p q) (on : v.point ∈ segment ℝ p q) :
    edgeSlope v.l v.r ≠ edgeSlope p q := by
  intro eq
  have opp : Contact.Opposite S V V := ⟨gp,dis,upperVertices_subset _⟩
  apply Contact.denominator opp adj on
  unfold edgeSlope at eq
  rw [div_eq_div_iff (sub_pos.mpr v.edge.2.2.1).ne' (sub_pos.mpr adj.2.2.1).ne'] at eq
  simp only [homMeet,homCross,homLine]
  linarith

private theorem point_line (adj : Adjacent (upperVertices V) p q)
    (on : v.point ∈ segment ℝ p q) :
    edgeHeight v.l v.r v.point.1 = edgeHeight p q v.point.1 := by
  rw [←edge_roof v.edge ⟨v.column.1.le,v.column.2.le⟩,←v.height]
  have line := Exact.onLine on
  unfold orientReal at line
  unfold edgeHeight edgeSlope
  field_simp [(sub_pos.mpr adj.2.2.1).ne']
  linarith

private theorem dominates (sub : upperClosure T ⊆ upperClosure V)
    (adj : Adjacent (upperVertices V) p q)
    {x : ℝ} {a b : Point} (ma : a ∈ UpperChain T) (mb : b ∈ UpperChain T)
    (lo : a.1 ≤ x) (hi : x ≤ b.1) :
    roof (UpperChain T) x ≤ edgeHeight p q x :=
  upperEdge_support adj (x,roof (UpperChain T) x)
    (sub (closure_iff_roof.mpr ⟨⟨⟨a,ma,lo⟩,b,mb,hi⟩,le_rfl⟩))

theorem prior_left (gp : GeneralPosition (S ∪ V : Finset Point)) (dis : Disjoint S V)
    (sub : upperClosure T ⊆ upperClosure V)
    (dom : InnerSpan (UpperChain T) v.point.1)
    (old : Prior S V v.point.1 r) (width : v.point.1 < r)
    (desc : d.matches τ false (.equality v)) : Left S T v.point := by
  obtain ⟨_,_,line,_,adj,on⟩ := desc
  obtain ⟨⟨p,mp,lp⟩,q,mq,hq⟩ := dom
  obtain ⟨y,ly,hy⟩ := exists_between (lt_min width v.column.2)
  obtain ⟨yr,ye⟩ := lt_min_iff.mp hy
  have before : roof (UpperChain S) y ≤ edgeHeight (line.a.eval τ) (line.b.eval τ) y :=
    upperEdge_support adj _ (old y ⟨ly,yr⟩)
  rw [edge_roof v.edge ⟨(v.column.1.trans ly).le,ye.le⟩] at before
  have cross := point_line adj on
  have tilt : edgeSlope v.l v.r < edgeSlope (line.a.eval τ) (line.b.eval τ) := by
    rcases (unequal gp dis adj on).lt_or_gt with lt|gt
    · exact lt
    have := mul_pos (sub_pos.mpr gt) (sub_pos.mpr ly)
    unfold edgeHeight at before cross
    linarith
  refine .inr ⟨_,max_lt lp v.column.1,?_⟩
  intro x hx
  obtain ⟨px,lo⟩ := max_lt_iff.mp hx.1
  rw [edge_roof v.edge ⟨lo.le,(hx.2.trans v.column.2).le⟩]
  apply (dominates sub adj mp mq px.le (hx.2.trans hq).le).trans_lt
  have := mul_pos (sub_pos.mpr tilt) (sub_pos.mpr hx.2)
  unfold edgeHeight at cross ⊢
  linarith

theorem prior_right (gp : GeneralPosition (S ∪ V : Finset Point)) (dis : Disjoint S V)
    (sub : upperClosure T ⊆ upperClosure V)
    (dom : InnerSpan (UpperChain T) v.point.1)
    (old : Prior S V l v.point.1) (width : l < v.point.1)
    (desc : d.matches τ true (.equality v)) : Right S T v.point := by
  obtain ⟨_,_,line,_,adj,on⟩ := desc
  obtain ⟨⟨p,mp,lp⟩,q,mq,hq⟩ := dom
  obtain ⟨y,ly,hy⟩ := exists_between (max_lt width v.column.1)
  obtain ⟨yr,ye⟩ := max_lt_iff.mp ly
  have before : roof (UpperChain S) y ≤ edgeHeight (line.a.eval τ) (line.b.eval τ) y :=
    upperEdge_support adj _ (old y ⟨yr,hy⟩)
  rw [edge_roof v.edge ⟨ye.le,(hy.trans v.column.2).le⟩] at before
  have cross := point_line adj on
  have tilt : edgeSlope (line.a.eval τ) (line.b.eval τ) < edgeSlope v.l v.r := by
    rcases (unequal gp dis adj on).lt_or_gt with lt|gt
    · have := mul_pos (sub_pos.mpr lt) (sub_pos.mpr hy)
      unfold edgeHeight at before cross
      linarith
    exact gt
  refine .inr ⟨_,lt_min hq v.column.2,?_⟩
  intro x hx
  obtain ⟨qx,hi⟩ := lt_min_iff.mp hx.2
  rw [edge_roof v.edge ⟨(v.column.1.trans hx.1).le,hi.le⟩]
  apply (dominates sub adj mp mq (lp.trans hx.1).le qx.le).trans_lt
  have := mul_pos (sub_pos.mpr tilt) (sub_pos.mpr hx.1)
  unfold edgeHeight at cross ⊢
  linarith

end DCH.Unified.Merger.PhysMergerFinal.Start.ContactBand
