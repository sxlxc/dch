module

public import DCH.Merger.SplicePieces
public import DCH.Merger.ClassifyEquality
public import DCH.Merger.LostEqualities
import Mathlib.Tactic

/-! Equality incidences on a removed vertex's original two edges in
the paper's general position. The bound includes supporting tangencies,
transverse intersections, and missing neighbors at vertical side rays. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical

/-- The intersection abscissas on a line avoiding all opposing input points
form a finite set. Each edge contributes at most one, as does each end ray. -/
theorem frontier_line_finite (S : Finset Point) (m k : ℝ)
    (free : ∀ a ∈ S, a.2 ≠ m*a.1+k) : {x : ℝ | linePoint m k x ∈ upperHull S}.Finite := by
  let meet (e : Edge) := (e.l.2-edgeSlope e.l e.r*e.l.1-k)/(m-edgeSlope e.l e.r)
  let A := (edges (UpperChain S)).map meet ++ (endRays (UpperChain S)).map Prod.fst
  apply (A.toFinset.finite_toSet).subset
  intro x hx
  apply List.mem_toFinset.mpr
  apply List.mem_append.mpr
  rcases (upperHull_iff_graph_or_ray _).mp hx with ⟨e,he,on⟩ | side
  · apply Or.inl
    have avoid := free e.l (upperVertices_subset _ (mem_upperChain.mp (edge_shape (upperChain_increasing S) he).1))
    have eq : m*x+k=e.l.2+edgeSlope e.l e.r*(x-e.l.1) := on.2
    have diff : m ≠ edgeSlope e.l e.r := by
      intro same; rw [←same] at eq; apply avoid; linarith
    have solved : x = meet e := by
      apply (eq_div_iff (sub_ne_zero.mpr diff)).mpr
      linarith
    exact List.mem_map.mpr ⟨e,he,solved.symm⟩
  · obtain ⟨a,ha,on⟩ := (endRay_iff (upperChain_increasing S) _).mp side
    exact Or.inr (List.mem_map.mpr ⟨a,ha,on.1.symm⟩)

/-- A nonvertical line avoiding the opposing vertices meets the entire
opposing upper boundary in at most two points. -/
theorem line_frontier_two (S : Finset Point) (m k : ℝ) (free : ∀ a ∈ S, a.2 ≠ m*a.1+k) :
    ∃ W : Finset Point, W.card ≤ 2 ∧ ∀ p ∈ upperHull S, p.2 = m*p.1+k → p ∈ W := by
  have finite := frontier_line_finite S m k free
  have parts := line_equalities (T:=S) (H:=∅) m k
  simp only [clippedRegion,Finset.notMem_empty,Set.iInter_false,Set.iInter_univ,Set.inter_univ] at parts
  let X := {x : ℝ | linePoint m k x ∈ upperHull S}
  have small : ∃ a b : ℝ, X ⊆ {a,b} := by
    rcases parts with empty | ⟨a,b,le,stretch⟩ | few
    · exact ⟨0,0,fun x hx => (show x ∈ (∅ : Set ℝ) from empty ▸ hx).elim⟩
    · change X = Icc a b at stretch
      change X.Finite at finite
      rw [stretch] at finite
      have eq : a=b := le.eq_of_not_lt (fun lt => (Icc_infinite lt) finite)
      exact ⟨a,b,by simp [stretch,eq]⟩
    · exact few
  obtain ⟨a,b,bounds⟩ := small
  refine ⟨{linePoint m k a,linePoint m k b},Finset.card_le_two,?_⟩
  intro p hp value
  have eq : linePoint m k p.1 = p := Prod.ext rfl value.symm
  have mem := bounds (show p.1 ∈ X from eq ▸ hp)
  rcases Set.mem_insert_iff.mp mem with l | r
  · exact Finset.mem_insert.mpr (.inl (eq.symm.trans (congrArg _ l)))
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (eq.symm.trans (congrArg _ r)))

theorem edge_frontier_two {S T : Finset Point} (gp : GeneralPosition (T ∪ S : Finset Point))
    (dis : Disjoint T S) {a b : Point} (adj : Adjacent (upperVertices T) a b) :
    ∃ W : Finset Point, W.card ≤ 2 ∧ ∀ p ∈ upperHull S, p.2 = edgeHeight a b p.1 → p ∈ W := by
  let m := edgeSlope a b
  let k := a.2-m*a.1
  have free (q : Point) (hq : q ∈ S) : q.2 ≠ m*q.1+k := by
    intro line
    have on : OnLine (joinLine a b) q := by dsimp [OnLine,joinLine,dual]; dsimp [m,k] at line; linarith
    have aT := upperVertices_subset _ adj.1
    have bT := upperVertices_subset _ adj.2.1
    rcases gp.triples _ a (Finset.mem_union_left _ aT) b (Finset.mem_union_left _ bT) q
        (Finset.mem_union_right _ hq) (onLine_join_left ..) (onLine_join_right adj.2.2.1.ne) on with eq|eq|eq
    · exact adj.2.2.1.ne (congrArg Prod.fst eq)
    · exact Finset.disjoint_left.mp dis aT (eq ▸ hq)
    · exact Finset.disjoint_left.mp dis bT (eq ▸ hq)
  obtain ⟨W,card,cover⟩ := line_frontier_two S m k free
  exact ⟨W,card,fun p hp h => cover p hp (by rw [h]; dsimp [edgeHeight,m,k]; ring)⟩

theorem vertical_frontier_one {S T : Finset Point} (gp : GeneralPosition (T ∪ S : Finset Point))
    (dis : Disjoint T S) {a : Point} (ha : a ∈ T) {p : Point} (front : p ∈ upperHull S)
    (x : p.1=a.1) : p = (a.1,roof (UpperChain S) a.1) := by
  have distinct (q : Point) (hq : q ∈ UpperChain S) : a.1 ≠ q.1 := by
    have mem := upperVertices_subset _ (mem_upperChain.mp hq)
    exact fun e => Finset.disjoint_left.mp dis ha ((gp.columns (Finset.mem_union_left _ ha) (Finset.mem_union_right _ mem) e) ▸ mem)
  rcases (upperHull_iff_graph_or_ray _).mp front with g | side
  · exact Prod.ext x (((graph_roof (upperChain_increasing S) _).mp g).2.trans (congrArg _ x))
  · obtain ⟨⟨⟨l,hl,lx⟩,r,hr,xr⟩,no,_⟩ := side
    exact (no ⟨⟨l,hl,lt_of_le_of_ne lx (fun e => distinct l hl (e.trans x).symm)⟩,
      r,hr,lt_of_le_of_ne xr (fun e => distinct r hr (x.symm.trans e))⟩).elim

namespace SpliceView
variable {S T U : Finset Point} {v : SpliceView}

/-- The two original features of a splice, using the end ray for a missing neighbor. -/
def onLeft (v : SpliceView) (p : Point) := match v.leftEnd with
  | none => p.1=v.old.1
  | some l => p.2=edgeHeight l v.old p.1

def onRight (v : SpliceView) (p : Point) := match v.rightEnd with
  | none => p.1=v.old.1
  | some r => p.2=edgeHeight v.old r p.1

theorem on_incident {a b p : Point} (edge : Adjacent (upperVertices T) a b)
    (span : p.1 ∈ Icc a.1 b.1) (inside : InnerSpan (UpperChain T) p.1)
    (old : p ∈ upperHull T) : p.2=edgeHeight a b p.1 := by
  have exactCl : clippedRegion (upperClosure T) ∅ = upperClosure T := by simp [clippedRegion]
  have f := frontier_on_original_or_cut (H:=∅) edge span (by rwa [exactCl]) (clipped_interior_column inside)
  exact f.resolve_right (by simp)

theorem Valid.lost_on_incident (h : v.Valid T U) (shrink : upperClosure U ⊆ upperClosure T)
    {p : Point} (old : p ∈ upperHull T) (lost : p ∉ upperHull U) : v.onLeft p ∨ v.onRight p := by
  have oldEq : clippedRegion (upperClosure T) ∅ = upperClosure T := by simp [clippedRegion]
  have newEq : clippedRegion (upperClosure U) ∅ = upperClosure U := by simp [clippedRegion]
  have edit := h.lost_in_edit (p:=p) (H:=∅) shrink (by rwa [oldEq]) (by rwa [newEq])
  rcases h.incident_column ((isClosed_upperClosure T).closure_eq ▸ old.1) edit with
      ⟨l,hl,span,inner⟩ | ⟨r,hr,span,inner⟩ | ⟨side,eq⟩
  · exact .inl (by simpa [onLeft,hl] using on_incident (h.old_left_link hl) span inner old)
  · exact .inr (by simpa [onRight,hr] using on_incident (h.old_right_link hr) span inner old)
  · exact side.imp (fun hl => by simpa [onLeft,hl] using eq) (fun hr => by simpa [onRight,hr] using eq)

/-- The actual old equality set minus the new boundary, including
all end-ray contacts. No transversality assumption on the edited lines. -/
theorem Valid.lost_equalities_bound (h : v.Valid T U) (shrink : upperClosure U ⊆ upperClosure T)
    (gp : GeneralPosition (T ∪ S : Finset Point)) (dis : Disjoint T S) :
    ∃ F : Finset Point, (F : Set Point) = (upperHull T ∩ upperHull S) \ upperHull U ∧ F.card ≤ 4 := by
  have tip := upperVertices_subset _ h.old_vertex
  have vertical : ∃ W : Finset Point, W.card ≤ 2 ∧ ∀ p ∈ upperHull S, p.1=v.old.1 → p ∈ W := by
    refine ⟨{(v.old.1,roof (UpperChain S) v.old.1)},by simp,fun p hp x => ?_⟩
    exact Finset.mem_singleton.mpr (vertical_frontier_one gp dis tip hp x)
  have lhs : ∃ W : Finset Point, W.card ≤ 2 ∧ ∀ p ∈ upperHull S, v.onLeft p → p ∈ W := by
    cases hl : v.leftEnd with
    | none => simpa [onLeft,hl] using vertical
    | some l => simpa [onLeft,hl] using edge_frontier_two gp dis (h.old_left_link hl)
  have rhs : ∃ W : Finset Point, W.card ≤ 2 ∧ ∀ p ∈ upperHull S, v.onRight p → p ∈ W := by
    cases hr : v.rightEnd with
    | none => simpa [onRight,hr] using vertical
    | some r => simpa [onRight,hr] using edge_frontier_two gp dis (h.old_right_link hr)
  obtain ⟨A,na,coverA⟩ := lhs
  obtain ⟨B,nb,coverB⟩ := rhs
  let X := (upperHull T ∩ upperHull S) \ upperHull U
  have sub (p : Point) (hx : p ∈ X) : p ∈ A ∪ B := Finset.mem_union.mpr
    ((h.lost_on_incident shrink hx.1.1 hx.2).imp (coverA p hx.1.2) (coverB p hx.1.2))
  refine ⟨(A ∪ B).filter (· ∈ X),?_,?_⟩
  · ext p
    exact Finset.mem_filter.trans ⟨And.right,fun hp => ⟨sub p hp,hp⟩⟩
  · exact (Finset.card_filter_le ..).trans ((Finset.card_union_le ..).trans (by omega))

end SpliceView
end DCH.Merger
