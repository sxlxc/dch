module

public import DCH.Geometry
public import Mathlib.Analysis.Convex.Segment

/-! Public finite-set semantics of §§2.1 and 3.7. A face carries the endpoints
of the whole contact segment, including both ends of a vertical supporting face. -/

@[expose] public section

noncomputable section

namespace DCH

def turn (q a x : Point) : ℝ :=
  (a.1 - q.1) * (x.2 - q.2) - (a.2 - q.2) * (x.1 - q.1)

def dot (d p : Point) : ℝ := d.1 * p.1 + d.2 * p.2

structure Face where
  a : Point
  b : Point

/-- The full intersection of the hull with the directed supporting line.
Orientation fixes which side of the ray contains the hull. -/
def Contact (K : Set Point) (origin through : Point) (ccw : Bool) (f : Face) : Prop :=
  origin ≠ through ∧ through ∈ segment ℝ f.a f.b ∧
  (∀ x ∈ K, if ccw then 0 ≤ turn origin through x else turn origin through x ≤ 0) ∧
  K ∩ {x | turn origin through x = 0} = segment ℝ f.a f.b

/-- The other ends of the incident edges, in outgoing, incoming order for
counterclockwise traversal of a polygon. -/
inductive Neighbors
  | isolated
  | endpoint (other : Point)
  | polygon (next prev : Point)

def IncidentNeighbors (K : Set Point) (q : Point) : Neighbors → Prop
  | .isolated => K = {q}
  | .endpoint r => q ≠ r ∧ K = segment ℝ q r
  | .polygon a b => turn q a b > 0 ∧
      Contact K q a true ⟨q, a⟩ ∧ Contact K q b false ⟨q, b⟩

inductive HullOp
  | insert (p : Point)
  | delete (p : Point)
  | extreme (direction : Point)
  | tangent (q : Point)
  | neighbor (q : Point)

inductive Answer
  | done
  | empty
  | extreme (p : Point)
  | outside (left right : Face)
  | interior
  | edge (face : Face)
  | vertex (incident : Neighbors)

def HullOp.legal (op : HullOp) (S : Finset Point) : Prop :=
  match op with
  | .insert p => p ∉ S
  | .delete p => p ∈ S
  | .extreme _ => True
  | .tangent _ => True
  | .neighbor q => S = ∅ ∨ q ∈ (convexHull ℝ (↑S : Set Point)).extremePoints ℝ

def HullOp.apply (op : HullOp) (S : Finset Point) : Finset Point :=
  match op with
  | .insert p => Insert.insert p S
  | .delete p => S.erase p
  | _ => S

/-- Answer relation before the operation. The two contacts may coincide for a
singleton or when an exterior query lies on the affine hull of a segment. -/
def ValidAnswer (S : Finset Point) (op : HullOp) (ans : Answer) : Prop :=
  let K := convexHull ℝ (↑S : Set Point)
  match op, ans with
  | .insert _, .done | .delete _, .done => True
  | .extreme _, .empty | .neighbor _, .empty | .tangent _, .empty => S = ∅
  | .extreme d, .extreme p => p ∈ S ∧ ∀ a ∈ S, dot d a ≤ dot d p
  | .tangent q, .outside l r =>
    q ∉ K ∧ Contact K q l.a true l ∧ Contact K q r.a false r
  | .tangent q, .interior => q ∈ interior K
  | .tangent q, .edge f => f.a ≠ f.b ∧ q ∈ openSegment ℝ f.a f.b ∧
      (Contact K f.a f.b true f ∨ Contact K f.a f.b false f)
  | .tangent q, .vertex ns | .neighbor q, .vertex ns => IncidentNeighbors K q ns
  | _, _ => False

theorem validAnswer_extreme_exists (S : Finset Point) (d : Point) :
    ∃ a, ValidAnswer S (.extreme d) a := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨.empty, h⟩
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image (dot d) h
  exact ⟨.extreme p, hp, hmax⟩

theorem validAnswer_singleton_neighbor (p : Point) :
    ValidAnswer {p} (.neighbor p) (.vertex .isolated) := by
  simp [ValidAnswer, IncidentNeighbors]

theorem validAnswer_segment_neighbor {a b : Point} (hab : a ≠ b) :
    ValidAnswer {a,b} (.neighbor a) (.vertex (.endpoint b)) := by
  simp [ValidAnswer, IncidentNeighbors, convexHull_pair, hab]

end DCH
