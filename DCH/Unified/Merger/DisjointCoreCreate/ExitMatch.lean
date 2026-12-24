module
public import DCH.Unified.Merger.DisjointCoreCreate.EventBound
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate.Anchors
open DCH.Merger Overlay PerturbCmp SymbolicCreate DisjointCore Archive
open scoped Classical

variable {S T U : Finset Point} {G : Finset Shortcut} {p q a : Loc} {b : Option Loc}
    {t : Params} {m : MergerInit.Marker} {hi : Bool} {c : PointCertificate S T G}

/-- The two nonempty cases of the ray slider, with the permanent locators
corresponding to the symbolic endpoint tags. -/
def exitColumn (p q a : Loc) : Option Loc → SymX
  | none => .point a.point
  | some b => .meet p.point q.point a.point b.point

theorem meet_height {u v x y : Point} (lt : u.1 < v.1)
    (nz : (homMeet u v x y).2.2 ≠ 0) :
    let h := homMeet u v x y
    h.2.1 / h.2.2 = lineYAt u v (h.1 / h.2.2) := by
  dsimp only [lineYAt]
  field_simp [(sub_pos.mpr lt).ne']
  simp only [homMeet,homCross,homLine]
  ring

theorem exit_height (adj : Adjacent (upperVertices S) (p.eval t) (q.eval t))
    (eq : (endpoint hi p q).eval t = c.origin) :
    let z := if hi then c.left else c.right
    z.2 = lineYAt (p.eval t) (q.eval t) z.1 := by
  cases hi
  · change q.eval t = c.origin at eq
    rw [eq] at adj ⊢
    simp [PointCertificate.right,VertexRays.rightPoint,c.rays.left_of_adjacent adj,
      lineYAt,edgeSlope]
    field_simp [(sub_pos.mpr adj.2.2.1).ne']
    ring
  change p.eval t = c.origin at eq
  rw [eq] at adj ⊢
  simp [PointCertificate.left,VertexRays.leftPoint,c.rays.right_of_adjacent adj,
    lineYAt,edgeSlope]
  ring

theorem point_matches (adj : Adjacent (upperVertices S) (p.eval t) (q.eval t))
    (origin : (endpoint hi p q).eval t = c.origin)
    (agree : MergerInit.Agrees U t m (.ofCertificate c))
    (col : (if hi then m.left else m.right) = exitColumn p q a b) (i j : ℕ) :
    ((pointSpec hi p q (some a) b).data i j).matches t hi (.selected c) := by
  let z := if hi then c.left else c.right
  have h : (exitColumn p q a b).denominatorsNeZero t ∧
      (exitColumn p q a b).evalX t = z.1 := by
    rw [← col]
    unfold z
    cases hi
    · exact ⟨agree.right.2,agree.atRight⟩
    exact ⟨agree.left.2,agree.atLeft⟩
  have y : z.2 = lineYAt (p.eval t) (q.eval t) z.1 := exit_height adj origin
  refine ⟨rfl,origin,⟨i,p,q,some a,b,none⟩,rfl,adj,?_,a,rfl,?_⟩
  · rw [← origin];cases hi <;> rfl
  cases b with
  | none => exact ⟨h.2.symm,y⟩
  | some b =>
    have nz : (homMeet (p.eval t) (q.eval t) (a.eval t) (b.eval t)).2.2 ≠ 0 := h.1
    refine ⟨nz,Prod.ext h.2 ?_⟩
    exact (meet_height adj.2.2.1 nz).trans
      ((congrArg (lineYAt (p.eval t) (q.eval t)) h.2).trans y.symm)

end DCH.Unified.Merger.DisjointCoreCreate.Anchors
