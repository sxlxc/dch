module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Pool
public import DCH.Geometry.SupportFace
import Mathlib.Tactic

/-! A shrinking hull cannot keep an interior crossing of an old edge
without retaining that edge. The proof uses a supporting face in the
union of the old and new marked input pools. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace Fixed
open SpineCore.Init.Compare (on_line)
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {i j : SiteEnd S V L} {a d : SiteEnd S T H}
  {bound : BoundRec} {high : Bool} {z : SiteData}


private theorem third {A : Finset Point} {l r p : Point}
    (gp : NoThreeCollinear A) (lt : l.1 < r.1)
    (left : l ∈ A) (right : r ∈ A) (mem : p ∈ A)
    (line : p.2 = edgeHeight l r p.1) : p = l ∨ p = r := by
  have on_ : OnLine (joinLine l r) p := by
    unfold OnLine joinLine dual
    unfold edgeHeight at line
    linarith
  have ne : l ≠ r := fun eq => lt.ne (congrArg Prod.fst eq)
  exact ((gp _ _ left _ right _ mem (onLine_join_left ..)
    (onLine_join_right lt.ne) on_).resolve_left ne).imp Eq.symm Eq.symm

theorem internal {e : EdgeEquality S V H}
    (gp : GeneralPosition (S ∪ V : Finset Point)) (dis : Disjoint S V) : e.point ∉ V := by
  intro mem
  have left := Finset.mem_union_left V (upperVertices_subset _ e.edge.1)
  have right := Finset.mem_union_left V (upperVertices_subset _ e.edge.2.1)
  rcases third gp.triples e.edge.2.2.1 left right (Finset.mem_union_right _ mem)
      (on_line e.edge.2.2.1 e.along) with l|r
  · exact Finset.disjoint_left.mp dis (upperVertices_subset _ e.edge.1) (l ▸ mem)
  exact Finset.disjoint_left.mp dis (upperVertices_subset _ e.edge.2.1) (r ▸ mem)

theorem retain {l r p : Point} (gp : NoThreeCollinear (V ∪ T : Finset Point))
    (shrink : upperClosure T ⊆ upperClosure V)
    (old : Adjacent (upperVertices V) l r)
    (segment : p ∈ segment ℝ l r) (interior : p ∉ V)
    (survive : p ∈ upperClosure T) : Adjacent (upperVertices T) l r := by
  have left := upperVertices_subset _ old.1
  have right := upperVertices_subset _ old.2.1
  have eq := on_line old.2.2.1 segment
  obtain ⟨y,lo,mem⟩ := survive
  have hi : y ≤ edgeHeight l r p.1 :=
    upperEdge_support old (p.1,y) (shrink ⟨y,le_rfl,mem⟩)
  have same := le_antisymm lo (hi.trans_eq eq.symm)
  rw [←same,Prod.mk.eta] at mem
  let d : Point := (-edgeSlope l r,1)
  let k := l.2-edgeSlope l r*l.1
  have support (a : Point) (ma : a ∈ T) : dot d a ≤ k := by
    have u := upperEdge_support old a (shrink (subset_upperClosure _ ma))
    unfold edgeHeight at u
    dsimp [d,k,dot]
    linarith
  have line (v : Point) : dot d v = k ↔ v.2 = edgeHeight l r v.1 := by
    dsimp [d,k,dot,edgeHeight]
    constructor <;> intro a <;> linarith
  have face : p ∈ convexHull ℝ ((T : Set Point) ∩ {v | dot d v = k}) := by
    rw [←hull_support_slice _ _ _ support]
    exact ⟨mem,(line _).mpr eq⟩
  have ends (v : Point) (m : v ∈ T) (f : dot d v = k) : v = l ∨ v = r :=
    third gp old.2.2.1 (Finset.mem_union_left _ left) (Finset.mem_union_left _ right)
      (Finset.mem_union_right _ m) ((line v).mp f)
  have keep (a b : Point) (before : b ∈ V)
      (which : ∀ v ∈ T, dot d v = k → v = a ∨ v = b) : a ∈ T := by
    by_contra drop
    have sub : (T : Set Point) ∩ {v | dot d v = k} ⊆ {b} :=
      fun v m => (which v m.1 m.2).resolve_left (fun e => drop (e ▸ m.1))
    have hit := convexHull_mono sub (𝕜:=ℝ) face
    rw [convexHull_singleton] at hit
    exact interior ((Set.mem_singleton_iff.mp hit).symm ▸ before)
  exact adjacent_persists old shrink (keep _ _ right ends)
    (keep _ _ left (fun v m f => (ends v m f).symm))

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
