module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Faces
import Mathlib.Tactic

/-! For crossings, inversion is the only obstruction to reusing the
stored line. A selected ray additionally has to retain its facing exit. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace Fixed
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {i j : SiteEnd S V L} {a d : SiteEnd S T H}
  {bound : BoundRec} {high : Bool} {z : SiteData}


theorem side_triples (I J : Inputs) (K G : Finset Point) (b : Bool) :
    ∀ᶠ τ in levels, NoThreeCollinear (((painted τ I K).side b).toFinset ∪
      ((painted τ J G).side b).toFinset : Finset Point) := by
  filter_upwards [both_triples I J K G] with τ pool
  apply restrict_triples pool
  intro p m
  rcases Finset.mem_union.mp m with m|m
  · exact Finset.mem_union_left _ (Tie.side_in (List.mem_toFinset.mp m))
  exact Finset.mem_union_right _ (Tie.side_in (List.mem_toFinset.mp m))

theorem equality_edge (oldGP : GeneralPosition (S ∪ V : Finset Point)) (oldDis : Disjoint S V)
    (triples : NoThreeCollinear (V ∪ T : Finset Point))
    (shrink : upperClosure T ⊆ upperClosure V)
    {e : EdgeEquality S V L}
    (before : bound.matches τ high (.equality e))
    (u : Updated T (discretize T H) H (.equality e)) (ok : u.current.inversions = 0) :
    ∀ l ∈ bound.line, Adjacent (upperVertices T) (l.a.eval τ) (l.b.eval τ) := by
  obtain ⟨_,_,line,at_,adj,on_⟩ := before
  intro l ml
  obtain rfl := Option.some.inj ((show bound.line = some line from at_).symm.trans ml)
  obtain ⟨a,col⟩ := (Cursor.column_iff u).mpr ok
  have same : e.point = a.point := Cursor.same_point col
  have hit := Historical.endpoint_mem a
  rw [discretize_exact] at hit
  exact retain triples shrink adj on_ (internal (e:=e) oldGP oldDis)
    (same.symm ▸ (mem_clippedRegion.mp hit).1)

def unchanged (high : Bool) :
    {i : SiteEnd S V L} → Updated T (discretize T H) H i → Prop
  | _,.selected p (.retains q _) =>
    (if high then p.left else p.right) = if high then q.left else q.right
  | _,_ => True

theorem reusable_iff (oldGP : GeneralPosition (S ∪ V : Finset Point)) (oldDis : Disjoint S V)
    (triples : NoThreeCollinear (V ∪ T : Finset Point))
    (shrink : upperClosure T ⊆ upperClosure V)
    (before : bound.matches τ high i) (u : Updated T (discretize T H) H i) :
    Cursor.Reusable τ high bound u ↔ u.current.inversions = 0 ∧ unchanged high u := by
  cases u with
  | lost => exact iff_of_false id (fun h => by cases h.1)
  | equality e f same =>
    exact iff_of_true (equality_edge oldGP oldDis triples shrink before
      (.equality e f same) rfl) ⟨rfl,trivial⟩
  | selected p c => cases c with
    | inverted => exact iff_of_false id (fun h => by cases h.1)
    | retains => exact ⟨fun keep => ⟨rfl,keep⟩,fun h => h.2⟩

theorem equality_iff (oldGP : GeneralPosition (S ∪ V : Finset Point)) (oldDis : Disjoint S V)
    (triples : NoThreeCollinear (V ∪ T : Finset Point))
    (shrink : upperClosure T ⊆ upperClosure V) (kind : bound.kind = .equality)
    (before : bound.matches τ high i) (u : Updated T (discretize T H) H i) :
    Cursor.Reusable τ high bound u ↔ u.current.inversions = 0 := by
  rw [reusable_iff oldGP oldDis triples shrink before u]
  refine ⟨And.left,fun ok => ⟨ok,?_⟩⟩
  cases u with
  | selected => exact (absurd (kind.symm.trans before.1) (by decide))
  | lost => cases ok
  | equality => trivial

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
