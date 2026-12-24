module
public import DCH.Unified.Merger.TwoPhaseEngine.CursorCompatibility
import Mathlib.Tactic

/-! Reusing an archived descriptor requires more than a surviving
column. A selected ray must keep its facing exit. A crossing needs its
stored outer edge to remain adjacent on the edited hull. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp Overlay Filter PhysMergerStep DisjointCoreTwoPhase ColumnRay Historical CutList
open scoped Classical

namespace Cursor

variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {i j : SiteEnd S V L} {a d : SiteEnd S T H}
  {bound : BoundRec} {high : Bool} {z : SiteData}

def Reusable (τ : Params) (high : Bool) (bound : BoundRec) :
    {i : SiteEnd S V L} → Updated T (discretize T H) H i → Prop
  | _,.selected p (.retains q _) =>
    (if high then p.left else p.right) = if high then q.left else q.right
  | _,.equality .. =>
    ∀ l ∈ bound.line, Adjacent (upperVertices T) (l.a.eval τ) (l.b.eval τ)
  | _,.selected _ (.inverted _) | _,.lost .. => False

private theorem exit_unique {l : Line} {p q : Point}
    (a : l.exitAt τ p) (b : l.exitAt τ q) : p = q := by
  obtain ⟨v,hv,one⟩ := a
  obtain ⟨w,hw,two⟩ := b
  obtain rfl := Option.some.inj ((show l.hitA = some v from hv).symm.trans hw)
  cases eq : l.hitB with
  | none =>
    rw [eq] at one two
    obtain ⟨x,y⟩ := one
    obtain ⟨u,v⟩ := two
    rw [x] at y
    rw [u] at v
    exact Prod.ext (x.trans u.symm) (y.trans v.symm)
  | some t =>
    rw [eq] at one two
    exact one.2.symm.trans two.2

private theorem equality_edges {e : EdgeEquality S V L} {f : EdgeEquality S T H}
    (same : f.point = e.point) : e.l = f.l ∧ e.r = f.r := by
  apply Prod.mk.inj
  by_contra ne
  have col := f.column
  rw [same] at col
  rcases edges_ordered upperVertex_x_injective e.edge f.edge ne with p|p
  · exact e.column.2.not_ge (p.trans col.1.le)
  exact col.2.not_ge (p.trans e.column.1.le)

theorem reusable_iff (oldGP : GeneralPosition (S ∪ V : Finset Point)) (oldDis : Disjoint S V)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (before : bound.matches τ high i) (u : Updated T (discretize T H) H i) :
    Reusable τ high bound u ↔ ∃ a : SiteEnd S T H, bound.matches τ high a := by
  have fixed {v : SiteEnd S T H} (point : v.point = i.point) :
      (∃ a : SiteEnd S T H, bound.matches τ high a) ↔ bound.matches τ high v := by
    refine ⟨?_,fun ok => ⟨v,ok⟩⟩
    rintro ⟨a,now⟩
    have col := (congrArg Prod.fst point).trans (same_column oldGP oldDis gp dis before now)
    exact (SiteEnd.column_injective col : v = a).symm ▸ now
  by_cases lost : u.current.inversions ≠ 0
  · refine iff_of_false ?_ (lost_bound oldGP oldDis gp dis before u lost)
    cases u with
    | lost => exact id
    | equality => exact (lost rfl).elim
    | selected _ f => cases f with
      | retains => exact (lost rfl).elim
      | inverted => exact id
  have zero := of_not_not lost
  cases u with
  | lost => cases zero
  | equality e f same =>
    rw [fixed (v:=.equality f) same]
    constructor
    · intro keep
      have edges := equality_edges same
      exact (Archive.Evidence.retained before same.symm
        (by rw [edges.1,edges.2]) keep).matches
    intro now
    obtain ⟨_,_,line,m,adj,_⟩ := now
    intro l ml
    obtain rfl := Option.some.inj ((show bound.line = some line from m).symm.trans ml)
    exact adj
  | selected p f =>
    cases f with
    | inverted => cases zero
    | retains q same =>
      rw [fixed (v:=.selected q) same.symm]
      constructor
      · exact fun keep => (Archive.Evidence.kept before same keep).matches
      intro now
      obtain ⟨_,_,l,ml,_,_,one⟩ := before
      obtain ⟨_,_,r,mr,_,_,two⟩ := now
      obtain rfl := Option.some.inj ((show bound.line = some l from ml).symm.trans mr)
      exact exit_unique one two

end Cursor

end DCH.Unified.Merger.TwoPhaseEngine
