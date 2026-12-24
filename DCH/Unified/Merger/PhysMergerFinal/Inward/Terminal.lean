module
public import DCH.Unified.Merger.PhysMergerFinal.Inward.First
import Mathlib.Tactic

/-! At a contact the two lines reverse their order. Therefore the
exhaustion test cannot hide a crossing in the terminal pair. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Inward
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay
open TieBookWrapper (Heap)
open TwoPhaseEngine TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open scoped Classical

variable {s t u : State} {f : Heap} {q p r : Exact.Query}
  {east pick more : Bool} {τ : Params}

open Set
variable {S T : Finset Point} {xs ys : List Loc} {x y z : ℝ} {g : Gate}
  {loc out : Point → Loc} {a b c d : Point}
variable {H : Finset Shortcut} {e : EdgeEquality S T H}

private theorem pass (h : Ends east S z a b) (miss : ∀ u ∈ upperVertices S, u.1 ≠ z) :
    Through east S z a b := by
  have ne : axis east b.1 ≠ axis east z := by
    cases east <;> simpa [axis] using miss b h.1.points.2.1
  exact ⟨h.1,h.2.1,h.2.2.lt_of_ne ne.symm⟩

theorem Lanes.hit (m : Lanes f east τ xs ys S T loc out)
    (fence : Fenced g east S T loc out y)
    (flag : g.flag = .nil ↔ roof (UpperChain T) y < roof (UpperChain S) y)
    (range : axis east e.point.1 ∈ Ioc (axis east x) (axis east y))
    (height : e.point.2 = roof (UpperChain T) e.point.1)
    (above : Before east S T x e.point.1)
    (ab : Ends east S e.point.1 a b) (cd : Ends east T e.point.1 c d) :
    ∃ ans, Path f east g ⟨loc a,loc b,out c,out d⟩ ans 1 ∧
      ∀ t, Output t ans → ∃ q, Contact.Result f east τ xs ys T e t q := by
  have first := pass ab (fun _ h => e.no_vertex h)
  have second := pass cd (m.opp.miss e height)
  have l := m.first.segment ab.1
  have r := m.second.segment cd.1
  have L : col east τ (loc a) < axis east e.point.1 ∧
      axis east e.point.1 < col east τ (loc b) := by
    rw [col,col,m.first.eval _ ab.1.points.1,m.first.eval _ ab.1.points.2.1]
    exact first.2
  have R : col east τ (out c) < axis east e.point.1 ∧
      axis east e.point.1 < col east τ (out d) := by
    rw [col,col,m.second.eval _ cd.1.points.1,m.second.eval _ cd.1.points.2.1]
    exact second.2
  have eq : roofAt east S (axis east e.point.1) = roofAt east T (axis east e.point.1) := by
    rw [reflected_roof,reflected_roof,←e.height,height]
  have after_ := crossed l r L R range.1 above eq
  have safe : ¬g.stops ⟨loc a,loc b,out c,out d⟩ := by
    intro stop
    have pos := flag.mp stop.1
    rcases range.2.eq_or_lt with same | lt
    · rw [same,reflected_roof,reflected_roof] at eq
      exact pos.ne eq.symm
    have ends := fence.covers m le_rfl _ l.right _ r.right stop.1 stop.2.1 stop.2.2
    have neg := after_ _ lt
    rw [l.onEdge _ ⟨L.1.le.trans lt.le,ends.1⟩,r.onEdge _ ⟨R.1.le.trans lt.le,ends.2⟩,
      reflected_roof,reflected_roof] at neg
    exact pos.asymm neg
  refine ⟨_,.last safe (m.ready ab.1 cd.1) (.stop ?_),fun t at_ =>
    Contact.result m.first m.second m.top m.bottom m.opp height first second at_⟩
  cases bit east ⟨loc a,loc b,out c,out d⟩ none
  · have sign := second_above l.width r.width (m.signs.second _ r.right _ l.left _ l.right)
    exact Bool.eq_false_iff.mpr (mt sign.mp (after_ _ R.2).not_ge)
  have sign := first_above l.width r.width (m.signs.first _ l.right _ r.left _ r.right)
  exact Bool.eq_false_iff.mpr (mt sign.mp (after_ _ L.2).not_ge)

end DCH.Unified.Merger.PhysMergerFinal.Start.Inward
