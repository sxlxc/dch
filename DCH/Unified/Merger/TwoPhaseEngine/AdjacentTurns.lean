module
public import DCH.Unified.Merger.TwoPhaseEngine.SlabGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Second
open Set ArchiveWindow
variable {S T U : Finset Point} {H : Finset Shortcut} {l r : ℝ}
local notation "B" => SiteBand S T H

theorem Geometry.turn (g : Geometry S T U H l r) (a b : B) (wa : Whole a) (wb : Whole b)
    (sa : a.Sound U) (sb : b.Sound U) (left : l ≤ a.lo) (right : b.hi ≤ r)
    (one : a.lo < a.hi) (two : b.lo < b.hi) (eq : a.hi = b.lo) :
    (!isForward b) = nextFeed a := by
  cases a with
  | ordinary z =>
    cases z with
    | inverted => cases wa
    | normal p q =>
      cases b with
      | ordinary z =>
        cases z with
        | inverted => cases wb
        | normal u v =>
          cases q with
          | selected => rfl
          | equality e =>
            change e.point.1 = u.point.1 at eq
            have below := sb.2
            rw [←eq] at below
            exact (g.normal_joint e left right one (eq.trans_lt two) sa.2 below).elim
      | reversed u v =>
        cases u with
        | cut => cases wb
        | equality e =>
          cases q with
          | selected c => exact (e.no_vertex c.rays.vertex eq).elim
          | equality => rfl
  | reversed p q =>
    cases p with
    | cut => cases wa
    | equality f =>
    cases q with
    | cut => cases wa
    | equality e =>
    cases b with
    | ordinary z =>
      cases z with
      | inverted => cases wb
      | normal => rfl
    | reversed u v =>
      cases u with
      | cut => cases wb
      | equality y =>
      cases v with
      | cut => cases wb
      | equality z =>
        change e.point.1 = y.point.1 at eq
        have above := sb.2.2
        simp only [ReverseEnd.column,←eq] at above
        exact (g.reverse_joint e left right one (eq.trans_lt two) sa.2.2 above).elim

end Second

end DCH.Unified.Merger.TwoPhaseEngine
