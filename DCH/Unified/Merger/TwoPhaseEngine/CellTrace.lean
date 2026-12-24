module
public import DCH.Unified.Merger.TwoPhaseEngine.BranchChildren
public import DCH.Merger.PayloadCertificate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open DCH.Merger OracleArray Overlay Set
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
local notation "End" => SiteEnd S T H
local notation "Cert" => PointCertificate S T H
local notation "Ev" => PhaseEvent S T H


/-- A depth-first refinement with an in-order log of actual split decisions.
The saved coloring on a pause is fully covered. Split indices are local to
the current slice, including after a reversal removes overlapping entries. -/
inductive CellTrace (W : EdgeWindows S U) :
    End → End → PayloadState S → List (StoredBand S T H) → List Ev → Prop
  | zero (eq : p.point.1 = q.point.1) : CellTrace W p q s [] []
  | pause (f : PayloadQuery s p q) (later : OracleArray.State f.colors)
      (covered : ∀ i, ¬f.colors.Uncolored i) (ord : p.Ordered q)
      (rows : SliceRows p.point q.point s.rows) :
      CellTrace W p q s [.normal p q ⟨s.rows,f.colors,later⟩] []
  | select (f : PayloadQuery s p q) {i : ℕ} (free : f.colors.Uncolored (i+1))
      (c : Cert) (origin : c.origin = (s.rows.get i free.real.2).p)
      (lo : p.Ordered (.selected c)) (hi : (SiteEnd.selected c).Ordered q)
      (left : CellTrace W p (.selected c) (.fresh (s.rows.left (i+1) free.real.2)) F L)
      (right : CellTrace W (.selected c) q (.fresh (s.rows.right (i+1) free.real.2)) G R) :
      CellTrace W p q s (F ++ G)
        (L ++ .selected p.point.1 q.point.1 (s.rows.get i free.real.2) c :: R)
  | invert (f : PayloadQuery s p q) {i : ℕ} (free : f.colors.Uncolored (i+1))
      (e g : EdgeEquality S T H)
      (hit : Discovered W p.point.1 (s.rows.get i free.real.2).p.1 q.point.1 e g)
      (left : CellTrace W p (.equality e)
        (.fresh (trimSlice .high e.point.1 (s.rows.left (i+1) free.real.2)).1) F L)
      (right : CellTrace W (.equality g) q
        (.fresh (trimSlice .low g.point.1 (s.rows.right (i+1) free.real.2)).1) G R) :
      CellTrace W p q s (F ++ .inverted e g :: G)
        (L ++ .inverted p.point.1 q.point.1 (s.rows.get i free.real.2) e g :: R)

variable {p q a b : SiteEnd S T H} {s : PayloadState S} {f : PayloadQuery s p q}
  {i k : ℕ} {xs ys : Slice (SiteInput S)} {F G mid : List (StoredBand S T H)} {L R : List (PhaseEvent S T H)}

theorem Refine.Children.trace (free : f.colors.Uncolored (i+1))
    (kids : Refine.Children W p q (s.rows.get i free.real.2)
      (s.rows.left (i+1) free.real.2) (s.rows.right (i+1) free.real.2) a b xs ys mid k)
    (left : CellTrace W p a (.fresh xs) F L) (right : CellTrace W b q (.fresh ys) G R) :
    ∃ event : Ev, event.pivot = s.rows.get i free.real.2 ∧
      CellTrace W p q s (F ++ mid ++ G) (L ++ event :: R) := by
  cases kids with
  | selected c origin lo hi =>
    rw [List.append_nil]
    exact ⟨_,rfl,.select f free c origin lo hi left right⟩
  | inverted e g hit =>
    rw [List.append_assoc,List.singleton_append]
    exact ⟨_,rfl,.invert f free e g hit left right⟩

theorem CellTrace.paused (stop : PayloadPause f) (ord : p.Ordered q)
    (rows : SliceRows p.point q.point s.rows) :
    CellTrace W p q s [.normal p q stop.saved] [] :=
  .pause f stop.later stop.covered ord rows

end DCH.Unified.Merger.TwoPhaseEngine
