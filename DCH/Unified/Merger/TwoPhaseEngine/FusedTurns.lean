module
public import DCH.Unified.Merger.TwoPhaseEngine.AdjacentTurns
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

private theorem head_tile {a : B} {bs : List B} (tile : SiteBand.Tiling U l r (a::bs)) :
    l = a.lo ∧ a.Sound U ∧ a.lo < a.hi ∧ SiteBand.Tiling U a.hi r bs := by
  cases tile
  exact ⟨rfl,by assumption,by assumption,by assumption⟩

private theorem scan {u : ℝ} {bs : List B} (g : Geometry S T U H l r)
    (tile : SiteBand.Tiling U u r bs) (le : l ≤ u)
    (ends : ∀ b ∈ bs, (b.leftCut = true → b.lo = l) ∧ (b.rightCut = true → b.hi = r))
    (whole : ∀ b ∈ bs.filter (fun b => !b.fringe), Whole b) :
    Turns (bs.filter fun b => !b.fringe) := by
  induction bs generalizing u with
  | nil => exact True.intro
  | cons a bs ih =>
    obtain ⟨rfl,sa,one,rest⟩ := head_tile tile
    have tail : ∀ b ∈ bs.filter (fun b => !b.fringe), Whole b := by
      intro b hb
      obtain ⟨m,f⟩ := List.mem_filter.mp hb
      exact whole _ (List.mem_filter.mpr ⟨.tail _ m,f⟩)
    have later := ih rest (le.trans one.le) (fun _ m => ends _ (.tail _ m)) tail
    rw [List.filter_cons] at whole ⊢
    split
    · rename_i kept
      rw [ite_eq_left kept] at whole
      refine ⟨?_,later⟩
      cases bs with
      | nil => rfl
      | cons b bs =>
        obtain ⟨eq,sb,two,more⟩ := head_tile rest
        rw [List.filter_cons] at tail ⊢
        split
        · rename_i next
          rw [ite_eq_left next] at tail
          exact g.turn a b (whole _ List.mem_cons_self) (tail _ List.mem_cons_self)
            sa sb le more.span one two eq
        rename_i fringe
        have mark := ends b (by simp)
        have left : b.leftCut = false := by
          cases e : b.leftCut with
          | false => rfl
          | true => exact ((le.trans_lt one).ne (eq.trans (mark.1 e)).symm).elim
        have right : b.rightCut = true := by simpa [SiteBand.fringe,left] using fringe
        have nil : bs = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro c m
          obtain ⟨_,lo,mid,hi⟩ := more.restrictions _ m
          exact (lo.trans_lt mid).not_ge (hi.trans_eq (mark.2 right).symm)
        rw [nil];rfl
    exact later

theorem Geometry.turns {raw : List B} (g : Geometry S T U H l r)
    (tile : SiteBand.Tiling U l r raw) : Turns (interiorBands raw) := by
  have fused := SiteBand.fuse_correct tile g.roofSite
  exact scan g fused.tiling le_rfl fused.ends (interior_whole raw)

theorem Geometry.crossings {raw : List B} (g : Geometry S T U H l r)
    (tile : SiteBand.Tiling U l r raw) (width : l < r) {p : Point} (m : p.1 ∈ Icc l r) :
    (∃ e ∈ (SiteBand.fuse raw).flatMap SiteBand.handles, e.point = p) ↔
      p ∈ upperHull S ∧ p ∈ upperHull T :=
  (SiteBand.fuse_correct tile g.roofSite).tiling.exact_equalities g.roofSite width g.cuts g.gp g.dis g.spans m

end Second

end DCH.Unified.Merger.TwoPhaseEngine
