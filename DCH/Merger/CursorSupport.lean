module

public import DCH.Merger.CursorScans
import Mathlib.Tactic

/-! A successful inversion scan leaves both cursors on the supporting
edges. Reading these two descriptors costs a constant, including when
the scan started at the right boundary. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set

variable {L M : List Point} {q : Point} {lo hi : ℝ} {back : Bool}

theorem EdgeCursor.head_mem (s : EdgeCursor L) (h : 0<s.size) : s.head h∈edges L := by
  rw [s.head_eq h,←edges_get]
  exact List.getElem_mem _

theorem pairHit_on {a b : Edge} (va : a.Valid) (vb : b.Valid)
    (hit : pairHit back a b lo hi=some q) : a.On q ∧ b.On q := by
  cases back with
  | false =>
    have h := firstOnPair_spec a b lo hi
    change firstOnPair a b lo hi=some q at hit
    rw [hit] at h
    exact h.1.2
  | true =>
    have h := firstOnPair_spec a.flip b.flip (-hi) (-lo)
    change (firstOnPair a.flip b.flip (-hi) (-lo)).map flipX=some q at hit
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hit
    rw [hp] at h
    rw [←Edge.on_flip va,←Edge.on_flip vb,flipX_twice]
    exact h.1.2

def ArrayScan.Stopped (r : ArrayScan L M) (back : Bool) (lo hi : ℝ) (q : Point) : Prop :=
  ∃ (ha : 0<r.left.size) (hb : 0<r.right.size),
    pairHit back (r.left.head ha) (r.right.head hb) lo hi=some q

theorem scanArrays_stopped (a : EdgeCursor L) (b : EdgeCursor M)
    (hit : (scanArrays back lo hi a b).hit=some q) :
    (scanArrays back lo hi a b).Stopped back lo hi q := by
  revert hit
  rw [scanArrays]
  split
  next ha =>
    split
    next hb =>
      intro hit
      cases h : pairHit back (a.head ha) (b.head hb) lo hi with
      | some p =>
        simp only [h,Option.some.injEq] at hit
        subst p
        simp only [h]
        exact ⟨ha,hb,h⟩
      | none =>
        simp only [h] at hit ⊢
        cases stop : stopAt back (a.head ha) (b.head hb) lo hi
        · simp only [stop,Bool.false_eq_true,↓reduceIte] at hit ⊢
          cases move : moveFirst back (a.head ha) (b.head hb)
          · simp only [move,Bool.false_eq_true,↓reduceIte] at hit ⊢
            exact scanArrays_stopped a (b.advance hb) hit
          · simp only [move,↓reduceIte] at hit ⊢
            exact scanArrays_stopped (a.advance ha) b hit
        · simp [stop] at hit
    next => simp
  next => simp
termination_by a.size+b.size
decreasing_by all_goals first | have := a.step_size (by assumption); omega | have := b.step_size (by assumption); omega

theorem scanArrays_support (a : EdgeCursor L) (b : EdgeCursor M)
    (sa : L.Pairwise (fun x y => x.1<y.1)) (sb : M.Pairwise (fun x y => x.1<y.1))
    (hit : (scanArrays back lo hi a b).hit=some q) :
    let r := scanArrays back lo hi a b
    ∃ (ha : 0<r.left.size) (hb : 0<r.right.size),
      (r.left.head ha).On q ∧ (r.right.head hb).On q := by
  obtain ⟨ha,hb,found⟩ := scanArrays_stopped a b hit
  exact ⟨ha,hb,pairHit_on ((edges_ordered sa).1 _ (EdgeCursor.head_mem _ ha))
    ((edges_ordered sb).1 _ (EdgeCursor.head_mem _ hb)) found⟩

end DCH.Merger.Overlay
