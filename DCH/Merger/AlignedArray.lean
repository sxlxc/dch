module

public import DCH.Merger.PhaseBudget
import Mathlib.Tactic

/-! Maintain the two incident edge ranks with each recursive construction
site. Splitting a site executes a single rank search in its current slice.
The outer ranks of the two child edge cursors are inherited, including
when the cut is at a vertex or at the boundary of the slice. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set

variable {L : List Point}

namespace Range

private theorem cut_ext {i j n : ℕ} (ib : i ≤ n) (jb : j ≤ n) (cuts : ∀ k < n, (k < i ↔ k < j)) : i=j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact ((cuts i (lt.trans_le jb)).mpr lt).false.elim
  · exact eq
  · exact ((cuts j (gt.trans_le ib)).mp gt).false.elim

theorem first_eq {lo hi hi' : ℝ} (r : Range L lo hi) (s : Range L lo hi') : r.first=s.first :=
  cut_ext (r.bounds.1.trans r.bounds.2) (s.bounds.1.trans s.bounds.2) fun i h => (r.earlier i h).trans (s.earlier i h).symm

theorem past_eq {lo lo' hi : ℝ} (r : Range L lo hi) (s : Range L lo' hi) : r.past=s.past :=
  cut_ext r.bounds.2 s.bounds.2 fun i h => (r.beforeEnd i h).trans (s.beforeEnd i h).symm

theorem unique {lo hi : ℝ} (r s : Range L lo hi) : r=s := by
  have a := r.first_eq s
  have b := r.past_eq s
  cases r; cases s; congr

end Range

structure AlignedArray (L : List Point) (lo hi : ℝ) where
  store : ColumnArray L
  range : Range L lo hi
  width : lo ≤ hi
  valid : ∀ x ∈ Icc lo hi, store.Valid x

namespace AlignedArray
variable {lo hi : ℝ}

def init (s : ColumnArray L) (sort : L.Pairwise fun a b => a.1 < b.1) (lo hi : ℝ) (ord : lo ≤ hi)
    (valid : ∀ x ∈ Icc lo hi, s.Valid x) : AlignedArray L lo hi :=
  ⟨s,s.range sort lo hi ord (valid _ ⟨le_rfl,ord⟩) (valid _ ⟨ord,le_rfl⟩),ord,valid⟩

def cursor (s : AlignedArray L lo hi) (back : Bool) := EdgeCursor.ofRange s.store s.range back

theorem cursor_items (s : AlignedArray L lo hi) (sort : L.Pairwise fun a b => a.1 < b.1) (back : Bool) :
    (s.cursor back).items = if back then (sharpWindow L sort lo hi).middle.reverse else (sharpWindow L sort lo hi).middle := by
  rw [cursor,EdgeCursor.ofRange_items]
  simp only [sharpWindow,s.width,↓reduceDIte]
  rw [s.range.unique ((ColumnArray.build L sort).range sort lo hi s.width (ColumnArray.valid_build sort lo) (ColumnArray.valid_build sort hi))]

/-- Adjust an already computed rank for an exact cut at a vertex. -/
def firstAt (s : ColumnArray L) (j : ℕ) (x : ℝ) : ℕ :=
  if h : 0 < j ∧ j ≤ s.points.size then
    if (s.points[j-1]'(by omega)).1=x then j-2 else if j=s.points.size then j else j-1
  else 0

theorem firstAt_value (s : ColumnArray L) (x : ℝ) : firstAt s (s.index x) x=s.firstEdge x := by
  simp [firstAt,ColumnArray.firstEdge,s.points_eq]

structure Cut (L : List Point) (lo x hi : ℝ) where
  left : AlignedArray L lo x
  right : AlignedArray L x hi
  vertical : Point
  work : ℕ

def split (s : AlignedArray L lo hi) (sort : L.Pairwise fun a b => a.1 < b.1) (x : ℝ) (inSite : x ∈ Icc lo hi) : Cut L lo x hi := by
  let t := s.store.align x
  let j := t.1.keys.past
  let k := firstAt s.store j x
  have jval : j=s.store.index x := rfl
  have kval : k=s.store.firstEdge x := firstAt_value s.store x
  let lSpec := s.store.range sort lo x inSite.1 (s.valid _ ⟨le_rfl,s.width⟩) (s.valid _ inSite)
  let rSpec := s.store.range sort x hi inSite.2 (s.valid _ inSite) (s.valid _ ⟨s.width,le_rfl⟩)
  have first : s.range.first=lSpec.first := s.range.first_eq lSpec
  have past : s.range.past=rSpec.past := s.range.past_eq rSpec
  let left : Range L lo x := ⟨s.range.first,j,by rw [first]; exact lSpec.bounds,s.range.earlier,lSpec.beforeEnd⟩
  let right : Range L x hi := ⟨k,s.range.past,by rw [kval,past]; exact rSpec.bounds,
    fun i h => by rw [kval]; exact rSpec.earlier i h,s.range.beforeEnd⟩
  exact ⟨⟨t.1,left,inSite.1,fun y hy => s.store.valid_left (s.valid _ inSite) (s.valid _ ⟨hy.1,hy.2.trans inSite.2⟩) hy.2⟩,
    ⟨t.2.1,right,inSite.2,fun y hy => s.store.valid_right (s.valid _ inSite) (s.valid _ ⟨inSite.1.trans hy.1,hy.2⟩) hy.1⟩,
    t.2.2.1,t.2.2.2+2⟩

def credit (s : AlignedArray L lo hi) : ℕ := SplitArray.potential s.store.keys.size

theorem cut_cost (s : AlignedArray L lo hi) (sort : L.Pairwise fun a b => a.1 < b.1) {x : ℝ} (h : x ∈ Icc lo hi) :
    let c := s.split sort x h
    c.work+c.left.credit+c.right.credit ≤ s.credit+13 := by
  have bound := splitArrayBound s.store.keys x
  change (s.store.keys.search x).2 + SplitArray.potential (s.store.left x).keys.size +
    SplitArray.potential (s.store.right x).keys.size ≤ s.credit+8 at bound
  change (s.store.keys.search x).2+3+2+SplitArray.potential (s.store.left x).keys.size +
    SplitArray.potential (s.store.right x).keys.size ≤ s.credit+13
  omega

theorem cut_vertical (s : AlignedArray L lo hi) (sort : L.Pairwise fun a b => a.1 < b.1) {x : ℝ} (h : x ∈ Icc lo hi)
    (span : Spans L x) : (s.split sort x h).vertical.1=x ∧ Graph (edges L) (s.split sort x h).vertical :=
  ⟨s.store.vertical_x x,s.store.vertical_on sort (s.valid _ h) span⟩

end AlignedArray
end DCH.Merger.Overlay
