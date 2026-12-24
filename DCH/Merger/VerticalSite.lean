module

public import DCH.SplitArray
public import DCH.Merger.Boundary
import Mathlib.Tactic

/-! Vertical alignment of construction-site boundaries (§8.4). The split
arrays share their backing arrays of keys and points. The two array accesses
on either side of the computed rank interpolate the actual roof at the
alignment, including an exact vertex or an extreme column. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set

private theorem indexed_edge (L : List Point) (i : ℕ) (hi : i+1 < L.length) :
    (⟨L[i],L[i+1]⟩ : Edge) ∈ edges L := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    cases L with
    | nil => simp at hi
    | cons b L =>
      cases i with
      | zero => simp [edges]
      | succ i => exact List.mem_cons_of_mem _ (ih i (by simpa using hi))

private theorem vertex_graph {L : List Point} (sorted : L.Pairwise fun p q => p.1 < q.1)
    {v : Point} (hv : v ∈ L) : Graph (edges L) v := by
  induction L using edges.induct with
  | case1 => simp at hv
  | case2 a =>
    obtain rfl := List.mem_singleton.mp hv
    exact ⟨⟨v,v⟩,by simp [edges],by simp [Edge.On,edgeHeight]⟩
  | case3 a b L ih =>
    rcases List.mem_cons.mp hv with rfl|h
    · exact ⟨⟨v,b⟩,by simp [edges],by simp [Edge.On,edgeHeight,((List.pairwise_cons.mp sorted).1 b (by simp)).le]⟩
    · obtain ⟨e,he,on⟩ := ih (List.pairwise_cons.mp sorted).2 h
      exact ⟨e,List.mem_cons_of_mem _ he,on⟩

/-- A view of the supplied outer chain. Any previously split-off prefix is
still available by index, as is its first edge incidence into this view. -/
structure ColumnArray (L : List Point) where
  keys : SplitArraySpec ℝ
  points : Array Point
  points_eq : points = L.toArray
  keys_eq : keys.data = (L.map Prod.fst).toArray

namespace ColumnArray

variable {L : List Point}

def build (L : List Point) (sorted : L.Pairwise fun p q => p.1 < q.1) : ColumnArray L :=
  ⟨.build (L.map Prod.fst) (List.pairwise_map.mpr sorted),L.toArray,rfl,rfl⟩

def point (s : ColumnArray L) (i : ℕ) (hi : i < L.length) : Point :=
  s.points[i]'(by simpa [s.points_eq] using hi)

@[simp] theorem point_eq (s : ColumnArray L) (i hi) : s.point i hi = L[i] := by simp [point,s.points_eq]

theorem key_eq (s : ColumnArray L) (i : ℕ) (hi : i < s.keys.data.size) :
    s.keys.data[i] = (L[i]'(by simpa [s.keys_eq] using hi)).1 := by simp [s.keys_eq]

/-- The absolute index at which this vertical line splits the full outer
chain, computed using only the current view's search. -/
def index (s : ColumnArray L) (x : ℝ) := s.keys.first + (s.keys.search x).1

def left (s : ColumnArray L) (x : ℝ) : ColumnArray L :=
  ⟨(s.keys.split x).1,s.points,s.points_eq,s.keys_eq⟩

def right (s : ColumnArray L) (x : ℝ) : ColumnArray L :=
  ⟨(s.keys.split x).2.1,s.points,s.points_eq,s.keys_eq⟩

/-- Discarded columns are on their proper side of the query. -/
def Valid (s : ColumnArray L) (x : ℝ) : Prop :=
  (∀ i (hi : i < L.length), i < s.keys.first → L[i].1 ≤ x) ∧
  (∀ i (hi : i < L.length), s.keys.past ≤ i → x < L[i].1)

theorem valid_build (sorted : L.Pairwise fun p q => p.1 < q.1) (x : ℝ) : (build L sorted).Valid x := by
  simp [Valid,build,SplitArraySpec.build]
  intros
  omega

theorem index_bounds (s : ColumnArray L) (x : ℝ) : s.keys.first ≤ s.index x ∧ s.index x ≤ s.keys.past := by
  have h := s.keys.rank_le x
  have ho := s.keys.ordered
  simp only [index,(s.keys.search_spec x).1,SplitArraySpec.size] at h ⊢
  omega

theorem before_after (s : ColumnArray L) {x : ℝ} (valid : s.Valid x)
    (i : ℕ) (hi : i < L.length) : L[i].1 ≤ x ↔ i < s.index x := by
  have ab := s.index_bounds x
  by_cases lo : i < s.keys.first
  · exact ⟨fun _ => lo.trans_le ab.1,fun _ => valid.1 i hi lo⟩
  by_cases past : s.keys.past ≤ i
  · exact ⟨fun h => ((valid.2 i hi past).not_ge h).elim,fun h => (h.not_ge (ab.2.trans past)).elim⟩
  have indexSize : i - s.keys.first < s.keys.size := by unfold SplitArraySpec.size; omega
  have bound : i < s.keys.data.size := by rw [s.keys_eq]; simpa using hi
  have hit := s.keys.key_spec x (i-s.keys.first+1)
  simp only [SplitArraySpec.key,Nat.add_one_ne_zero,ite_false,Nat.add_one_sub_one,indexSize,↓reduceDIte,SplitArraySpec.get] at hit
  have add : s.keys.first + (i-s.keys.first) = i := by omega
  simp only [add,s.key_eq i bound,decide_eq_true_eq] at hit
  rw [hit,index,(s.keys.search_spec x).1]
  omega

theorem valid_left (s : ColumnArray L) {x y : ℝ} (valid : s.Valid x) (previous : s.Valid y) (le : y ≤ x) :
    (s.left x).Valid y := by
  constructor
  · simpa [left,SplitArraySpec.split,SplitArraySpec.slice] using previous.1
  · intro i hi outside
    change s.index x ≤ i at outside
    exact le.trans_lt (lt_of_not_ge (fun h => outside.not_gt ((s.before_after valid i hi).mp h)))

theorem valid_right (s : ColumnArray L) {x y : ℝ} (valid : s.Valid x) (previous : s.Valid y) (le : x ≤ y) :
    (s.right x).Valid y := by
  constructor
  · intro i hi outside
    exact ((s.before_after valid i hi).mpr outside).trans le
  · have endeq : (s.right x).keys.past = s.keys.past := by
      change s.keys.first + (s.keys.past-s.keys.first) = _
      have := s.keys.ordered
      omega
    simpa only [endeq] using previous.2

/-- Two adjacent backing-array vertices suffice to read the roof. Exact hits
on the last vertex require only one access. The other guard also covers
queries outside the span, where no alignment is requested. -/
def interpolate (s : ColumnArray L) (j : ℕ) (x : ℝ) : Point :=
  if h : 0 < j ∧ j ≤ L.length then
    let a := s.point (j-1) (by omega)
    if hn : j < L.length then
      (x,edgeHeight a (s.point j hn) x)
    else (x,a.2)
  else (x,0)

def vertical (s : ColumnArray L) (x : ℝ) : Point := s.interpolate (s.index x) x

theorem vertical_on (s : ColumnArray L) (sorted : L.Pairwise fun p q => p.1 < q.1) {x : ℝ}
    (valid : s.Valid x) (span : Spans L x) : Graph (edges L) (s.vertical x) := by
  let j := s.index x
  have hn : j ≤ L.length := by
    have h := (s.index_bounds x).2.trans s.keys.bounded
    simpa [j,s.keys_eq] using h
  obtain ⟨⟨a,ha,below⟩,⟨b,hb,above⟩⟩ := span
  obtain ⟨ia,hia,rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨ib,hib,rfl⟩ := List.mem_iff_getElem.mp hb
  have pos : 0 < j := lt_of_le_of_lt (Nat.zero_le ia) ((s.before_after valid ia hia).mp below)
  have prev : j-1 < L.length := by omega
  have hl := (s.before_after valid (j-1) prev).mpr (by change j-1<j; omega)
  simp only [vertical,interpolate,show s.index x = j from rfl,pos,hn,and_self,↓reduceDIte,point_eq]
  split
  next next =>
    have hr := lt_of_not_ge fun h => (lt_irrefl j) ((s.before_after valid j next).mp h)
    have edge := indexed_edge L (j-1) (by omega)
    simp only [show j-1+1=j by omega] at edge
    exact ⟨_,edge,⟨⟨hl,hr.le⟩,rfl⟩⟩
  next last =>
    have ib_le : ib ≤ j-1 := by omega
    have hle : L[ib].1 ≤ L[j-1].1 := by
      rcases ib_le.lt_or_eq with lt|eq
      · exact (List.pairwise_iff_getElem.mp sorted _ _ hib prev lt).le
      · simp [eq]
    have hx := hl.antisymm (above.trans hle)
    have eq : (x,L[j-1].2) = L[j-1] := Prod.ext hx.symm rfl
    rw [eq]
    exact vertex_graph sorted (List.getElem_mem prev)

end ColumnArray
end DCH.Merger.Overlay
