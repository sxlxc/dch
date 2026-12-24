module

public import DCH.Merger.PhaseCharges
import Mathlib.Tactic

/-! Finite-edge scan windows from the adjacent array ranks at their two
boundaries. Their mathematical lists are slices of the global edge list.
Only edges meeting the closed horizontal interval appear in the slice. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set

/-- The edge stored at vertex index `i`; the last vertex has the usual
singleton sentinel edge. -/
def edgeAt (L : List Point) (i : ℕ) (h : i < L.length) : Edge :=
  ⟨L[i],L[min (i+1) (L.length-1)]'(by omega)⟩

theorem edges_get (L : List Point) (i : ℕ) (h : i < L.length) :
    (edges L)[i]'(by simpa using h) = edgeAt L i h := by
  induction L using edges.induct generalizing i with
  | case1 => simp at h
  | case2 a =>
    have eq : i=0 := by simp_all
    subst i; rfl
  | case3 a b tail ih =>
    cases i with
    | zero => simp [edges,edgeAt]
    | succ i =>
      have bound : i < (b::tail).length := by simpa using h
      have eq : min (i+1+1) ((a::b::tail).length-1) = min (i+1) ((b::tail).length-1)+1 := by simp
      simpa only [edges,List.getElem_cons_succ,edgeAt,eq] using ih i bound

structure Range (L : List Point) (lo hi : ℝ) where
  first : ℕ
  past : ℕ
  bounds : first ≤ past ∧ past ≤ L.length
  earlier : ∀ i (hi' : i < L.length), i < first ↔ (edgeAt L i hi').r.1 < lo
  beforeEnd : ∀ i (hi' : i < L.length), i < past ↔ (edgeAt L i hi').l.1 ≤ hi

namespace Range
variable {L : List Point} {lo hi : ℝ}

def view (s : Range L lo hi) : Window (edges L) lo hi where
  before := (edges L).take s.first
  middle := ((edges L).drop s.first).take (s.past-s.first)
  after := (edges L).drop s.past
  split := by
    have cut := List.take_append_drop (s.past-s.first) ((edges L).drop s.first)
    simp only [List.drop_drop,Nat.add_sub_of_le s.bounds.1] at cut
    rw [List.append_assoc,cut,List.take_append_drop]
  left e h := by
    obtain ⟨i,idx,eq⟩ := List.mem_take_iff_getElem.mp h
    have bound := idx.trans_le (Nat.min_le_right ..)
    simp only [edges_length] at bound
    exact eq ▸ edges_get L i bound ▸ (s.earlier i bound).mp (idx.trans_le (Nat.min_le_left ..))
  right e h := by
    obtain ⟨j,idx,eq⟩ := List.mem_drop_iff_getElem.mp h
    have bound : s.past+j < L.length := by simpa [Nat.add_comm] using idx
    have past := mt (s.beforeEnd (s.past+j) bound).mpr (by omega)
    exact eq ▸ edges_get L _ bound ▸ lt_of_not_ge past

theorem tight (s : Range L lo hi) {e : Edge} (inside : e ∈ s.view.middle) :
    lo ≤ e.r.1 ∧ e.l.1 ≤ hi := by
  obtain ⟨i,idx,eq⟩ := List.mem_take_iff_getElem.mp inside
  have short := idx.trans_le (Nat.min_le_left ..)
  have n := idx.trans_le (Nat.min_le_right ..)
  change i < ((edges L).drop s.first).length at n
  simp only [List.length_drop,edges_length] at n
  have bounds := s.bounds
  have h : s.first+i < L.length := by omega
  have a := mt (s.earlier _ h).mpr (by omega)
  have b := (s.beforeEnd _ h).mp (by change i < s.past-s.first at short; omega)
  rw [←eq,List.getElem_drop,edges_get L _ h]
  exact ⟨le_of_not_gt a,b⟩

end Range
namespace ColumnArray
variable {L : List Point}

/-- Locate the first edge whose right endpoint has reached the cut. This
corrects the single endpoint case in the `≤` rank at a vertex. -/
def firstEdge (s : ColumnArray L) (x : ℝ) : ℕ :=
  let j := s.index x
  if h : 0 < j ∧ j ≤ L.length then
    if (s.point (j-1) (by omega)).1 = x then j-2 else if j = L.length then j else j-1
  else 0

theorem firstEdge_spec (s : ColumnArray L) (x : ℝ) (valid : s.Valid x) (sorted : L.Pairwise fun p q => p.1 < q.1)
    (i : ℕ) (h : i < L.length) : i < s.firstEdge x ↔ (edgeAt L i h).r.1 < x := by
  let j := s.index x
  have bound : j ≤ L.length := by
    have h := (s.index_bounds x).2.trans s.keys.bounded
    simpa [j,s.keys_eq] using h
  let k := min (i+1) (L.length-1)
  have hk : k < L.length := by dsimp [k]; omega
  have sign : L[k].1 ≤ x ↔ k < j := s.before_after valid k hk
  change i < s.firstEdge x ↔ L[k].1 < x
  by_cases pos : 0<j
  · have hj : j-1<L.length := by omega
    have incl := (s.before_after valid (j-1) hj).mpr (by change j-1<j; omega)
    simp only [firstEdge,show s.index x = j from rfl,pos,bound,and_self,↓reduceDIte,point_eq]
    by_cases exactX : L[j-1].1 = x
    · simp only [exactX,↓reduceIte]
      rw [←exactX]
      have rule : L[k].1 < L[j-1].1 ↔ k < j-1 := by
        refine ⟨?_,fun lt => sorted.rel_getElem_of_lt hk hj lt⟩
        intro lt
        by_contra! away
        rcases away.eq_or_lt with eq|gt
        · exact lt.ne (by simp [eq])
        · exact lt.asymm (sorted.rel_getElem_of_lt hj hk gt)
      rw [rule]; dsimp [k]; omega
    · simp only [exactX,↓reduceIte]
      have strict : L[k].1 < x ↔ k < j := by
        refine ⟨fun h => sign.mp h.le,?_⟩
        intro less
        have self : L[j-1].1 < x := lt_of_le_of_ne incl exactX
        rcases (show k ≤ j-1 by omega).eq_or_lt with eq|lt
        · simpa only [eq] using self
        · exact (sorted.rel_getElem_of_lt hk hj lt).trans self
      rw [strict]; dsimp [k]; split <;> omega
  · have ne : ¬L[k].1 < x := fun lt => by have := sign.mp lt.le; omega
    simp [firstEdge,show s.index x=j from rfl,pos,ne]

def range (s : ColumnArray L) (sorted : L.Pairwise fun p q => p.1 < q.1) (lo hi : ℝ) (ord : lo ≤ hi)
    (l : s.Valid lo) (r : s.Valid hi) : Range L lo hi where
  first := s.firstEdge lo
  past := s.index hi
  bounds := by
    have n : s.index hi ≤ L.length := by
      have := (s.index_bounds hi).2.trans s.keys.bounded
      simpa [s.keys_eq] using this
    refine ⟨?_,n⟩
    by_contra! bad
    have upper : s.firstEdge lo ≤ L.length := by dsimp only [firstEdge]; split_ifs <;> omega
    have earlier :=  (s.firstEdge_spec lo l sorted (s.index hi) (by omega)).mp bad
    have last := mt (s.before_after r (s.index hi) (by omega)).mp (lt_irrefl _)
    have left : L[s.index hi].1 ≤ (edgeAt L (s.index hi) (by omega)).r.1 := by
      have v := (edges_ordered sorted).1 _ (List.getElem_mem (l := edges L) (n := s.index hi) (by simp; omega))
      rw [edges_get L _ (by omega)] at v
      rcases v with lt|eq
      · exact lt.le
      · exact (congrArg Prod.fst eq).le
    exact last ((left.trans earlier.le).trans ord)
  earlier := s.firstEdge_spec lo l sorted
  beforeEnd i hi' := (s.before_after r i hi').symm

end ColumnArray
end DCH.Merger.Overlay
