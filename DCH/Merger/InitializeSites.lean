module

public import DCH.Merger.VerticalSite
import Mathlib.Tactic

/-! Splitting a shared outer-chain array at all internal selected or lost
equality boundaries. The output views partition the original vertices and
each reported vertical lies on the actual roof. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay.ColumnArray
open Set

variable {L : List Point}

/-- One split and interpolation share the rank search. -/
def align (s : ColumnArray L) (x : ℝ) : ColumnArray L × ColumnArray L × Point × ℕ :=
  let hit := s.keys.search x
  have bound : hit.1 ≤ s.keys.size := (s.keys.search_spec x).1 ▸ s.keys.rank_le x
  let l := s.keys.slice 0 hit.1 (by omega) bound
  let r := s.keys.slice hit.1 s.keys.size bound le_rfl
  (⟨l,s.points,s.points_eq,s.keys_eq⟩,⟨r,s.points,s.points_eq,s.keys_eq⟩,
    s.interpolate (s.keys.first+hit.1) x,hit.2+3)

theorem align_spec (s : ColumnArray L) (x : ℝ) :
    s.align x = (s.left x,s.right x,s.vertical x,(s.keys.search x).2+3) := rfl

def Contains (s : ColumnArray L) (i : ℕ) := s.keys.first ≤ i ∧ i < s.keys.past

theorem owns_cut (s : ColumnArray L) {x : ℝ} (valid : s.Valid x) (i : ℕ) (hi : i < L.length) :
    ((s.left x).Contains i ↔ s.Contains i ∧ L[i].1 ≤ x) ∧
    ((s.right x).Contains i ↔ s.Contains i ∧ x < L[i].1) := by
  have cut := s.before_after valid i hi
  have bounds := s.index_bounds x
  have ord := s.keys.ordered
  have inv : x < L[i].1 ↔ s.index x ≤ i := by simpa only [not_le,not_lt] using not_congr cut
  simp only [Contains,left,right,SplitArraySpec.split,SplitArraySpec.slice,SplitArraySpec.size,Nat.add_zero,
    cut,inv,index]
  unfold index at bounds
  omega

theorem vertical_x (s : ColumnArray L) (x : ℝ) : (s.vertical x).1 = x := by
  unfold vertical interpolate
  split <;> first | rfl | split <;> rfl

structure Plan (L : List Point) where
  cuts : List (ColumnArray L × Point)
  last : ColumnArray L
  work : ℕ

def splitSites (s : ColumnArray L) : List ℝ → Plan L
  | [] => ⟨[],s,0⟩
  | x::xs =>
    let (l,r,p,c) := s.align x
    let rest := r.splitSites xs
    ⟨(l,p)::rest.cuts,rest.last,c+rest.work⟩

/-- The split operations and at most two vertex accesses and one interpolation
per cut, with all retained subarrays' potentials accounted for. -/
theorem splitSites_cost (s : ColumnArray L) (xs : List ℝ) :
    let t := s.splitSites xs
    t.work + (t.cuts.map fun p => SplitArray.potential p.1.keys.size).sum + SplitArray.potential t.last.keys.size ≤
    SplitArray.potential s.keys.size + 11*xs.length := by
  induction xs generalizing s with
  | nil => simp [splitSites]
  | cons x xs ih =>
    have tailBound := ih (s.right x)
    have cut := splitArrayBound s.keys x
    change (s.keys.search x).2 + SplitArray.potential (s.left x).keys.size +
      SplitArray.potential (s.right x).keys.size ≤ _ at cut
    simp only [splitSites,align_spec,List.map_cons,List.sum_cons,List.length_cons] at ⊢
    dsimp only at tailBound ⊢
    omega

/-- The cut points and leftward pieces are in order. Each output is an exact
vertical alignment and owns precisely the still-unassigned keys through its
cut column. The final piece retains the remaining keys. -/
inductive Partition : ColumnArray L → List ℝ → List (ColumnArray L × Point) → ColumnArray L → Prop
  | done (s : ColumnArray L) : Partition s [] [] s
  | cut (s l r : ColumnArray L) (x : ℝ) (p : Point) (column : p.1 = x) (on : Graph (edges L) p)
      (owns : ∀ i (hi : i < L.length), (l.Contains i ↔ s.Contains i ∧ L[i].1 ≤ x) ∧
        (r.Contains i ↔ s.Contains i ∧ x < L[i].1))
      (rest : Partition r xs steps last) : Partition s (x::xs) ((l,p)::steps) last

theorem splitSites_correct (s : ColumnArray L) (sorted : L.Pairwise fun p q => p.1 < q.1) (xs : List ℝ)
    (ordered : xs.Pairwise (· ≤ ·)) (ok : ∀ x ∈ xs, s.Valid x ∧ Spans L x) :
    Partition s xs (s.splitSites xs).cuts (s.splitSites xs).last := by
  induction xs generalizing s with
  | nil => exact .done s
  | cons x xs ih =>
    obtain ⟨valid,span⟩ := ok x (by simp)
    obtain ⟨le,ord⟩ := List.pairwise_cons.mp ordered
    exact .cut s _ _ x _ (s.vertical_x x) (s.vertical_on sorted valid span) (s.owns_cut valid)
      (ih _ ord fun y hy =>
        let h := ok y (List.mem_cons_of_mem _ hy)
        ⟨s.valid_right valid h.1 (le y hy),h.2⟩)

end DCH.Merger.Overlay.ColumnArray
