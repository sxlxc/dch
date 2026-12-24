module

public import DCH.Merger.IndexedWindow
import Mathlib.Tactic

/-! Constant-sized forward and backward cursors into the actual array of
outer vertices. Their list semantics are used only for correctness proofs;
reading an edge and advancing the cursor use indexed point access. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay

variable {L : List Point}

structure EdgeCursor (L : List Point) where
  store : ColumnArray L
  first : ℕ
  past : ℕ
  ordered : first ≤ past
  bounded : past ≤ L.length
  backward : Bool

namespace EdgeCursor

def size (s : EdgeCursor L) := s.past-s.first

def position (s : EdgeCursor L) (k : ℕ) := if s.backward then s.past-1-k else s.first+k

theorem position_lt (s : EdgeCursor L) {k : ℕ} (h : k < s.size) : s.position k < L.length := by
  have := s.bounded
  unfold size at h
  unfold position
  split <;> omega

/-- Ghost description of the remaining edges, in scan order. -/
def items (s : EdgeCursor L) : List Edge :=
  List.ofFn fun k : Fin s.size => edgeAt L (s.position k) (s.position_lt k.isLt)

@[simp] theorem length_items (s : EdgeCursor L) : s.items.length = s.size := by simp [items]

theorem atIndex (s : EdgeCursor L) (i : ℕ) (h : i < s.size) :
    s.items[i]'(by simpa using h) = edgeAt L (s.position i) (s.position_lt h) := by simp [items]

def advance (s : EdgeCursor L) (h : 0 < s.size) : EdgeCursor L :=
  if s.backward then
    {s with
      past := s.past-1
      ordered := by unfold size at h; omega
      bounded := by have := s.bounded; omega}
  else {s with first := s.first+1,ordered := by unfold size at h; omega}

theorem step_size (s : EdgeCursor L) (h : 0<s.size) : (s.advance h).size+1 = s.size := by
  unfold advance size at *; split <;> simp only <;> omega

def head (s : EdgeCursor L) (h : 0<s.size) : Edge :=
  let i := s.position 0
  let bound := s.position_lt h
  ⟨s.store.point i bound,s.store.point (min (i+1) (s.store.points.size-1)) (by rw [s.store.points_eq]; simp; omega)⟩

theorem head_eq (s : EdgeCursor L) (h : 0<s.size) : s.head h = edgeAt L (s.position 0) (s.position_lt h) := by
  simp [head,edgeAt,s.store.points_eq]

theorem uncons (s : EdgeCursor L) (h : 0<s.size) : s.items = s.head h :: (s.advance h).items := by
  apply List.ext_getElem
  · simp only [length_items,List.length_cons,s.step_size h]
  · intro i hi hj
    cases i with
    | zero => simp only [List.getElem_cons_zero,s.head_eq h,s.atIndex 0 h]
    | succ i =>
      have ht : i < (s.advance h).size := by simpa using hj
      rw [List.getElem_cons_succ,s.atIndex _ (by simpa using hi),(s.advance h).atIndex i ht]
      have pos : s.position (i+1) = (s.advance h).position i := by
        unfold advance position
        split <;> rename_i back <;> simp_all <;> omega
      simp only [pos]

/-- The two ranks determining a sharp window are shared by its forward
and backward descriptors. -/
def ofRange (s : ColumnArray L) {lo hi : ℝ} (r : Range L lo hi) (backward : Bool) : EdgeCursor L :=
  ⟨s,r.first,r.past,r.bounds.1,r.bounds.2,backward⟩

theorem ofRange_items (s : ColumnArray L) {lo hi : ℝ} (r : Range L lo hi) (b : Bool) :
    (ofRange s r b).items = if b then r.view.middle.reverse else r.view.middle := by
  have bounds := r.bounds
  have n : r.view.middle.length = r.past-r.first := by
    change (((edges L).drop r.first).take (r.past-r.first)).length = _
    simp; omega
  have viewAt (i : ℕ) (h : i < r.past-r.first) :
      r.view.middle[i]'(n ▸ h) = edgeAt L (r.first+i) (by omega) := by
    have ht : i < (((edges L).drop r.first).take (r.past-r.first)).length := by change i < r.view.middle.length; simpa only [n] using h
    exact (List.getElem_take (h := ht)).trans (List.getElem_drop.trans (edges_get L _ (by omega)))
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte]
  all_goals apply List.ext_getElem
  · simp [n,ofRange,size]
  · intro i h₁ h₂
    have h : i < (ofRange s r false).size := by simpa using h₁
    rw [atIndex _ _ h,viewAt i h]
    rfl
  · simp [n,ofRange,size]
  · intro i h₁ h₂
    have h : i < (ofRange s r true).size := by simpa using h₁
    have hi : i < r.past-r.first := h
    rw [atIndex _ _ h,List.getElem_reverse,viewAt _ (by omega)]
    simp only [position,ofRange,n,↓reduceIte]
    congr 1; omega

end EdgeCursor
end DCH.Merger.Overlay
