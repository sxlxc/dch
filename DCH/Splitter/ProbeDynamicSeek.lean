module

public import DCH.Splitter.ProbeDynamicCenter
import Mathlib.Tactic

/-! Recover the cut rank from the returned pointer by walking the two exposed boundary links. The short bracket takes at most the fresh length plus two steps. The wide bracket has a nearby global end by the recorded search path. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

variable {t : Tape α} {row : ℕ → α} {n a b i : ℕ}

inductive Seek (t : Tape α) (p : α) : α → α → ℕ → ℕ → ℕ → ℕ → Prop
  | left {q j u} : Seek t p p q j u j 1
  | right {q j u} (ne : q≠p) : Seek t p q p j u u 1
  | move {x y j u i fee} (l : x≠p) (r : y≠p)
      (tail : Seek t p (t.next x) (t.prev y) (j+1) (u-1) i fee) :
      Seek t p x y j u i (fee+1)

def Unique (row : ℕ → α) (n : ℕ) := ∀j k,j≤n+1 → k≤n+1 → row j=row k → j=k

theorem seek (ok : t.Maps n row) (unique : Unique row n) (l r : ℕ)
    (left : l ≤ i) (right : i≤r) (end_ : r≤n+1) :
    ∃fee,Seek t (row i) (row l) (row r) l r i fee ∧ fee≤min (i-l) (r-i)+1 := by
  by_cases le : l=i
  · subst l
    exact ⟨_,.left,by omega⟩
  have ne : row l≠row i := fun eq => le (unique l i (by omega) (by omega) eq)
  by_cases re : r=i
  · subst r
    exact ⟨_,.right ne,by omega⟩
  have neq : row r≠row i := fun eq => re (unique r i end_ (by omega) eq)
  obtain ⟨fee,go,cost⟩ := seek ok unique (l+1) (r-1) (by omega) (by omega) (by omega)
  refine ⟨_,.move (fee:=fee) ne neq ?_,by omega⟩
  have back := (ok (r-1) (by omega)).2
  rw [show r-1+1=r by omega] at back
  rw [(ok l (by omega)).1,back]
  exact go
termination_by r-l
decreasing_by omega

def Rank (t : Tape α) (p : α) (input : Input α) (n a b i k : ℕ) :=
  if b-a≤min a (n-b) then Seek t p input.left input.right a (b+1) i k
  else Seek t p input.first (t.next input.last) 0 (n+1) i k

theorem rank (ok : t.Maps n row) (unique : Unique row n) (end_ : b≤n)
    (seen : Reach n a b i) (valid_ : 0 < i ∧ i≤n) :
    ∃k,Rank t (row i) (front row n a b) n a b i k ∧ k≤4*(b-a)+2 := by
  simp only [Rank,front,Reach] at seen ⊢
  split_ifs at * with h
  · obtain ⟨k,go,paid⟩ := seek ok unique a (b+1) seen.1 seen.2 (by omega)
    exact ⟨_,go,by omega⟩
  · obtain ⟨k,go,paid⟩ := seek ok unique 0 (n+1) (Nat.zero_le _) (by omega : i≤n+1) le_rfl
    rw [(ok n le_rfl).1]
    exact ⟨_,go,by omega⟩

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
