module

public import DCH.Splitter.ProbeBuild
public import DCH.Splitter.ProbeCounts
import Mathlib.Tactic

/-! Construct a closed search tree from the linked stream of tagged candidates. The sentinels are installed at either end while collecting adjacent references and counting the boundaries. The linear build precedes an arbitrary series of resumed searches. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


/-- Each step allocates one temporary list cell containing the two
neighboring candidate references. The clock also counts advancement and
maintaining the scalar size. -/
inductive Collect (high : α) : α → List α → List (α × α) → ℕ → ℕ → Prop
  | last {prev} : Collect high prev [] [(prev,high)] 1 8
  | step {prev x xs entries n time}
      (tail : Collect high x xs entries n time) :
      Collect high prev (x::xs) ((prev,x)::entries) (n+1) (time+8)

inductive Build (low high : α) (stream : List α) : Node α → ℕ → Prop
  | run {pairs n m root t} (collect : Collect high low stream pairs n m)
      (build : Grow 0 n 1 pairs root [] t) :
      Build low high stream root (m+t)

def segment (row : ℕ → α) (lo : ℕ) : ℕ → List α
  | 0 => []
  | j+1 => row lo::segment row (lo+1) j

def pairs (high : α) (prev : α) : List α → List (α × α)
  | [] => [(prev,high)]
  | x::xs => (prev,x)::pairs high x xs

theorem collect (high prev : α) (xs : List α) :
    Collect high prev xs (pairs high prev xs) (xs.length+1) (8*(xs.length+1)) := by
  induction xs generalizing prev with
  | nil => exact .last
  | cons x xs ih =>
    rw [List.length_cons,Nat.mul_succ]
    exact .step (ih x)

def tails (row : ℕ → α) (n : ℕ) (i : ℕ) :=
  if i≤n then pairs (row (n+1)) (row i) (segment row (i+1) (n-i)) else []

theorem feeds (row : ℕ → α) (n : ℕ) : Feeds row (tails row n) (n+1) := by
  intro i hi
  by_cases last : i=n
  · subst i
    simp [tails,pairs,segment,neighbors]
  · have size : n-i=(n-(i+1))+1 := by omega
    rw [tails,tails,ite_eq_left (by omega),ite_eq_left (by omega),size,segment,pairs]
    rfl

theorem segment_length (row : ℕ → α) (lo m : ℕ) : (segment row lo m).length=m := by
  induction m generalizing lo with
  | zero => rfl
  | succ m ih => rw [segment,List.length_cons,ih]

theorem build (row : ℕ → α) (n : ℕ) :
    ∃time,Build (row 0) (row (n+1)) (segment row 1 n) (layout row 0 (n+1) 1) time ∧
      time≤72*(n+1)+2 := by
  have prep := collect (row (n+1)) (row 0) (segment row 1 n)
  rw [segment_length] at prep
  obtain ⟨t,run,fee⟩ := (feeds row n).grow 0 (n+1) 1 (by omega) le_rfl (by decide)
  simp only [tails,Nat.zero_le,ite_true,Nat.sub_zero,
    Nat.not_succ_le_self,ite_false] at run
  exact ⟨_,.run prep run,by omega⟩

/-- The stream is the items in order with their actual application tags.
The origin rank is used to specify which label belongs on a candidate. -/
def input {β : Type} (s : Slice α) (tag : ℕ → β) :=
  segment (tagged s tag) 1 s.size

theorem create {β : Type} (s : Slice α) (tag : ℕ → β) :
    ∃time,Build .low .high (input s tag) (resident s tag s.close) time ∧
      time≤72*(s.size+1)+2 := by
  have lo : tagged s tag 0=.low := by simp [tagged]
  have hi : tagged s tag (s.size+1)=.high := by simp [tagged]
  have ready := build (tagged s tag) s.size
  rw [lo,hi] at ready
  exact ready

end DCH.OracleArray.ProbeTree
