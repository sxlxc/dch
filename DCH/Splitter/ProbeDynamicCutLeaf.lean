module

public import DCH.Splitter.ProbeDynamicReplay
import Mathlib.Tactic

/-! Split the mutable index at the returned leaf, retaining that handle as the endpoint of both children. The cost includes both end updates and all rebuilding down to the leaf. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

variable {n i : ℕ} {t : Tower α 0}

structure Pieces (α : Type) where
  left : Tower α 0
  focus : α
  right : Tower α 0

def Pieces.Valid (xs : List α) (i : ℕ) (p : Pieces α) :=
  items p.left=xs.take i ∧ xs[i-1]?=some p.focus ∧ items p.right=xs.drop (i-1)

def Pieces.bank (u : Pieces α) := Dynamic.bank u.left + Dynamic.bank u.right

def duplicate (z : Cut α 0) : Pieces α × ℕ :=
  let l := push true z.focus z.left
  let r := push false z.focus z.right
  (⟨l.1,z.focus.lo,r.1⟩,z.steps+l.2+r.2)

inductive AtRank (t : Tower α 0) (n i : ℕ) : Pieces α → ℕ → Prop
  | done {z} (split : RunCut false 1 (i-1) (n-i) t z) :
      AtRank t n i (duplicate z).1 (duplicate z).2

theorem push_right (x : Block α 0) (s : Tower α 0) :
    items (push true x s).1=items s++[x.lo] := by
  have seq := (push_spec true x s).1
  have rev := view_flip true (push true x s).1
  rw [seq,List.reverse_cons,←view_flip,Bool.not_true] at rev
  simp only [items,show view false (push true x s).1=_ from rev,List.map_append,List.map_singleton]

theorem duplicate_ok {z : Cut α 0} (ok : z.Valid false 1 (i-1) (n-i) t) (pos : 0 < i) :
    (duplicate z).1.Valid (items t) i ∧ (duplicate z).2+(duplicate z).1.bank≤z.cost+6 := by
  obtain ⟨seq,offset,index,_⟩ := ok
  have l := (push_spec true z.focus z.left).2
  obtain ⟨right,r⟩ := push_spec false z.focus z.right
  have at_ : (items z.left).length=i-1 := by rw [items,List.length_map];omega
  have ord : items t=items z.left++z.focus.lo::items z.right := by
    simp only [items,seq,List.map_append,List.map_cons]
  have right_ : items (push false z.focus z.right).1=z.focus.lo::items z.right := by
    simp only [items,right,List.map_cons]
  refine ⟨?_,by simp only [duplicate,Pieces.bank,Cut.cost];omega⟩
  simp only [duplicate,Pieces.Valid,push_right,right_,ord]
  rw [show i=(items z.left).length+1 by omega,Nat.add_sub_cancel]
  simp [List.take_append]

theorem at_rank (eq : (items t).length=n) (valid : 0 < i ∧ i≤n) :
    ∃p k,AtRank t n i p k ∧ p.Valid (items t) i ∧
      k+p.bank≤bank t+15*SplitterTree.limit n i+16 := by
  rw [items,List.length_map] at eq
  have near : i-1<1*2^SplitterTree.limit n i ∨ n-i<1*2^SplitterTree.limit n i := by
    have pos : min i (n+1-i) ≠ 0 := by omega
    have lt : min i (n+1-i)<2^SplitterTree.limit n i := by
      apply lt_of_not_ge
      intro low
      have := (Nat.le_log2 pos).mpr low
      unfold SplitterTree.limit at this
      omega
    omega
  obtain ⟨z,run,ok,paid⟩ := runCut false t 1 (i-1) (n-i) (SplitterTree.limit n i) (by omega) near
  obtain ⟨children,cost⟩ := duplicate_ok ok valid.1
  exact ⟨_,_,.done run,children,by omega⟩

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
