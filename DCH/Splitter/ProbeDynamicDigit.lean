module

public import DCH.Splitter.ProbeDynamicRepair
import Mathlib.Tactic

/-! Find the exact branch inside one digit by at most four subtractions. The target is supplied as a displacement measured in leaves. The power of two is doubled on ascent, with no division or bit operations. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

inductive Pick (w : ℕ) : ℕ → List α → List α → α → ℕ → List α → Prop
  | first {x xs j} (lt : j<w) : Pick w j (x::xs) [] x j xs
  | next {x xs a b i j p} (le : w≤j) (tail : Pick w (j-w) xs a p i b) :
    Pick w j (x::xs) (x::a) p i b

variable {xs l r : List α} {w j i : ℕ} {p : α}

theorem pick (w j : ℕ) (xs : List α) (lt : j<w*xs.length) :
    ∃l p i r,Pick w j xs l p i r := by
  induction xs generalizing j with
  | nil => simp at lt
  | cons x xs ih =>
    rw [List.length_cons,Nat.mul_add,Nat.mul_one] at lt
    rcases lt_or_ge j w with low|high
    · exact ⟨_,_,_,_,.first low⟩
    obtain ⟨l,p,i,r,t⟩ := ih (j-w) (by omega)
    exact ⟨_,_,_,_,.next high t⟩

theorem Pick.spec (z : Pick w j xs l p i r) :
    xs=l++p::r ∧ i<w ∧ j=w*l.length+i := by
  induction z with
  | first lt => exact ⟨rfl,lt,by simp⟩
  | next le tail ih =>
    rw [ih.1,List.cons_append,List.length_cons,Nat.mul_add,Nat.mul_one]
    exact ⟨rfl,ih.2.1,by omega⟩

structure Cut (α : Type) (h : ℕ) where
  left : Tower α h
  focus : Block α h
  offset : ℕ
  right : Tower α h
  steps : ℕ

def Cut.Valid (d : Bool) (w lo hi : ℕ) (t : Tower α h) (cut : Cut α h) :=
  view d t=view d cut.left++cut.focus::view d cut.right ∧
  cut.offset<w ∧ lo=w*(view d cut.left).length+cut.offset ∧
  hi=w*(view d cut.right).length+(w-1-cut.offset)

def Cut.cost (z : Cut α h) := z.steps+bank z.left+bank z.right

theorem Cut.reverse {d : Bool} {w lo hi : ℕ} {t : Tower α h} {z : Cut α h}
    (valid : z.Valid d w lo hi t) :
    Cut.Valid (!d) w hi lo t ⟨z.right,z.focus,w-1-z.offset,z.left,z.steps⟩ := by
  obtain ⟨seq,lt,l,r⟩ := valid
  simp only [Valid,view_flip,seq,List.reverse_append,List.reverse_cons,List.length_reverse]
  simp only [List.append_assoc,List.singleton_append]
  exact ⟨trivial,by omega,r,by omega⟩

theorem complete {d : Bool} {w lo hi : ℕ} {t : Tower α h} {z : Cut α h}
    (sum : lo+hi+1=w*(view d t).length)
    (seq : view d t=view d z.left++z.focus::view d z.right)
    (lt : z.offset<w) (index : lo=w*(view d z.left).length+z.offset) :
    z.Valid d w lo hi t := by
  rw [seq,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_add,Nat.mul_one] at sum
  exact ⟨seq,lt,index,by omega⟩

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
