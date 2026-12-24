module

public import DCH.Splitter.ProbeDynamicCutLevel
import Mathlib.Tactic

/-! Ranked cut on a linked tower. Runtime parameters are the two leaf displacements and the doubled width. The logarithmic depth is a proof parameter only. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

inductive RunCut (d : Bool) : {h : ℕ} → ℕ → ℕ → ℕ → Tower α h → Cut α h → Prop
  | one {h w lo hi : ℕ} (p : Block α h) :
      RunCut d w lo hi (.single p) ⟨.empty,p,lo,.empty,1⟩
  | left {h w lo hi : ℕ} {l r : Digit (Block α h)} {m : Tower α (h+1)} {a b p i}
      (inside : lo<w*l.rows.length) (part : Pick w lo l.rows a p i b)
      (len : a.length+1+b.length≤4) :
      RunCut d w lo hi (join d l r m) (outer d a p i b len m r)
  | right {h w lo hi : ℕ} {l r : Digit (Block α h)} {m : Tower α (h+1)} {a b p i}
      (left : w*l.rows.length≤lo) (inside : hi<w*r.rows.length)
      (part : Pick w hi r.rows a p i b) (len : a.length+1+b.length≤4) :
      RunCut d w lo hi (join d l r m) (opposite w (outer (!d) a p i b len m l))
  | centre {h w lo hi : ℕ} {l r : Digit (Block α h)} {m : Tower α (h+1)} {z : Cut α (h+1)}
      (left : w*l.rows.length≤lo) (right : w*r.rows.length≤hi)
      (call : RunCut d (w+w) (lo-w*l.rows.length) (hi-w*r.rows.length) m z) :
      RunCut d w lo hi (join d l r m) (descend w d l r z)

private theorem Pick.le {w lo i : ℕ} {a b : List α} {p : α} {l : Digit α}
    (h : Pick w lo l.rows a p i b) : a.length+1+b.length≤4 := by
  have := l.small
  rw [h.spec.1,List.length_append,List.length_cons] at this
  omega

theorem runCut (d : Bool) (t : Tower α h) (w lo hi k : ℕ)
    (sum : lo+hi+1=w*(view d t).length) (near : lo<w*2^k ∨ hi<w*2^k) :
    ∃z,RunCut d w lo hi t z ∧ z.Valid d w lo hi t ∧ z.cost≤bank t+15*k+10 := by
  induction t generalizing lo hi w k with
  | empty => simp [view] at sum
  | single x =>
    rw [view,List.length_singleton,Nat.mul_one] at sum
    refine ⟨_,.one x,?_,?_⟩
    · simp only [Cut.Valid,view,List.nil_append,List.length_nil,Nat.mul_zero,Nat.zero_add]
      exact ⟨trivial,by omega,trivial,by omega⟩
    · simp only [Cut.cost,bank]
      omega
  | tier u v m ih =>
    rw [tier_eq d u v m] at sum ⊢
    generalize side d u v=l,side (!d) u v=r at sum ⊢
    rcases lt_or_ge lo (w*l.rows.length) with hit|left
    · obtain ⟨a,p,i,b,part⟩ := pick w lo l.rows hit
      obtain ⟨ok,paid⟩ := outer_ok part part.le sum
      exact ⟨_,.left hit part part.le,ok,by omega⟩
    rcases lt_or_ge hi (w*r.rows.length) with hit|right
    · obtain ⟨a,p,i,b,part⟩ := pick w hi r.rows hit
      have flipped := sum
      rw [Nat.add_comm lo hi,symmetric d l r m,show (view d (join (!d) r l m)).length=(view (!d) (join (!d) r l m)).length by rw [view_flip,List.length_reverse]] at flipped
      obtain ⟨ok,paid⟩ := outer_ok part part.le flipped
      have rev := Cut.reverse ok
      rw [Bool.not_not,←symmetric d l r m] at rev
      refine ⟨_,.right left hit part part.le,rev,?_⟩
      rw [←symmetric d l r m] at paid
      unfold opposite
      unfold Cut.cost at paid ⊢
      dsimp only
      omega
    · cases k with
      | zero =>
        rw [pow_zero,Nat.mul_one] at near
        have := Nat.mul_le_mul_left w l.small.1
        have := Nat.mul_le_mul_left w r.small.1
        omega
      | succ k =>
        rw [pow_succ,←Nat.mul_assoc,Nat.mul_right_comm w (2^k),Nat.mul_two] at near
        have count := sum
        rw [tier_length,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm w 2] at count
        obtain ⟨z,go,ok,paid⟩ := ih (w+w) (lo-w*l.rows.length) (hi-w*r.rows.length) k
          (by rw [Nat.add_mul];omega) (by omega)
        obtain ⟨valid,fee⟩ := descend_ok sum left ok
        refine ⟨_,.centre left right go,valid,?_⟩
        rw [bank_join];omega

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
