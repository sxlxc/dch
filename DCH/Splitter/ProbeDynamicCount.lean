module

public import DCH.Splitter.ProbeDynamicValues
import Mathlib.Tactic

/-! A descending search follows one child at each visited pair. The returned block width is reconstructed by doubling. No level stores absolute source ranks. The last separator of a whole block gives the ordinary skip case. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

structure Count where
  total : ℕ
  extent : ℕ
  steps : ℕ

def count (d : Bool) (test : α → Bool) : {h : ℕ} → Block α h → Count
  | 0,b => ⟨if test b.lo then 1 else 0,1,1⟩
  | _+1,b =>
    let p := split d b
    if test (p.1.last d) then
      let j := count d test p.2
      ⟨j.extent+j.total,j.extent+j.extent,j.steps+1⟩
    else
      let j := count d test p.1
      ⟨j.total,j.extent+j.extent,j.steps+1⟩

variable {test : α → Bool} {d : Bool} {b : Block α h} {n : ℕ}

theorem count_spec (ok : Prefix test (b.values d) n) :
    let z := count d test b
    z.total=n ∧ z.extent=2^h ∧ z.steps=h+1 := by
  induction h generalizing n with
  | zero =>
    have seen := ok.bit 0 (by rw [Block.width];simp)
    have := ok.fits
    rw [Block.width,pow_zero] at this
    change (test b.lo=true ↔ 0<n) at seen
    rw [count]
    dsimp only
    rw [if_congr seen rfl rfl]
    split <;> exact ⟨by omega,rfl,rfl⟩
  | succ h ih =>
    rw [Block.values] at ok
    have ⟨left,right⟩ := ok.parts
    have l := ih left
    have r := ih right
    have edge := left.last
    dsimp only at l r
    rw [Block.width] at edge l r
    rw [count,pow_succ,Nat.mul_two]
    dsimp only
    rw [if_congr edge rfl rfl]
    split
    · rw [r.1,r.2.1,r.2.2]
      dsimp only
      exact ⟨by omega,rfl,rfl⟩
    · rw [l.1,l.2.1,l.2.2]
      dsimp only
      exact ⟨by omega,rfl,rfl⟩

structure Result where
  index : ℕ
  done : Bool
  steps : ℕ

def skip (j k : ℕ) (r : Result) : Result := ⟨j+r.index,r.done,k+r.steps⟩

def scan (d : Bool) (test : α → Bool) (w : ℕ) : List (Block α h) → Result
  | [] => ⟨0,true,1⟩
  | x::xs =>
    if test (x.last d) then skip w 1 (scan d test w xs)
    else
      let q := count d test x
      ⟨q.total,false,q.steps+1⟩

theorem scan_spec {xs : List (Block α h)}
    (ok : Prefix test (xs.flatMap (Block.values d)) n) :
    let z := scan d test (2^h) xs
    z.index=n ∧ (z.done=true ↔ n=2^h*xs.length) ∧
      z.steps≤xs.length+1+(if z.done then 0 else h) := by
  induction xs generalizing n with
  | nil =>
    have := ok.fits
    simp only [List.flatMap_nil,List.length_nil,Nat.le_zero] at this
    simp [scan,this]
  | cons x xs ih =>
    rw [List.flatMap_cons] at ok
    obtain ⟨l,r⟩ := ok.parts
    have front := l.last
    have tail := ih r
    have block := count_spec l
    dsimp only at block tail
    rw [Block.width] at front block tail
    rw [scan,List.length_cons,Nat.mul_add,Nat.mul_one]
    rw [if_congr front rfl rfl]
    split
    · simp only [skip,tail.1,tail.2.1]
      exact ⟨by omega,by omega,by have := tail.2.2;simp only [tail.2.1] at this;omega⟩
    · simp only [block.1,block.2.2,Bool.false_eq_true,↓reduceIte,false_iff]
      exact ⟨by omega,by omega,by omega⟩

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
