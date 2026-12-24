module

public import DCH.Hull.ChartGroupReduce
import Mathlib.Tactic

/-! For a power-of-two group the FIFO order agrees with balanced
pairing, including the cost of every invocation in each round. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

open Arena (front)
open Kinetic.Tournament
variable {j h : ℕ} {m k z frame : Rows 6} {a b c : ℕ} {ids js : List ℕ}

variable {xs ys zs : List Cell} {x y : Cell} {s t : Mem} {u : Item}

open Cslib.Algorithms.Lean
variable {α : Type} {P : Primary α} {as bs : List α}

def fifo (P : Primary α) : List α → TimeM ℕ α
  | [] => ⟨P.empty,1⟩
  | [x] => ⟨x,1⟩
  | x::y::rest =>
    let h := P.join x y
    let t := fifo P (rest++[h.ret])
    ⟨t.ret,h.time+1+t.time⟩
termination_by xs => xs.length
decreasing_by simp

theorem fifo_round (P : Primary α) (as bs : List α) (n : ℕ) (even : as.length=2*n) :
    let q := pairs P.join as
    let t := fifo P (bs++q.ret)
    fifo P (as++bs)=⟨t.ret,q.time+t.time⟩ := by
  induction n generalizing as bs with
  | zero =>
    have empty : as=[] := List.eq_nil_of_length_eq_zero even
    subst as;simp [pairs]
  | succ n ih =>
    match as with
    | [] => simp at even
    | [x] => simp at even;omega
    | x::y::as =>
      have rec_ := ih as (bs++[(P.join x y).ret]) (by simp at even;omega)
      simp only [List.cons_append,fifo,pairs,List.append_assoc,List.nil_append] at rec_ ⊢
      rw [rec_]
      dsimp only
      congr 1
      omega

theorem fifo_balanced (P : Primary α) (as : List α) (p : ℕ) (len : as.length=2^p) :
    let q := joinRounds P.join as p
    fifo P as=⟨q.ret.headD P.empty,q.time+1⟩ := by
  induction p generalizing as with
  | zero =>
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    rw [fifo];rfl
  | succ p ih =>
    rw [pow_succ, Nat.mul_comm] at len
    have rec_ := ih (pairs P.join as).ret (by rw [pairs_len,len];omega)
    have eq := fifo_round P as [] (2^p) len
    simp only [List.nil_append,List.append_nil] at eq
    rw [eq,rec_]
    simp [joinRounds,Nat.add_assoc]

theorem fifo_group (P : Primary α) (as : List α) (p : ℕ) (len : as.length=2^p) :
    fifo P as=group P as := by
  unfold group
  rw [len,Nat.clog_pow 2 p (by decide)]
  exact fifo_balanced P as p len

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
