module

public import DCH.Hull.ChartGroupRounds
import Mathlib.Tactic

/-! The two physical operands stored in each queue entry follow the
primary join order. Their sets are disjoint and the clock is the sum
of the same joins, including pair and final return charges. -/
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

theorem fifo_apart {x y : α} (h : Apart P (x::y::as)) :
    Disjoint (P.lines x) (P.lines y) ∧ Apart P (as++[(P.join x y).ret]) := by
  obtain ⟨hx,rest⟩ := List.pairwise_cons.mp h
  obtain ⟨hy,tail⟩ := List.pairwise_cons.mp rest
  have dis := hx y (.head _)
  refine ⟨dis,List.pairwise_append.mpr ⟨tail,by simp,?_⟩⟩
  intro z hz j hj
  obtain rfl := List.mem_singleton.mp hj
  rw [P.join_set x y dis,Finset.disjoint_union_right]
  exact ⟨(hx z (.tail _ hz)).symm,(hy z hz).symm⟩

inductive Evaluate (P : Primary α) :
    List Cell → List α → List Cell → Cell → α → ℕ → Prop
  | done (x : Cell) (v : α) : Evaluate P [x] [v] [] x v 1
  | step {x y xs a l r as more root out cost}
      (dis : Disjoint (P.lines l) (P.lines r))
      (next : Evaluate P (xs++[fork a x y]) (as++[(P.join l r).ret]) more root out cost) :
      Evaluate P (x::y::xs) (l::r::as) (fork a x y::more) root out
        ((P.join l r).time+1+cost)

variable {root : Cell} {v : α} {n : ℕ}

theorem Order.evaluate (ord : Order xs zs root)
    (len : as.length=xs.length) (dis : Apart P as) :
    Evaluate P xs as zs root (fifo P as).ret (fifo P as).time := by
  induction ord generalizing as with
  | done x =>
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp len
    rw [fifo];exact .done _ _
  | @step x y xs more root a _ ih =>
    match as with
    | [] => simp at len
    | [_] => simp at len
    | l::r::as =>
      obtain ⟨ok,next⟩ := fifo_apart dis
      rw [fifo];exact .step ok (ih (by simp_all only [List.length_append,
        List.length_cons,List.length_nil,Nat.succ.injEq]) next)

theorem Order.grouped (ord : Order xs zs root)
    (len : as.length=xs.length) (dis : Apart P as) (full : as.length=2^j) :
    Evaluate P xs as zs root (group P as).ret (group P as).time := by
  rw [←fifo_group P as j full]
  exact ord.evaluate len dis

theorem Evaluate.bound (ok : Evaluate P xs as zs root v n) :
    zs.length+1=xs.length ∧ xs.length=as.length ∧ xs.length≤n := by
  induction ok with
  | done => simp
  | step _ _ ih =>
    simp only [List.length_append,List.length_cons,List.length_nil] at *
    omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
