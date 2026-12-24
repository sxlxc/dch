module

public import DCH.Hull.ChartSlotDispatch
public import DCH.Hull.ChartEpochTicketReserveGuard
import Mathlib.Tactic

/-! Store the two temporary allocator links of a nine-field machine in
a lazily allocated companion row. Its first two words preserve the
displaced payload. Companion rows are linked for restoration before
control returns to ordinary nine-field code. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

abbrev Fields := Fin 11 → Word
abbrev Links := List (ℕ × ℕ)
abbrev Source (R : ℕ) := Store R 11
abbrev Machine (R : ℕ) := Store (R+6) 9

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

def low (v : Fields) := Arena.dataFields (F:=9) v

def mask (v : Fields) (z j : ℕ) :=
  Function.update (Function.update (low v) 7 (.ptr z)) 8 (.ptr j)

def highPart (v : Fields) (i : ℕ) (w : Word) : Record :=
  ![v 7,v 8,v 9,v 10,.ptr i,w,.nil,.nil,.nil]

inductive Stack (h : Rows 9) : Word → Links → Prop
  | nil : Stack h .nil []
  | cons {i b : ℕ} {r : Record} {xs : Links}
      (row : h.lookup b=some r) (owner : r 4=.ptr i) (more : Stack h (r 5) xs) :
      Stack h (.ptr b) ((i,b)::xs)

theorem Stack.same (old : Stack h w xs)
    (keep : ∀i b,(i,b)∈xs → ∀r,h.lookup b=some r →
      ∃u,k.lookup b=some u ∧ u 4=r 4 ∧ u 5=r 5) : Stack k w xs := by
  induction old with
  | nil => exact .nil
  | @cons i b r xs rd owner _ ih =>
    obtain ⟨u,hit,a,c⟩ := keep _ _ List.mem_cons_self _ rd
    exact .cons hit (a.trans owner) (c.symm ▸ ih (fun i b m => keep i b (.tail _ m)))

inductive Pair (h : Rows 9) (z : ℕ) (xs : Links) (i : ℕ) (v : Fields) : Prop
  | plain (read : h.lookup i=some (low v)) (ordinary : v 7≠.ptr z)
      (blank : v 9=.nil ∧ v 10=.nil) (off : i∉xs.map Prod.fst) : Pair h z xs i v
  | split {b : ℕ} {w : Word}
      (read : h.lookup i=some (mask v z b)) (other : h.lookup b=some (highPart v i w))
      (in_ : (i,b)∈xs) : Pair h z xs i v

theorem Pair.live (ok : Pair h z xs i v) : i∈h.keys := by
  cases ok with
  | plain a | split a => exact Finmap.mem_of_lookup_eq_some a

structure Layout (H : Rows 11) (h : Rows 9) (z : ℕ) (w : Word) (xs : Links) : Prop where
  tag : z∈h
  away : z∉H
  stack : Stack h w xs
  unique : (xs.map Prod.fst).Nodup
  apart : ∀i b,(i,b)∈xs → i∈H ∧ b∈h ∧ b∉H
  at_ : ∀i v,H.lookup i=some v → Pair h z xs i v

theorem Layout.sub (ok : Layout H h z w xs) : H.keys⊆h.keys := by
  intro i hi
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi
  exact (ok.at_ _ _ rd).live

theorem Layout.distinct (ok : Layout H h z w xs) (hit : (i,b)∈xs) (other : (j,b)∈xs) :
    i=j := by
  have link : ∀{w xs},Stack h w xs → ∀i b,(i,b)∈xs → ∃r,h.lookup b=some r ∧ r 4=.ptr i := by
    intro w xs old
    induction old with
    | nil => simp
    | cons rd owner _ ih =>
      intro i b mem
      rcases List.mem_cons.mp mem with eq|mem
      · cases eq; exact ⟨_,rd,owner⟩
      exact ih _ _ mem
  obtain ⟨v,rd,p⟩ := link ok.stack _ _ hit
  obtain ⟨r,read,q⟩ := link ok.stack _ _ other
  obtain rfl := Option.some.inj (rd.symm.trans read)
  exact Word.ptr.inj (p.symm.trans q)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
