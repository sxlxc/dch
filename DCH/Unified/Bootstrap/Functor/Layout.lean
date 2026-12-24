module

public import DCH.Unified.Bootstrap.Functor.PrimaryStep

/-! The scan follows increasing rank. Unused metadata fields stay null,
so they cannot point back to a discarded block or scan cell. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open Kinetic Parametric PrimaryCatalog PrimaryTicket PointerMachine HeapFrame

variable {j : ℕ}

def Uniform (j : ℕ) : ℕ → List (List (Slot j)) → Prop
  | _, [] => True
  | n, vs :: rs => (∀ v ∈ vs, v.weight = n) ∧ Uniform j (n * degree j) rs

inductive ByRank (j : ℕ) : List (List (Slot j)) → List Point → Prop where
  | nil : ByRank j [] []
  | cons {vs rs xs ys} (all : xs.toFinset = queueLive (vs.map Slot.operand))
      (tail : ByRank j rs ys) : ByRank j (vs :: rs) (xs ++ ys)

structure RankShape (l : Layout j) : Prop where
  weight : Uniform j 1 l.ranks
  order : ByRank j l.ranks l.points
  free : l.free = []

def BlankFrom (m : Rows 12) (k i : ℕ) : Prop :=
  ∀ r, m.lookup i = some r → ∀ f : Fin 10, k ≤ f.val → r (Fin.castAdd 2 f) = .nil

structure Tidy (l : Layout j) : Prop where
  header : BlankFrom l.metadata 5 l.header
  buckets : ∀ i ∈ l.buckets, BlankFrom l.metadata 3 i
  slots : ∀ v ∈ l.ranks.flatten, BlankFrom l.metadata 9 v.addr
  scan : ∀ i ∈ l.scan, BlankFrom l.metadata 3 i

end DCH.Unified.Bootstrap.Functor
