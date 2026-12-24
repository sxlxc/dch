module

public import DCH.Hull.ChartIndexedHull
public import DCH.Machine.ArenaSweep
import Mathlib.Tactic

/-! The historical size counts all insertions since the last global rebuild.
An erase returns the two counters and, at the threshold, the heads of the
live point list and the chain of records to be reclaimed. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth
open PointerMachine HeapFrame Parametric
open Merger.Physical.BridgeCode
open scoped Classical

variable {K : ℕ} {H : Type} {D : ℕ → ℕ} {hp : Parametric.Heap H D} {X : Index hp}

/-- The first three fields are the two coordinates and the next point.
The same row may be part of the old allocation list. -/
def Entries (h : Rows 6) : Word → List Point → Prop
  | w,[] => w=.nil
  | w,p::ps => ∃ i row,w=.ptr i ∧ h.lookup i=some row ∧
    row 0=.scalar p.1 ∧ row 1=.scalar p.2 ∧ Entries h (row 2) ps

structure Retire (owned : Rows 6) (s : Memory K 6) (B : Finset Point) : Prop where
  points : ∃ ps : List Point, Entries owned (s.reg (port 5)) ps ∧ ps.Nodup ∧ ps.toFinset=B
  records : ∃ xs : List ℕ, Arena.SpineAt (F:=4) 5 owned xs ∧ xs.Nodup ∧
    xs.toFinset=owned.keys ∧ s.reg (port 6)=Arena.front xs .nil

/-- Insertion and deletion have historical-size budgets. The physical
index has no lower bound on its density. All private registers start null. -/
structure Editor (X : Index hp) (K : ℕ) where
  root : Fin K
  add : Routine (9+K) 6
  erase : Routine (9+K) 6
  state : Finset Point → ℕ → ℕ → Store K 6 → Prop
  C : ℕ
  empty : state ∅ 0 0 ⟨fun _ => .nil,∅⟩
  size : ∀ {B n cr m}, state B n cr m → m.size ≤ C*(1+n)
  query : ∀ {B n cr m}, state B n cr m → ∃ a, hp.rep a B n ∧
    Closed (Arena.project m.heap) (m.reg root) ∧ X.At (Arena.project m.heap) (m.reg root) a B
  insert : ∀ {B n cr} (s : Memory K 6) {owned frame : Rows 6},
    s.heap=owned ∪ frame → owned.Disjoint frame → state B n cr ⟨s.extra,owned⟩ →
    ∀ p, p∉B → Argument s p → ∃ t owned' credit work,
      add.Runs s t work (C*(1+n)+frame.keys.card) ∧
      t.heap=owned' ∪ frame ∧ owned'.Disjoint frame ∧
      state (Insert.insert p B) (n+1) credit ⟨t.extra,owned'⟩ ∧
      work+credit ≤ cr+C*logBudget n
  remove : ∀ {B n cr} (s : Memory K 6) {owned frame : Rows 6},
    s.heap=owned ∪ frame → owned.Disjoint frame → state B n cr ⟨s.extra,owned⟩ →
    ∀ p, p∈B → Argument s p → ∃ t owned' credit work,
      erase.Runs s t work (C*(1+n)+frame.keys.card) ∧
      t.heap=owned' ∪ frame ∧ owned'.Disjoint frame ∧
      state (B.erase p) n credit ⟨t.extra,owned'⟩ ∧
      work+credit ≤ cr+C*logBudget n ∧
      t.reg (port 3)=.scalar (B.erase p).card ∧ t.reg (port 4)=.scalar n ∧
      (2*(B.erase p).card≤n → Retire owned' t (B.erase p))

abbrev Buffer (K : ℕ) := Store ((9+K)+4) 6
abbrev Code (K : ℕ) := Routine ((9+K)+4) 6
def io (i : Fin 9) : Fin ((9+K)+4) := Arena.port (port i)
def aux (i : Fin 4) : Fin ((9+K)+4) := Fin.natAdd (9+K) i

theorem sep (i : Fin 9) (j : Fin 4) : io (K:=K) i ≠ aux j := by
  intro eq
  have := congrArg Fin.val eq
  simp [io,Arena.port,port,aux] at this
  omega

theorem private_io (i : Fin K) (j : Fin 9) :
    Arena.port (Fin.natAdd 9 i) ≠ io j := by
  intro eq
  have := congrArg Fin.val eq
  simp [io,Arena.port,port] at this
  omega

theorem private_aux (i : Fin K) (j : Fin 4) :
    Arena.port (Fin.natAdd 9 i) ≠ aux j := by
  intro eq
  have := congrArg Fin.val eq
  simp [aux,Arena.port] at this
  omega

end DCH.Primal.Physical.ChartIndex.Growth
