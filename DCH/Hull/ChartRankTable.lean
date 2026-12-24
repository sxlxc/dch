module

public import DCH.Hull.ChartRankParameters
public import DCH.Hull.ChartSlotList
public import DCH.Parametric.PhysicalCarry
import Mathlib.Tactic

/-! Rank headers implement the comparisons in readJournal. The rank
walk stops as soon as there is room for the incoming block. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

open Arena (front back)
open Kinetic.Tournament

variable {h : ℕ} {addr : Route h → ℕ} {m k : Rows 6}
  {ids : List ℕ} {bs : Buckets (Route h)}

/-- The header stores both ends of its slot list, the block count,
and the next rank. Fields four and five remain available to the caller. -/
def HeaderAt (addr : Route h → ℕ) (m : Rows 6) (a : ℕ) (b : List (Route h)) (next : Word) :=
  ∃ row,m.lookup a=some row ∧ row 0=Slot.first addr b ∧ row 1=Slot.last addr b ∧
    row 2=.scalar b.length ∧ row 3=next

inductive Table (addr : Route h → ℕ) (m : Rows 6) : List ℕ → Buckets (Route h) → Prop
  | empty : Table addr m [] []
  | cons {a b ids bs} (top : HeaderAt addr m a b (front ids .nil))
      (tail : Table addr m ids bs) : Table addr m (a::ids) (b::bs)

theorem Table.length (ok : Table addr m ids bs) : ids.length=bs.length := by
  induction ok with
  | empty => rfl
  | cons _ _ ih => simp [ih]

theorem Table.move (ok : Table addr m ids bs) (same : ∀i∈ids,k.lookup i=m.lookup i) :
    Table addr k ids bs := by
  induction ok with
  | empty => exact .empty
  | @cons a b ids bs top _ ih =>
    obtain ⟨row,rd,data⟩ := top
    exact .cons ⟨row,(same a (.head _)).trans rd,data⟩ (ih (fun i m => same i (.tail _ m)))


def stop : Text := assign (.constant 1 0)
def carry : Text := ops [.assignment (.copy 10 1),.read 10 3 10]

def probe : Text := .branch (.equal 10 9) stop
  (.seq (.atom (.read 10 2 2)) (.branch (.less 2 8) stop carry))

def go : Comparison 12 := .equal 0 9
def walk : Code := .repeatWhile go 0 (probe.code 0)

structure Cursor (s : Mem) (g : ℕ) (ids : List ℕ) (prev : Word) : Prop where
  flag : s.reg 0=.nil
  previous : s.reg 1=prev
  full : s.reg 8=.scalar (g-1 : ℕ)
  zero : s.reg 9=.nil
  here : s.reg 10=front ids .nil

def Preserved (s t : Mem) :=
  t.heap=s.heap ∧ ∀ (i : Fin 12), 3 ≤ i.val → i≠10 → t.reg i=s.reg i

theorem Preserved.same (s : Mem) : Preserved s s := ⟨rfl,fun _ _ _ => rfl⟩

theorem Preserved.put {s t : Mem} (keep : Preserved s t) (r : Fin 12) (v : Word)
    (low : r.val<3 ∨ r=10) : Preserved s (t.put r v) := by
  refine ⟨keep.1,?_⟩
  intro i hi ne
  exact by simpa [Store.put,Function.update_of_ne (show i≠r by omega)] using keep.2 i hi ne

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
