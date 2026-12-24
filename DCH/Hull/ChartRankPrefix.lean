module

public import DCH.Hull.ChartRankTagged
public import DCH.Hull.ChartSlotResult
import Mathlib.Tactic

/-! Expose the rank prefix which will be reused as empty headers,
and the suffix in which the carry result is to be stored. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

open Arena (front back)
open Kinetic.Tournament
variable {h g : ℕ} {addr : Route h → ℕ}
  {ids : List ℕ} {s t : Mem} {bs : Buckets (Route h)} {m k frame : Rows 6}

variable {rest more : List ℕ} {limit : Word}

/-- Traversing the old rank headers after the blocks were consumed
needs only the next link, even after the slot lists are concatenated. -/
def Prefix (m : Rows 6) (limit : Word) : List ℕ → Prop
  | [] => True
  | i::is => (∃r,m.lookup i=some r ∧ r 3=front is limit) ∧ Prefix m limit is

theorem Prefix.move (ok : Prefix m limit ids) (same : ∀i∈ids,k.lookup i=m.lookup i) :
    Prefix k limit ids := by
  induction ids with
  | nil => trivial
  | cons i ids ih =>
    obtain ⟨⟨r,rd,link⟩,tail⟩ := ok
    exact ⟨⟨r,(same i (.head _)).trans rd,link⟩,ih tail (fun i hi => same i (.tail _ hi))⟩

theorem Table.prefix (tab : Table addr m ids bs) (n : ℕ) :
    Prefix m (front (ids.drop n) .nil) (ids.take n) := by
  induction tab generalizing n with
  | empty => cases n <;> trivial
  | @cons a b ids bs row _ ih =>
    cases n with
    | zero => trivial
    | succ n =>
      obtain ⟨r,rd,_,_,_,next⟩ := row
      simp only [List.drop_succ_cons,List.take_succ_cons,Prefix]
      exact ⟨⟨r,rd,by rw [← Arena.front_append,List.take_append_drop];exact next⟩,ih n⟩

theorem Table.drop (tab : Table addr m ids bs) (n : ℕ) :
    Table addr m (ids.drop n) (bs.drop n) := by
  induction tab generalizing n with
  | empty => cases n <;> exact .empty
  | cons hd tl ih => cases n with
    | zero => exact .cons hd tl
    | succ n => exact ih n

theorem Table.live (tab : Table addr m ids bs) : ∀ i∈ids,i∈m := by
  induction tab with
  | empty => simp
  | cons row _ ih =>
    intro i hit
    rcases List.mem_cons.mp hit with rfl|hit
    · obtain ⟨_,rd,_⟩ := row;exact Finmap.mem_of_lookup_eq_some rd
    exact ih i hit

theorem cut_cases (bs : Buckets (Route h)) (g : ℕ) :
    let z := plan g bs
    let ys := bs.drop z.levels
    (ys=[] ∧ z.first=[] ∧ z.tail=[]) ∨ ys=z.first::z.tail := by
  induction bs with
  | nil => exact .inl ⟨rfl,rfl,rfl⟩
  | cons b bs ih =>
    simp only [plan]
    split
    · exact .inr rfl
    · exact ih

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
