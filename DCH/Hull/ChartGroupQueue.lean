module

public import DCH.Hull.ChartRankStep
public import DCH.Hull.ChartSlotStore
import Mathlib.Tactic

/-! The join queue for a full rank. Field zero links the cells in
execution order. Leaves hold the three old roots. A pair points to
two earlier cells. The final blank row is the constant-time enqueue
position. The queue doubles as the list for bulk release. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

open Arena (front)
open Kinetic.Tournament
variable {j h : ℕ} {m k z frame : Rows 6} {a b c : ℕ} {ids js : List ℕ}

abbrev Mem := PointerMachine.Store 12 6
abbrev Code := Routine 12 6
abbrev Text := Script 12 6

inductive Item where
  | leaf (p : Slot.Payload)
  | pair (l r : ℕ)

def Item.write (i : Item) (next : ℕ) : Slot.Row :=
  match i with
  | .leaf p => ![.ptr next,.nil,.nil,p.block,p.chunks,p.owners]
  | .pair l r => ![.ptr next,.ptr l,.ptr r,.nil,.nil,.nil]

structure Cell where
  addr : ℕ
  value : Item

def atHead (xs : List Cell) (a : ℕ) := front (xs.map Cell.addr) (.ptr a)

def Line (m : Rows 6) (a : ℕ) : List Cell → Prop
  | [] => True
  | x::xs => (∃ row,m.lookup x.addr=some row ∧ row 0=atHead xs a ∧
      ∀ i : Fin 6,i≠0 → row i=x.value.write a i) ∧ Line m a xs

def blank : Slot.Row := fun _ => .nil

structure Buffer (frame m : Rows 6) (xs : List Cell) (a : ℕ) : Prop where
  line : Line m a xs
  hole : m.lookup a=some blank
  fresh : (xs.map Cell.addr++[a]).Nodup
  outside : ∀ i∈xs.map Cell.addr++[a],i∉frame
  keep : ∀ i∈frame,m.lookup i=frame.lookup i
  span : ∀ i∈m,i∈frame ∨ i∈xs.map Cell.addr++[a]

variable {xs ys : List Cell} {x : Cell}

theorem Item.stable (u : Item) (i : Fin 6) (ne : i≠0) :
    u.write a i=u.write b i := by
  cases u <;> fin_cases i <;> first | rfl | contradiction

theorem Item.link (u : Item) : u.write a 0=.ptr a := by cases u <;> rfl

theorem Line.live (q : Line m a xs) : ∀i∈xs.map Cell.addr,i∈m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨⟨row,rd,_⟩,line⟩ := q
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hit
    · exact Finmap.mem_of_lookup_eq_some rd
    · exact ih line _ hit

theorem Line.push (q : Line m a xs) (same : ∀i∈xs.map Cell.addr,k.lookup i=m.lookup i)
    (u : Item) (end_ : k.lookup a=some (u.write b)) :
    Line k b (xs++[⟨a,u⟩]) := by
  induction xs with
  | nil => exact ⟨⟨_,end_,u.link,fun _ _ => rfl⟩,trivial⟩
  | cons x xs ih =>
    obtain ⟨⟨row,rd,link,data⟩,rest⟩ := q
    refine ⟨⟨row,(same _ (.head _)).trans rd,?_,fun i hi =>
      (data i hi).trans (x.value.stable i hi)⟩,ih rest (fun _ hi => same _ (.tail _ hi))⟩
    rw [link];cases xs <;> rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
