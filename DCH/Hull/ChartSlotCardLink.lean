module

public import DCH.Hull.ChartSlotInsertFrame
public import DCH.Hull.ChartGroupWriterCard
import Mathlib.Tactic

/-! Splice a fresh metadata row immediately after a low base on the physical release spine. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

variable {k : Rows 6} {i b : ℕ} {row item : Slot.Row} {x : Word}

structure Attached (w k : Rows 6) (b i : ℕ) (row item : Slot.Row) : Prop where
  before : w.lookup b=some row
  fresh : i∉w
  link : item 5=row 5
  after : k=(w.insert i item).insert b (Function.update row 5 (.ptr i))

namespace Attached
variable (a : Attached w k b i row item)
include a

theorem diff : b≠i := fun eq => a.fresh (eq ▸ Finmap.mem_of_lookup_eq_some a.before)

theorem old {j : ℕ} (mem : j∈w) (ne : j≠b) : k.lookup j=w.lookup j := by
  rw [a.after,Finmap.lookup_insert_of_ne _ ne,Finmap.lookup_insert_of_ne _ (by
    intro eq;exact a.fresh (eq ▸ mem))]

theorem disjoint (dis : w.Disjoint frame) (unused : i∉frame) : k.Disjoint frame := by
  rw [a.after]
  intro j hit
  rcases Finmap.mem_insert.mp hit with rfl|h
  · exact dis _ (Finmap.mem_of_lookup_eq_some a.before)
  rcases Finmap.mem_insert.mp h with rfl|h
  · exact unused
  · exact dis _ h

theorem lookup_base : k.lookup b=some (Function.update row 5 (.ptr i)) := by
  rw [a.after,Finmap.lookup_insert]

theorem lookup_card : k.lookup i=some item := by
  rw [a.after,Finmap.lookup_insert_of_ne _ a.diff.symm,Finmap.lookup_insert]

theorem at_ {j : ℕ} {part : Part} (ok : At w j part) : At k j part := by
  by_cases eq : j=b
  · subst j
    obtain ⟨v,hit,fields⟩ := ok
    rw [a.before] at hit;cases Option.some.inj hit
    refine ⟨_,a.lookup_base,?_⟩
    intro f
    rw [Function.update_of_ne (show f.castAdd 1≠5 by fin_cases f <;> decide)];exact fields f
  · exact ok.move (a.old ok.live eq)

theorem packed (ok : Packed H w mate) : Packed H k mate :=
  ⟨ok.apart,ok.unique,fun l v rd =>
    ⟨a.at_ (ok.at_ l v rd).low,a.at_ (ok.at_ l v rd).high⟩⟩

theorem carry (yes : Arena.SpineAt (F:=4) 5 w ids) (off : b∉ids) :
    Arena.SpineAt (F:=4) 5 k ids := by
  induction ids with
  | nil => trivial
  | cons j ids ih =>
    obtain ⟨⟨v,hit,link⟩,rest⟩ := yes
    have ne := (not_or.mp (mt List.mem_cons.mpr off)).1
    exact ⟨⟨_,(a.old (Finmap.mem_of_lookup_eq_some hit) (Ne.symm ne)).trans hit,link⟩,
      ih rest (not_or.mp (mt List.mem_cons.mpr off)).2⟩

theorem spine (yes : Arena.SpineAt (F:=4) 5 w ids) (nd : ids.Nodup)
    (used : b∈ids) (off : i∉ids) : ∃xs,Arena.SpineAt (F:=4) 5 k xs ∧ xs.Nodup ∧
      xs.toFinset=insert i ids.toFinset ∧ front xs .nil=front ids .nil := by
  induction ids with
  | nil => cases used
  | cons j ids ih =>
    obtain ⟨⟨v,hit,link⟩,rest⟩ := yes
    obtain ⟨ne,no⟩ := not_or.mp (mt List.mem_cons.mpr off)
    obtain ⟨miss,unique⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp used with rfl|mem
    · rw [a.before] at hit;cases Option.some.inj hit
      refine ⟨b::i::ids,⟨⟨_,a.lookup_base,Function.update_self ..⟩,
        ⟨_,a.lookup_card,a.link.trans link⟩,a.carry rest miss⟩,?_,?_,rfl⟩
      · simp [a.diff,miss,no,unique]
      · simp [Finset.insert_comm]
    · obtain ⟨xs,ready,clean,keys,_front⟩ := ih rest unique mem no
      have apart : j≠b := fun eq => miss (eq.symm ▸ mem)
      refine ⟨j::xs,⟨⟨_,(a.old (Finmap.mem_of_lookup_eq_some hit) apart).trans hit,
        link.trans _front.symm⟩,ready⟩,?_,?_,rfl⟩
      · apply List.nodup_cons.mpr;refine ⟨?_,clean⟩
        rw [←List.mem_toFinset,keys];simp [Ne.symm ne,miss]
      · simp [keys,Finset.insert_comm]

theorem release (ok : Release w x) : Release k x := by
  obtain ⟨xs,ready,nd,keys,ptr⟩ := ok
  have used : b∈xs := List.mem_toFinset.mp (by rw [keys];exact Finmap.mem_of_lookup_eq_some a.before)
  have off : i∉xs := by rw [←List.mem_toFinset,keys];exact a.fresh
  obtain ⟨ys,now,unique,cover,link⟩ := a.spine ready nd used off
  refine ⟨ys,now,unique,?_,ptr.trans link.symm⟩
  have mem : b∈w.keys := Finmap.mem_of_lookup_eq_some a.before
  rw [cover,keys,a.after,keys_insert,keys_insert,Finset.insert_eq_of_mem (show b∈insert i w.keys from Finset.mem_insert_of_mem mem)]

end Attached
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
