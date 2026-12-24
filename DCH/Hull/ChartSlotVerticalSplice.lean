module

public import DCH.Hull.ChartSlotVerticalWalk
public import DCH.JoinDelete.CountedLeaf
import Mathlib.Tactic

/-! The concrete terminal edit is a CountedLeaf cut with empty left and right neighbors. Only its header, its point’s inverse and the visited return slots change. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical.SourceSplice (setField set_keys set_read)
open scoped Classical
variable {H K J : Rows 9} {base node i j n : ℕ}

namespace Descent
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Lift (Kept)

variable {s t u : Machine} {m k z frame : Rows 6} {mate : ℕ → ℕ}
  {b parent child leaf last : ℕ}

open Merger.Physical (Cell Base)
open Merger.Physical.SourceSplice (Thread HasPayload)
variable {p : Point}

theorem Vertical.bottom (path : Vertical H base node i 0) : Terminal H node i := by
  cases path with
  | leaf _ _ end_ => exact end_

theorem payload_ne (_q : Occurrence H base node i) (top : Terminal H node i) :
    ∀{a b},Occurrence H a b node → False := by
  intro a b bad
  have h := bad.level
  rw [top.one] at h
  cases h

theorem terminal_thread (path : Vertical H base node i 0)
    (src : Base H ⟨i,base,p⟩) : Thread H node [⟨i,base,p⟩] := by
  have cell := path.origin.1
  have top := Vertical.bottom path
  obtain ⟨row,hit,base_⟩ := Option.map_eq_some_iff.mp cell.payload
  have nil_ : row 1=.nil := by simpa [FingerTree.Code.read,hit] using top.next
  have ne : node≠i := fun eq => payload_ne cell top (eq.symm ▸ cell)
  exact ⟨⟨top.first,top.next,trivial⟩,⟨top.last,top.prev,trivial⟩,by simpa using ne,
    row,hit,base_,nil_,src,trivial⟩

def popped (H : Rows 9) (node : ℕ) :=
  setField (setField (setField H node 1 .nil) node 8 .nil) node 2 (.scalar 0)
def unlink (H : Rows 9) (node base : ℕ) := setField (popped H node) base 6 .nil

theorem popped_read (top : Terminal H node i) (a : ℕ) (f : Fin 9) :
    FingerTree.Code.read (popped H node) a f =
      if a=node ∧ f=2 then some (.scalar 0) else
      if a=node ∧ (f=8 ∨ f=1) then some .nil else FingerTree.Code.read H a f := by
  obtain ⟨_,rd,_⟩ := Option.map_eq_some_iff.mp top.one
  have live : node∈H.keys := Finmap.mem_of_lookup_eq_some rd
  have l' : node∈(setField H node 1 .nil).keys := by rw [set_keys];exact live
  have l'' : node∈(setField (setField H node 1 .nil) node 8 .nil).keys :=
    by rw [set_keys];exact l'
  rw [popped,set_read l'',set_read l',set_read live]
  split_ifs <;> first | rfl | tauto

theorem unlink_read (cell : Occurrence H base node i) (top : Terminal H node i) (a : ℕ) (f : Fin 9) :
    FingerTree.Code.read (unlink H node base) a f =
      if a=base ∧ f=6 then some .nil else
      if a=node ∧ f=2 then some (.scalar 0) else
      if a=node ∧ (f=8 ∨ f=1) then some .nil else FingerTree.Code.read H a f := by
  obtain ⟨_,x⟩ := cell.baseRow
  obtain ⟨_,rd,_⟩ := Option.map_eq_some_iff.mp x
  have live : base∈(popped H node).keys :=
    by unfold popped;rw [set_keys,set_keys,set_keys];exact Finmap.mem_of_lookup_eq_some rd
  rw [unlink,set_read live,popped_read top]

theorem kept_base (top : Terminal H node i)
    (same : ∀a f,FingerTree.Code.read K a f =
      if a=base ∧ f=6 then some .nil else
      if a=node ∧ f=2 then some (.scalar 0) else
      if a=node ∧ (f=8 ∨ f=1) then some .nil else FingerTree.Code.read H a f) :
    ∀c, HasPayload H c → HasPayload K c := by
  intro c ok
  obtain ⟨ptr,v,rd,x,y⟩ := ok
  have ne : c.base≠node := by
    intro eq
    have link := top.first
    rw [←eq] at link
    simp [FingerTree.Code.read,rd,y] at link
  have x' : FingerTree.Code.read K c.base 0=some (.scalar c.point.1) := by
    rw [same];simp [FingerTree.Code.read,rd,x]
  obtain ⟨row,hit,xx⟩ := Option.map_eq_some_iff.mp x'
  refine ⟨by rw [same];simpa using ptr,_,hit,xx,?_⟩
  have yy := same c.base 1
  simpa [FingerTree.Code.read,hit,rd,ne,y] using yy

theorem terminal_cut (path : Vertical H base node i 0) (p : Point) :
    CountedLeaf.Cut H (unlink H node base) node [] [] ⟨i,base,p⟩ := by
  have cell := path.origin.1
  have top := Vertical.bottom path
  have pop := popped_read top
  have read_ := unlink_read cell top
  have saved : ∀c,HasPayload H c → HasPayload (popped H node) c := by
    intro c ok
    obtain ⟨ptr,v,rd,x,y⟩ := ok
    have ne : c.base≠node := by
      intro eq
      have link := top.first
      rw [←eq] at link
      simp [FingerTree.Code.read,rd,y] at link
    have hit : (popped H node).lookup c.base=some v := by
      unfold popped setField
      obtain ⟨r,lk,_⟩ := Option.map_eq_some_iff.mp top.one
      simp [lk,ne,Finmap.lookup_insert_of_ne,rd]
    exact ⟨by rw [pop];simpa using ptr,_,hit,x,y⟩
  have splice : CountedLeaf.Spliced H (popped H node) node [] [] ⟨i,base,p⟩ := by
    refine ⟨by simp [popped,set_keys],⟨⟨?_,trivial⟩,⟨?_,trivial⟩,by simp,trivial⟩,?_,saved,?_,?_⟩
    · rw [pop];simp [Merger.Physical.SourceSplice.nextAt]
    · rw [pop];simp [Merger.Physical.SourceSplice.nextAt]
    · simp [pop]
    · intro a f ne1 ne8 sep;rw [pop];split_ifs <;> first | rfl | tauto
    · intro a miss f;simp [pop,show a≠node from fun eq => miss (eq ▸ List.mem_cons_self)]
  refine ⟨⟨_,splice,rfl⟩,by simp [unlink,popped,set_keys],
    ⟨⟨?_,trivial⟩,⟨?_,trivial⟩,by simp,trivial⟩,?_,?_,kept_base top read_,?_,?_⟩
  · rw [read_];simp [Merger.Physical.SourceSplice.nextAt]
  · rw [read_];simp [Merger.Physical.SourceSplice.nextAt]
  · simp [read_]
  · simp [read_]
  · intro a f ne1 ne8 sep away;rw [read_];split_ifs <;> first | rfl | tauto
  · intro a miss f
    simp only [List.mem_cons,not_or] at miss
    rw [read_];split_ifs <;> first | rfl | tauto

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
