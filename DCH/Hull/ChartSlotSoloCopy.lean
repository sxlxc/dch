module

public import DCH.Hull.ChartSlotSoloSurvive
import Mathlib.Tactic

/-! The second call preserves the old arena outside the terminal cut. Transfer occurrences and counted ancestors through that exact region, including portal ownership and locator links. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

open Merger.Physical (Extends)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {W : Rows 9} {a b root slot leaf last : ℕ} {u : Descent.Machine}
  {d : JoinDelete.Physical.Directory}
  (ext : Extends H K) (sent : Descent.Sent d p K J root slot n u)
  (carry : ∀i∈H.keys,∀f,FingerTree.Code.read W i f=FingerTree.Code.read J i f)

include ext sent carry

theorem copy_occ (old : Occurrence H b a i) : Occurrence W b a i := by
  have mid := sent.keeps _ _ _ ((Above.extend ext).occurrence old)
  have at_ := carry i (read_live old.level)
  obtain ⟨x,hx⟩ := old.baseRow
  obtain ⟨v,next,no⟩ := mid.next
  exact ⟨⟨x,(carry b (read_live hx) _).trans ((sent.fixed (by decide)).trans
    (Merger.Physical.SourceSplice.Extends.read ext hx))⟩,
    (at_ 0).trans mid.payload,⟨v,(at_ 1).trans next,no⟩,(at_ 2).trans mid.level⟩

theorem copy_top (old : Ancestor H a) (current : Ancestor J a) : Ancestor W a := by
  obtain ⟨i,b,first,occ⟩ := old.first
  have rd := Merger.Physical.SourceSplice.Extends.read ext first
  obtain ⟨j,c,actual,here⟩ := current.first
  obtain ⟨amount,count⟩ := current.count
  have fixed := carry a (read_live first)
  have kept : FingerTree.Code.read J a 1=some (.ptr i) := by
    obtain ⟨_,leaf,last,_,change,installed,out,_⟩ := sent.result
    have end_ := installed.bottom
    have read_ := Descent.unlink_read end_.origin.1 (Descent.Vertical.bottom end_) a 1
    rw [out.updated,read_,change.same _ _ (by decide),rd] at actual ⊢
    split_ifs at actual ⊢ <;> first | rfl | cases actual
  exact ⟨⟨i,b,(fixed 1).trans kept,copy_occ ext sent carry occ⟩,⟨amount,(fixed 2).trans count⟩⟩

theorem copy_portal (old : Ancestor H a)
    (portal : Portal H a i j) : Portal W a i j := by
  obtain ⟨loc,dir,c,x,side,handle,node,back,base,coord,down⟩ := portal
  have at_ := carry a (read_live node)
  have same {i f v} (rd : FingerTree.Code.read H i f=some v) (hf : f=0 ∨ f=3 ∨ f=5) :
      FingerTree.Code.read W i f=some v :=
    (carry i (read_live rd) _).trans ((sent.fixed hf).trans (Merger.Physical.SourceSplice.Extends.read ext rd))
  have back_ : FingerTree.Code.read J loc 8=some (.ptr dir) := by
    obtain ⟨_,leaf,last,_,change,installed,out,_⟩ := sent.result
    have end_ := installed.bottom
    have bottom := Descent.Vertical.bottom end_
    have sep : loc≠leaf := by
      intro eq
      have h := Merger.Physical.SourceSplice.Extends.read ext base
      rw [eq,←change.same _ _ (by decide),bottom.empty] at h;cases h
    rw [out.updated,Descent.unlink_read end_.origin.1 bottom,change.same _ _ (by decide)]
    simpa [sep] using Merger.Physical.SourceSplice.Extends.read ext back
  exact ⟨loc,dir,c,x,side,same handle (by decide),same node (by decide),
    (carry _ (read_live back) _).trans back_,same base (by decide),same coord (by decide),
    (at_ _).trans ((sent.edge ((Above.extend ext).ancestor old) (by cases side <;> decide)).trans
      (Merger.Physical.SourceSplice.Extends.read ext down))⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
