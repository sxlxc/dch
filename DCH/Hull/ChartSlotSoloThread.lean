module

public import DCH.Hull.ChartSlotSoloReplace
import Mathlib.Tactic

/-! The terminal unlink preserves the actual parent and sibling threads, including both search endpoints, all caller coordinates and every downward link. -/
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

open Merger.Physical.SourceSplice (build_chain)
variable {d : JoinDelete.Physical.Directory} {a root node : ℕ}
  {X : List Cell} {t : Descent.Machine}

theorem terminal_away (src : Thread H node X) (leaf : Thread H a [⟨i,d.base p,p⟩])
    (off : ∀x∈X,x.point≠p) : node≠a := by
  intro eq
  subst a
  have hd := Option.some.inj ((Wire.thread_head src).symm.trans (Wire.thread_head leaf))
  cases X with
  | nil => cases hd
  | cons x xs =>
    have addr : x.addr=i := Word.ptr.inj hd
    have ptr : FingerTree.Code.read H i 0=some (.ptr (d.base p)) :=
      (Merger.Physical.SourceSplice.Chain.hasPayload leaf.cells List.mem_cons_self).1
    have st := (Merger.Physical.SourceSplice.Chain.hasPayload src.cells List.mem_cons_self).1
    rw [addr] at st
    exact off x List.mem_cons_self (Wire.equal_point src.cells leaf.cells
      (Word.ptr.inj (Option.some.inj (st.symm.trans ptr))))

theorem thread_after (sent : Descent.Sent d p H K root i n t) (src : Thread H node X)
    (off : (∃k,FingerTree.Code.read H node 0=some (.ptr k)) ∨ ∀x∈X,x.point≠p) :
    Thread K node X := by
  obtain ⟨J,a,last,_,change,installed,out,_⟩ := sent.result
  have mid_ : Thread J node X := Merger.Physical.VisibleFlags.Thread.copy src
    (fun i f h => change.same i f (by omega))
  have term := installed.bottom
  have stop := Descent.Vertical.bottom term
  have ne : node≠a := by
    rcases off with ⟨k,h⟩|h
    · intro eq
      rw [eq,←change.same _ _ (by decide),stop.empty] at h
      cases h
    · exact terminal_away mid_ out.source h
  have keep (i) (hi : i∈node::X.map Cell.addr) (f : Fin 9) (hf : f=1 ∨ f=8) :
      FingerTree.Code.read K i f=FingerTree.Code.read J i f := by
    have sep : i≠a := by
      rcases List.mem_cons.mp hi with rfl | hx
      · exact ne
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hx
      have ptr := (Merger.Physical.SourceSplice.Chain.hasPayload mid_.cells mem).1
      intro eq;rw [eq,stop.empty] at ptr;cases ptr
    rw [out.updated,Descent.unlink_read term.origin.1 stop]
    rcases hf with rfl|rfl <;> simp [sep]
  have front := mid_.forward.copy (fun i hi => keep i hi 1 (by decide))
  exact ⟨front,mid_.backward.copy (fun i hi => keep _ (by simpa using hi) 8 (by decide)),
    mid_.unique,build_chain _ front.2 (fun _ h => out.cut.payload _
      (Merger.Physical.SourceSplice.Chain.hasPayload mid_.cells h))⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
