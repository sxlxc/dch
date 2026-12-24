module

public import DCH.Hull.ChartSlotSoloTopFull
import Mathlib.Tactic

/-! A terminal cut preserves every vertical path whose base belongs to a different point, including paths in the untouched sibling. -/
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

variable {a b root slot leaf last : ℕ} {u : Descent.Machine}
  {d : JoinDelete.Physical.Directory}

theorem kept_occurrence (cell : Occurrence H b leaf last) (end_ : Terminal H leaf last)
    (occ : Occurrence H a n i) : Occurrence (Descent.unlink H leaf b) a n i := by
  have apart : i≠leaf := fun e => Descent.payload_ne cell end_ (e ▸ occ)
  obtain ⟨x,coord⟩ := occ.baseRow
  obtain ⟨v,row,ne⟩ := occ.next
  exact ⟨⟨_,by simpa [Descent.unlink_read cell end_] using coord⟩,
    by simpa [Descent.unlink_read cell end_] using occ.payload,
    ⟨v,by simpa [Descent.unlink_read cell end_,apart] using row,ne⟩,
    by simpa [Descent.unlink_read cell end_,apart] using occ.level⟩

theorem kept_ancestor (cell : Occurrence H b leaf last) (end_ : Terminal H leaf last)
    (top : Ancestor H n) (off : n≠leaf) : Ancestor (Descent.unlink H leaf b) n := by
  obtain ⟨i,c,addr,occ⟩ := top.first
  obtain ⟨k,count⟩ := top.count
  exact ⟨⟨i,c,by simpa [Descent.unlink_read cell end_,off] using addr,kept_occurrence cell end_ occ⟩,
    ⟨k,by simpa [Descent.unlink_read cell end_,off] using count⟩⟩

theorem kept_path (cell : Occurrence H b leaf last) (end_ : Terminal H leaf last)
    (path : Vertical H a root slot n) (other : a≠b) :
    Vertical (Descent.unlink H leaf b) a root slot n := by
  induction path with
  | @leaf node i occ top bot =>
    have ne : i≠leaf := fun e => Descent.payload_ne cell end_ (e ▸ occ)
    have off : node≠leaf := by
      intro e
      have hd := bot.first
      rw [e,end_.first] at hd
      have eq := Word.ptr.inj (Option.some.inj hd)
      have ptr := occ.payload
      rw [←eq,cell.payload] at ptr
      exact other (Word.ptr.inj (Option.some.inj ptr.symm))
    exact .leaf (kept_occurrence cell end_ occ) (kept_ancestor cell end_ top off)
      ⟨by simpa [Descent.unlink_read cell end_] using bot.end_,
        by simpa [Descent.unlink_read cell end_,ne] using bot.next,
        by simpa [Descent.unlink_read cell end_,ne] using bot.prev,
        by simpa [Descent.unlink_read cell end_,off] using bot.first,
        by simpa [Descent.unlink_read cell end_,off] using bot.last,
        by simpa [Descent.unlink_read cell end_,off] using bot.one,
        by simpa [Descent.unlink_read cell end_] using bot.empty⟩
  | @push node i j child k occ top link portal below ih =>
    obtain ⟨loc,dir,c,x,side,handle,root_,back,base,coord,down⟩ := portal
    have off : node≠leaf := by intro e;rw [e,end_.empty] at root_;cases root_
    have ne : loc≠leaf := by intro e;rw [e,end_.empty] at base;cases base
    refine .push (kept_occurrence cell end_ occ) (kept_ancestor cell end_ top off)
      (by simpa [Descent.unlink_read cell end_] using link)
      ⟨loc,dir,c,x,side,?_,?_,?_,?_,?_,?_⟩ ih
    · simpa [Descent.unlink_read cell end_] using handle
    · simpa [Descent.unlink_read cell end_] using root_
    · simpa [Descent.unlink_read cell end_,ne] using back
    · simpa [Descent.unlink_read cell end_] using base
    · simpa [Descent.unlink_read cell end_] using coord
    · cases side <;> simpa [Descent.unlink_read cell end_] using down

theorem sent_path {k} (sent : Descent.Sent d p H K root slot n u)
    (path : Vertical H a i j k) (other : a≠d.base p) : Vertical K a i j k := by
  obtain ⟨_,_,_,_,change,installed,out,_⟩ := sent.result
  have term := installed.bottom
  rw [out.updated]
  exact kept_path term.origin.1 (Descent.Vertical.bottom term) (change.path path) other

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
