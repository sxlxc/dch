module

public import DCH.Hull.ChartSlotSoloComplete
import Mathlib.Tactic

/-! The lower Replace leaves the upper source table ready for the next call on the very same heap, even when both mergers hold the same visible points. -/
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

namespace Join
open Wire (Mounted)
variable {d : JoinDelete.Physical.Directory} {S T : Finset Point} {A B : List Cell}
  {l r child leaf root : ℕ} {side : Bool} {a : Descent.Machine}
  {fork : Mounted H K d S T A B l r child leaf root}
  (issued : Wire.Issued fork x p side J a)
  (outside : p∉(if side then S else T))
variable {G : Rows 9} {t : Descent.Machine}
open Merger.Physical.SharedHandle.Retained (read_live payload_old)

theorem Replaced.upper (res : Replaced fork x p side outside J a G t) :
    let c := fork.fork.upperCache
    Merger.Physical.SharedHandle.Creation.Ready ⟨c.retained.regs,G⟩
      (inputsAt false (S∪T) ∅) fork.fork.topDir c.l c.r c.a c.b c.entries := by
  let q := model res.issued outside
  have first := initial res.issued outside
  have post : Edited q J G := res.result.heap
  have second := res.issued.tables.high
  let low := fork.fork.lowerCache
  let high := fork.fork.upperCache
  have private_ : q.clear∈low.rows := List.mem_append_left _ (List.mem_append_left _ q.clear_mem)
  have sep (i) (hi : i∈high.rows) : i≠q.clear ∧ i∉q.es.map Item.addr := by
    exact ⟨fun eq => fork.fork.cacheSeparate private_ (eq ▸ hi),
      fun loc => fork.fork.cacheSeparate (List.mem_append_right _ loc) hi⟩
  have live (i) (hi : i∈high.rows) : i∈J.keys := by
    rw [res.issued.same]
    exact fork.upper_live hi
  refine Wire.ready_read (m:=⟨high.retained.regs,J⟩) second (fun i hi f _ _ _ => post.same _ (live _ hi) _
    (.inl (sep i hi).1) (.inl (sep i hi).2)) ?_
  intro c hc f hf
  obtain ⟨r,rd,_,y⟩ := (payload_old second hc).2
  have away : c.base≠q.clear := by
    intro same
    have head := Wire.thread_head (q.cut first)
    have num : FingerTree.Code.read J c.base 1=some (.scalar c.point.2) :=
      Option.map_eq_some_iff.mpr ⟨_,rd,y⟩
    rw [Wire.word] at head
    rw [same,head] at num
    cases eq : q.erased <;> rw [eq] at num <;> cases num
  exact post.same _ (Finmap.mem_of_lookup_eq_some rd) f (.inl away) (.inr (by omega))

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
