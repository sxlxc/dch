module

public import DCH.Hull.ChartSlotSoloNeighbors
import Mathlib.Tactic

/-! Read positions are determined by the existing adjacency and handle fields. On the right edge the surviving source and child headers supply the two guards. -/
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

open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}

namespace Entry
variable {slot : ℕ} (entry : Entry q d H node slot)

theorem neighbors (old : q.Ready H)
    (a : Segment q.siblings entry.left entry.right q.revealed)
    (b : Segment entry.Y entry.left entry.right q.revealed) :
    Neighbors q H node slot a.beforeWord a.initial b.initial := by
  refine ⟨entry.previous old a,guard q.keep a.right,guard entry.sibling b.right,?_,
    a.tail_ (q.thread old),b.tail_ entry.child⟩
  have next := entry.chain.neighbors.2
  rw [entry.here] at next
  have shape : entry.right=[] ∨ ∃z zs,entry.right=z::zs := by cases entry.right <;> simp
  rcases shape with right|⟨z,zs,right⟩
  · rw [right] at next
    have u := a.after_.trans (congrArg (List.map Cell.point) right)
    have v := b.after_.trans (congrArg (List.map Cell.point) right)
    rw [List.map_eq_nil_iff.mp u,List.map_eq_nil_iff.mp v]
    exact .inl ⟨next,old.directory.header _,entry.edge⟩
  · rw [right] at next
    have u := a.after_.trans (congrArg (List.map Cell.point) right)
    have v := b.after_.trans (congrArg (List.map Cell.point) right)
    have hz : z∈entry.right := by rw [right];exact List.mem_cons_self
    cases first : a.right with
    | nil => rw [first] at u;cases u
    | cons x xs =>
      rw [first] at u
      cases last : b.right with
      | nil => rw [last] at v;cases v
      | cons y ys =>
        rw [last] at v
        have hx : x∈q.siblings := by rw [a.order,first];exact List.mem_append_right _ List.mem_cons_self
        have hy : y∈entry.Y := by rw [b.order,last];exact List.mem_append_right _ List.mem_cons_self
        refine .inr ⟨z.addr,q.loc z.point,next,entry.names _ (List.mem_append_right _ (.tail _ hz)),
          ?_,entry.aligned_lower z hz y hy (List.cons.inj v).1⟩
        rw [←(List.cons.inj u).1]
        exact shell_ptr old hx

theorem opened (old : q.Ready H) (entry : Entry q d H node slot) :
    ∃stop tail X Y,Neighbors q H node slot stop (start X stop) (start Y tail) ∧
      Window q d H stop tail X Y ∧ (X.map Cell.point).reverse=q.revealed ∧
      ∀y∈Y,Belongs q H node y := by
  have chain := entry.before.symm
  rw [List.map_append,List.map_cons,entry.point] at chain
  have next := q.split chain
  obtain ⟨a⟩ := segment ((q.others old).trans next)
  obtain ⟨b⟩ := segment (entry.hull.trans next)
  exact ⟨a.beforeWord,b.beforeWord,a.part.reverse,b.part.reverse,entry.neighbors old a b,
    aligned old entry.child entry.bases a b,by rw [List.map_reverse,List.reverse_reverse,a.points],
    fun y hy => ⟨entry.sibling,entry.Y,entry.edge,entry.child,b.middle y hy⟩⟩

end Entry

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
