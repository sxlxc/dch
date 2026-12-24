module

public import DCH.Hull.ChartSlotSoloCommit
import Mathlib.Tactic

/-! A proof-only split of an existing thread at the exact visible report. The two endpoints are reached from the public neighbors or the existing header. No list split is executed. -/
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

structure Segment (xs L R : List Cell) (ps : List Point) where
  left : List Cell
  part : List Cell
  right : List Cell
  order : xs=left++part++right
  before : left.map Cell.point=L.map Cell.point
  points : part.map Cell.point=ps
  after_ : right.map Cell.point=R.map Cell.point

open Merger.Physical.SourceSplice (ptr lastAddr reverseLast links_append nextAt_append)
variable {L R A B : List Cell}

theorem segment (same : X.map Cell.point=L.map Cell.point++ps++R.map Cell.point) :
    Nonempty (Segment X L R ps) := by
  obtain ⟨xs,right,eq₁,pre,last⟩ := List.map_eq_append_iff.mp same
  obtain ⟨left,part,eq₂,first,mid⟩ := List.map_eq_append_iff.mp pre
  exact ⟨left,part,right,by rw [eq₁,eq₂],first,mid,last⟩

theorem start_append : start (X++Y) w=start X (start Y w) := by
  rw [start,List.map_append,nextAt_append];rfl

theorem start_reverse : start X.reverse .nil=ptr (lastAddr X) := by
  rw [start,List.map_reverse,reverseLast]

def guard (root : ℕ) (R : List Cell) :=
  match R with
  | [] => root
  | x::_ => x.addr

namespace Segment
variable (a : Segment X L R ps)

def beforeWord := start a.left.reverse .nil
def initial := start a.part.reverse a.beforeWord

theorem tail_ (h : Thread H node X) :
    FingerTree.Code.read H (guard node a.right) 8=some a.initial := by
  rw [a.order] at h
  have eq : a.initial=ptr (lastAddr (a.left++a.part)) := by
    rw [initial,beforeWord,←start_append,←List.reverse_append,start_reverse]
  rw [eq]
  cases right : a.right with
  | nil =>
    rw [right,List.append_nil] at h
    exact h.backward.1.trans (congrArg some (reverseLast _))
  | cons x xs =>
    rw [right] at h
    exact h.neighbors.1

theorem window (h : Thread H node X) :
    Links H 8 (a.part.reverse.map Cell.addr) a.beforeWord := by
  rw [a.order] at h
  have links : Links H 8 ((a.right.map Cell.addr).reverse++
      (a.part.reverse.map Cell.addr)++(a.left.reverse.map Cell.addr)) .nil := by
    simpa [List.reverse_append,List.append_assoc] using h.backward.2
  rw [List.append_assoc] at links
  exact ((links_append ..).mp ((links_append ..).mp links).2).1

theorem outside (h : Thread H node X) : ∀x∈a.part.reverse,Word.ptr x.addr≠a.beforeWord := by
  have unique := h.unique
  rw [a.order,List.map_append,List.map_append] at unique
  have dis := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp unique).2).1).2.2
  intro x hx
  rw [beforeWord]
  have mem : x.addr∈a.part.map Cell.addr := List.mem_map_of_mem (List.mem_reverse.mp hx)
  cases eq : a.left.reverse with
  | nil => exact by simp [start,nextAt]
  | cons y ys =>
    have hit : y.addr∈a.left.map Cell.addr := List.mem_map_of_mem
      (List.mem_reverse.mp (by rw [eq];exact List.mem_cons_self))
    exact fun same => dis _ hit _ mem (Word.ptr.inj same.symm)

theorem middle (x) (mem : x∈a.part.reverse) : x∈X := by
  rw [a.order];exact List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mp mem))

end Segment

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
