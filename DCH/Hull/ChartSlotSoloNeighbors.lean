module

public import DCH.Hull.ChartSlotSoloInterval
import Mathlib.Tactic

/-! The old union cell of a visible singleton gives a private source predecessor and a pair of right-hand guards, even if one or both neighbors are absent. -/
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

def otherField (right : Bool) := Merger.Physical.SharedHandle.side (!right)

structure Entry (q : Model) (d : JoinDelete.Physical.Directory) (H : Rows 9) (node slot : ℕ) where
  Y : List Cell
  sibling : ℕ
  child : Thread H sibling Y
  hull : Y.map Cell.point=q.after_
  bases : ∀y∈Y,y.base=d.base y.point
  edge : FingerTree.Code.read H node (otherField q.right)=some (.ptr sibling)
  left : List Cell
  right : List Cell
  old : Cell
  here : old.addr=slot
  point : old.point=q.p
  chain : Thread H node (left++old::right)
  before : (left++old::right).map Cell.point=q.before
  names : ∀x∈left++old::right,FingerTree.Code.read H x.addr 3=some (.ptr (q.loc x.point))
  down : ∀x∈left++right,∃y∈Y,y.point=x.point ∧ FingerTree.Code.read H x.addr 5=some (.ptr y.addr)

structure Neighbors (q : Model) (H : Rows 9) (node slot : ℕ) (stop w v : Word) : Prop where
  previous :
    (FingerTree.Code.read H slot 8=some .nil ∧ stop=.nil) ∨
    ∃a handle,FingerTree.Code.read H slot 8=some (.ptr a) ∧
      FingerTree.Code.read H a 3=some (.ptr handle) ∧
      FingerTree.Code.read H handle (otherField q.right)=some stop
  next : ∃i j,
    ((FingerTree.Code.read H slot 1=some .nil ∧
      FingerTree.Code.read H q.dir (otherField q.right)=some (.ptr i) ∧
      FingerTree.Code.read H node (otherField q.right)=some (.ptr j)) ∨
      ∃a handle,FingerTree.Code.read H slot 1=some (.ptr a) ∧
        FingerTree.Code.read H a 3=some (.ptr handle) ∧
        FingerTree.Code.read H handle (otherField q.right)=some (.ptr i) ∧
        FingerTree.Code.read H a 5=some (.ptr j)) ∧
    FingerTree.Code.read H i 8=some w ∧ FingerTree.Code.read H j 8=some v

theorem shell_ptr (old : q.Ready H) (mem : x∈q.siblings) :
    FingerTree.Code.read H (q.loc x.point) (otherField q.right)=some (.ptr x.addr) := by
  obtain ⟨e,he,occ,_,eq⟩ := Model.indexed old mem
  obtain ⟨_,valid⟩ := (old.refs _ (Model.kept.mp he).1).1
  rw [eq,otherField,valid.shell,occ];rfl

namespace Entry
variable {slot : ℕ} (entry : Entry q d H node slot)

theorem previous (old : q.Ready H) (a : Segment q.siblings entry.left entry.right q.revealed) :
    (FingerTree.Code.read H slot 8=some .nil ∧ a.beforeWord=.nil) ∨
    ∃x handle,FingerTree.Code.read H slot 8=some (.ptr x) ∧
      FingerTree.Code.read H x 3=some (.ptr handle) ∧
      FingerTree.Code.read H handle (otherField q.right)=some a.beforeWord := by
  have prev := entry.chain.neighbors.1
  rw [entry.here,←start_reverse] at prev
  have eq := congrArg List.reverse a.before
  rw [←List.map_reverse,←List.map_reverse] at eq
  cases hl : entry.left.reverse with
  | nil =>
    rw [hl] at prev eq
    have empty := List.map_eq_nil_iff.mp eq
    exact .inl ⟨prev,by rw [Segment.beforeWord,empty];rfl⟩
  | cons z zs =>
    rw [hl] at prev eq
    have hz : z∈entry.left := List.mem_reverse.mp (by rw [hl];exact List.mem_cons_self)
    cases h : a.left.reverse with
    | nil => rw [h] at eq;cases eq
    | cons x xs =>
      rw [h] at eq
      have pt := (List.cons.inj eq).1
      have mem : x∈q.siblings := by
        rw [a.order]
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_reverse.mp (by rw [h];exact List.mem_cons_self)))
      refine .inr ⟨z.addr,q.loc z.point,prev,entry.names z (List.mem_append_left _ hz),?_⟩
      rw [Segment.beforeWord,h,←pt];exact shell_ptr old mem

theorem aligned_lower (x : Cell) (hx : x∈entry.right) (y : Cell)
    (hy : y∈entry.Y) (pt : y.point=x.point) :
    FingerTree.Code.read H x.addr 5=some (.ptr y.addr) := by
  obtain ⟨z,hz,same,below⟩ := entry.down x (List.mem_append_right _ hx)
  have nd : (entry.Y.map Cell.point).Nodup := by
    rw [entry.hull,Model.after_]
    exact (upperChain_increasing _).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  have eq := List.inj_on_of_nodup_map nd hz hy (same.trans pt.symm)
  exact eq ▸ below

end Entry

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
