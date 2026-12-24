module

public import DCH.Hull.ChartSlotSoloCopy
import Mathlib.Tactic

/-! Every path to another live leaf survives. The child thread selected by a promotion is unique, so its address is a member of the represented sibling. -/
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

include ext sent carry in
theorem copy_path {k} (old : Vertical H b a i k) (other : b≠d.base p) : Vertical W b a i k := by
  induction old with
  | @leaf node i occ top bottom =>
    have mid : Vertical J b node i 0 := sent_path sent
      ((Above.extend ext).path (.leaf occ top bottom)) other
    have stop := Descent.Vertical.bottom mid
    have slot_ := carry i (read_live occ.level)
    have header := carry node (read_live bottom.first)
    exact .leaf (copy_occ ext sent carry occ) (copy_top ext sent carry top mid.origin.2)
      ⟨(slot_ _).trans stop.end_,(slot_ _).trans stop.next,(slot_ _).trans stop.prev,
        (header _).trans stop.first,(header _).trans stop.last,(header _).trans stop.one,
        (header _).trans stop.empty⟩
  | @push node i j child m occ top link portal below ih =>
    have mid : Vertical J b node i (m+1) := sent_path sent
      ((Above.extend ext).path (.push occ top link portal below)) other
    exact .push (copy_occ ext sent carry occ) (copy_top ext sent carry top mid.origin.2)
      ((carry i (read_live link) _).trans ((sent.fixed (by decide)).trans
        (Merger.Physical.SourceSplice.Extends.read ext link))) (copy_portal ext sent carry top portal) ih

open Merger.Physical.SourceSplice (Links nextAt)

theorem next_unique {X Y : List ℕ}
    (l : Links H 1 (i::X) .nil) (r : Links H 1 (i::Y) .nil) : X=Y := by
  induction X generalizing i Y with
  | nil =>
    have e := Option.some.inj (l.1.symm.trans r.1)
    cases Y with
    | nil => rfl
    | cons => cases e
  | cons x X ih =>
    have e := Option.some.inj (l.1.symm.trans r.1)
    cases Y with
    | nil => cases e
    | cons y Y =>
      have same : x=y := Word.ptr.inj e
      subst y
      exact congrArg (List.cons x) (ih l.2 r.2)

theorem belongs_addr {Y : List Cell}
    (mem : Belongs q H a x)
    (ptr : FingerTree.Code.read H a (otherField q.right)=some (.ptr i))
    (list : Thread H i Y) : x.addr∈Y.map Cell.addr := by
  obtain ⟨node,X,edge,thread,hit⟩ := mem
  have eq := Word.ptr.inj (Option.some.inj (edge.symm.trans ptr))
  subst node
  rw [next_unique list.forward thread.forward]
  exact List.mem_map_of_mem hit

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
