module

public import DCH.Hull.ChartSlotGroveBothReports
import Mathlib.Tactic

/-! A visible handle from either returned merger points to the correct directory and a coordinate base. It cannot coincide with a reported shell, including a shell freshly allocated in this call. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
open PointerMachine Merger Merger.Physical Merger.Physical.BridgeCode FingerTree.Code
open Merger.Physical.SourceSplice
open scoped Classical

variable {h k : Storage} {w : Word} {ids xs : List ℕ}

open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete.Physical.ExtractorMove (Local)
open Merger.Physical.SharedHandle.Alignment (locate Item)
open Merger.Physical.SharedHandle.Creation (Ready)
open JoinDelete.Physical.ForkPath (Packet)
open JoinDelete.Physical.ForkPath.Borrowed.Compact
variable {D : JoinDelete.Physical.Directory} {s t : Store 16 9}
    {m : FingerTree.Code.Memory} {dir l r i : ℕ} {A B : List Cell} {es : List Item}
    {I : Inputs} {p : Point} {d : Bool} {L : List Point} {loc : Point → ℕ}



variable {skipped : List Point} {q : Point} {X : List Cell}

structure MarkedHandle (H : Storage) (i dir : ℕ) (q : Point) : Prop where
  parent : FingerTree.Code.read H i 8=some (.ptr dir)
  here : FingerTree.Code.read H i 2=some (.ptr i)
  payload : ∃b,FingerTree.Code.read H i 0=some (.ptr b) ∧ FingerTree.Code.read H b 0=some (.scalar q.1) ∧
    FingerTree.Code.read H b 1=some (.scalar q.2)

theorem marked_of_stored (saved : Compact.Stored D dir l r A B I loc h) (visible : q∈I.visible) :
    MarkedHandle h (loc q) dir q := by
  obtain ⟨_,idx⟩ := saved.1.index
  have mem : q∈(A++B).map Cell.point := by
    rw [List.map_append,idx.left,idx.right]
    exact List.mem_append.mpr ((Finset.mem_union.mp
      (upperVertices_subset _ (mem_upperChain.mp visible))).imp List.mem_toFinset.mp List.mem_toFinset.mp)
  obtain ⟨⟨b,valid⟩,_,back,mark⟩ := idx.refs q mem
  rw [ite_eq_left visible] at mark
  obtain ⟨side,y,owner,base⟩ := valid.owned
  obtain ⟨point,_,v,rd,xx,yy⟩ := valid.rows _ _ owner
  rw [point] at xx yy
  rw [base] at rd
  exact ⟨back,mark,b,valid.primary,Option.map_eq_some_iff.mpr ⟨_,rd,xx⟩,
    Option.map_eq_some_iff.mpr ⟨_,rd,yy⟩⟩

theorem Issued.handle (run : Issued D s t dir l r A B es I d p L skipped loc)
    (initial : SharedHandle.Creation.Ready m I dir l r A B es)
    (visible : q∈(I.replace d p L).visible)
    (front : t.reg 0=head X) (chain : Merger.Physical.Chain t.heap 1 X) :
    MarkedHandle t.heap (loc q) dir q ∧ loc q∉X.map Cell.addr ∧
      (loc q∈s.heap.keys → loc q∈JoinDelete.Physical.ForkPath.Borrowed.owned dir l r A B es) := by
  obtain ⟨a,heap,out⟩ := run.outcome
  obtain ⟨_,_,state,send,_,old⟩ := out.resident
  obtain ⟨u,ys,saved,_,ptr,linked,_,_,away⟩ := send.contents
  refine ⟨marked_of_stored state visible,?_,?_⟩
  · rw [same_ids chain linked (front.symm.trans ptr)]
    intro hit
    exact away _ hit (SharedHandle.Retained.read_live (marked_of_stored saved visible).parent)
  intro live
  have before : loc q∈a.heap.keys := by simpa [heap,publicFields] using live
  obtain ⟨z,hz,eq⟩ := old q (upperVertices_subset _ (mem_upperChain.mp visible)) before
  obtain ⟨e,he,_,addr⟩ := initial.item (points_of_ready initial hz)
  rw [eq,←addr]
  exact List.mem_append_right _ (List.mem_map_of_mem he)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
