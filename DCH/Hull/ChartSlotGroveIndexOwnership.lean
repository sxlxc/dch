module

public import DCH.Hull.ChartSlotGroveIndexDepot
public import DCH.Hull.ChartSlotGroveIndexLayout
import Mathlib.Tactic

/-! The returned cells are disjoint from the retained private merger cache. Every retained address already present at entry belongs to its original private frame. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open Merger.Physical.SharedHandle.Alignment (addresses locate Item)
open Merger.Physical.BridgeCode (publicFields)
open JoinDelete.Physical.ForkPath.Borrowed
variable {I : Merger.Inputs} {loc : Point → ℕ} {dir ll rr : ℕ}
  {P Q : List Vertex} {m : FingerTree.Code.Memory} {es : List Item}
  {side : Bool} {L skipped : List Point}

local notation "next_" => (I.replace side p L)

theorem occupied (run : Issued d s t dir ll rr A B es I side p L skipped loc)
    (initial : Merger.Physical.SharedHandle.Creation.Ready m I dir ll rr A B es)
    (front : t.reg 0=head X) (chain : Merger.Physical.Chain t.heap 1 X) :
    ∃P Q,Compact.Stored d dir ll rr P Q next_ loc t.heap ∧
      ∀i,Internal dir ll rr P Q next_ loc i →
        i∉X.map Merger.Physical.Cell.addr ∧ (i∈s.heap.keys → i∈owned dir ll rr A B es) := by
  obtain ⟨a,heap,out⟩ := run.outcome
  obtain ⟨P,Q,state,send,shells,old⟩ := out.resident
  obtain ⟨u,ys,saved,_,ptr,linked,_,_,away⟩ := send.contents
  refine ⟨P,Q,state,?_⟩
  intro i own
  refine ⟨?_,?_⟩
  · rw [Compact.same_ids chain linked (front.symm.trans ptr)]
    exact fun hit => away _ hit (cache_live saved own)
  intro live
  have before : i∈a.heap.keys := by simpa [heap,publicFields] using live
  rcases own with header|cells|⟨q,hq,rfl⟩
  · exact List.mem_append_left _ (List.mem_append_left _ header)
  · exact List.mem_append_left _ (List.mem_append_right _ (shells i cells before))
  obtain ⟨z,hz,eq⟩ := old q hq before
  obtain ⟨e,he,_,addr⟩ := initial.item (Compact.points_of_ready initial hz)
  rw [eq,←addr]
  exact List.mem_append_right _ (List.mem_map_of_mem he)

theorem order_unique {T : Merger.Inputs} {Q' P' : List Vertex}
    (one : Compact.Stored d dir ll rr P Q I loc H)
    (two : Compact.Stored d dir ll rr P' Q' T loc H) : P=P' ∧ Q=Q' := by
  obtain ⟨_,x⟩ := one.1.index
  obtain ⟨_,y⟩ := two.1.index
  exact ⟨same_cells x.roots.leftSource y.roots.leftSource,
    same_cells x.roots.rightSource y.roots.rightSource⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
