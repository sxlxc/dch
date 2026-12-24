module

public import DCH.Hull.ChartSlotWireMounted
import Mathlib.Tactic

/-! The two branch headers and both downward paths can be loaded from the current allocation. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

open Descent (Protected)
open Merger.Physical (Cell)
variable {S T : Finset Point} {l r child leaf root dir : ℕ}
  {base node : ℕ} {rows : List ℕ}


open Merger.Physical.SharedHandle.Alignment (Item addresses locate)
open Merger.Physical.SharedHandle.Creation (Ready)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload)

namespace Mounted
variable (q : Mounted H K d S T A B l r child leaf root)

theorem thread {xs : List Cell} {node}
    (src : Thread q.after_ node xs)
    (head : node∈q.issued.ownedRows) (cells : ∀i∈xs.map Cell.addr,i∈q.issued.ownedRows) :
    Thread K node xs := by
  have incl (i) (hi : i∈node::xs.map Cell.addr) : i∈q.issued.ownedRows :=
    (List.mem_cons.mp hi).elim (fun e => e.symm ▸ head) (cells _)
  have front := src.forward.copy (k:=K) (fun i hi => q.single _ (incl i hi) 1)
  refine ⟨front,src.backward.copy (fun i hi => q.single _ (incl i (by simpa using hi)) 8),
    src.unique,build_chain _ front.2 ?_⟩
  intro x hx
  have mem := cells _ (List.mem_map_of_mem hx)
  obtain ⟨ptr,coord⟩ := Merger.Physical.SourceSplice.Chain.hasPayload src.cells hx
  exact ⟨(q.single _ mem 0).trans ptr,Merger.Physical.SharedHandle.base_copy coord (q.coordinates coord)⟩

theorem lowerLevel :
    JoinLevel.Root K child q.fork.childDir l r q.fork.lower := by
  have live := q.header (i:=child) (by simp)
  exact ⟨(q.read _ live).trans q.issued.lowerLevel.data,
    q.thread q.issued.lowerLevel.level live (fun _ => q.lower)⟩

theorem parent :
    JoinLevel.Root K root q.fork.topDir child leaf q.fork.upper := by
  have live := q.header (i:=root) List.mem_cons_self
  exact ⟨(q.read _ live).trans q.issued.parent.data,
    q.thread q.issued.parent.level live (fun _ => q.upper)⟩

include q in
theorem extractor : JoinFork.EmptyLeaf K leaf :=
  ⟨(q.read _ (q.header (i:=leaf) (by simp))).trans q.issued.extractor.header⟩

end Mounted


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
