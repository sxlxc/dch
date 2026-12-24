module

public import DCH.Hull.ChartSlotWireMappedOwners
import Mathlib.Tactic

/-! Packed allocation preserves the merger state required at the next Replace. -/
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


open Merger.Physical.SharedHandle
open Merger.Physical.SharedHandle.Alignment
open Merger.Physical.SharedHandle.Creation (headers markWord)
open Lift (moved renamed_read renamed_thread)
variable {g : Names} {es : List Item} {I : Merger.Inputs} {p : Point}
  {regs : FingerTree.Code.Registers}

def mappedRegs (g : Names) (regs : FingerTree.Code.Registers) :=
  HeapFrame.word g ∘ regs

theorem names_reserved (g : Names)
    (src : Creation.Reserved dir l r A B) :
    Creation.Reserved (g dir) (g l) (g r) (A.map (moved g)) (B.map (moved g)) := by
  rw [Creation.Reserved,shellAddrs,←List.map_append,baseAddrs,←List.map_append]
  exact List.disjoint_map g.injective src

theorem names_ready (emb : Embeds g ∅ H K)
    (old : Creation.Ready ⟨regs,H⟩ I dir l r A B es) :
    Creation.Ready ⟨mappedRegs g regs,K⟩ I (g dir) (g l) (g r)
      (A.map (moved g)) (B.map (moved g)) (es.map (mapped g)) := by
  have nodup := old.points
  have start : regs 9=.ptr dir := old.roots.current
  refine ⟨old.legal,
    ⟨congrArg (HeapFrame.word g) start,renamed_read emb old.roots.leftHeader,
      renamed_read emb old.roots.rightHeader,
      renamed_thread emb old.roots.leftSource,renamed_thread emb old.roots.rightSource⟩,
    names_dir emb old.directory,?_,?_,?_,?_,?_,?_,?_,names_reserved g old.reserved,?_,?_⟩
  · rw [List.map_map];exact old.left
  · rw [List.map_map];exact old.right
  · rw [shellAddrs];exact old.shells.map g.injective
  · rw [handleAddrs];exact old.handles.map g.injective
  · rw [points];exact nodup
  · intro side
    rw [origins,old.side]
    cases side <;> rfl
  · intro e he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨b,facts⟩,back,ptr,mark⟩ := old.refs _ hz
    rw [primary,names_mark g I.visible nodup hz]
    exact ⟨⟨g b,names_valid emb facts⟩,names_links emb back,
      renamed_read emb ptr,renamed_read emb mark⟩
  · rw [handleAddrs,shellAddrs]
    exact List.disjoint_map g.injective old.separate
  · intro e he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    obtain ⟨u,v,w⟩ := old.privateHeaders _ hz
    exact ⟨fun eq => u (g.injective eq),fun eq => v (g.injective eq),fun eq => w (g.injective eq)⟩


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
