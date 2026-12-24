module

public import DCH.Hull.ChartSlotWirePrivate
public import DCH.Hull.ChartSlotWireSnapshot
import Mathlib.Tactic

/-! Relocate private occurrence anchors together with their exact public operand pointers. -/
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

open Lift (moved)
variable {q : Wire.Mounted H J d S T A B i j child leaf root} {U : Rows 9} {g : Names}

theorem Indexed.rename (stored : Indexed q) (old : Embeds g ∅ H U)
    (emb : Embeds g ∅ J K) : Indexed (q.rename old emb) := by
  refine ⟨?_,?low,?high,Lift.renamed_read emb stored.lower_empty,Lift.renamed_read emb stored.upper_empty⟩
  case low =>
    intro i hi
    change i∈[q.fork.childDir,q.fork.lowerCache.l,q.fork.lowerCache.r].map g at hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    exact Lift.renamed_read emb (stored.lower_zero _ ha)
  case high =>
    intro i hi
    change i∈[q.fork.topDir,q.fork.upperCache.l,q.fork.upperCache.r].map g at hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    exact Lift.renamed_read emb (stored.upper_zero _ ha)
  intro e x hx
  have src : x∈(Wire.pair q.fork.lowerCache.a q.fork.lowerCache.b e).map (moved g) := by
    cases e <;> exact hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp src
  obtain ⟨z,hz,pt,addr⟩ := stored.current e y hy
  refine ⟨moved g z,?_,pt,Lift.renamed_read emb addr⟩
  cases e <;> exact List.mem_map_of_mem (f:=moved g) hz

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
