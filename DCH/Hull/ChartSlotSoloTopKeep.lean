module

public import DCH.Hull.ChartSlotSoloTopSplice
import Mathlib.Tactic

/-! The private source chain and the packet for that chain survive linking the active occurrences and updating the hull count. -/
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

namespace Upper
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}
open Merger.Physical (head)
open Merger.Physical.SourceSplice (HasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {dir l r : ℕ} {pre post xs : List Cell}

open Merger.Physical.SourceSplice (build_chain)
variable {L R : List Cell} {zs : List Promotion}

def scope (node : ℕ) (xs : List Cell) := node::xs.map Cell.addr

structure Layout (H : Rows 9) (root l : ℕ) (pre post L R : List Cell)
    (x y : Cell) (zs : List Promotion) : Prop where
  data : Counted H root (pre++x::post)
  source : Thread H l (L++y::R)
  apart : (scope root (pre++x::post)).Disjoint (scope l (L++y::R))
  prior : ∀i∈scope root (pre++x::post)++scope l (L++y::R),
    i∉zs.map Promotion.slot++zs.map Promotion.shell

theorem prepared_top (ok : Prepared H K node dir zs) (c) (hc : c∈above zs) :
    ∃a,FingerTree.Code.read K c.addr 3=some (.ptr a) := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  exact ⟨_,(ok.issued _ hz).loc⟩

theorem prepared_shell (ok : Prepared H K node dir zs) (c) (hc : c∈aside zs) :
    ∃a,FingerTree.Code.read K c.addr 3=some (.ptr a) := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  exact ⟨_,(ok.issued _ hz).tag⟩

theorem slots : (above zs).map Cell.addr=zs.map Promotion.slot := by
  rw [above,List.map_map];rfl

theorem shells : (aside zs).map Cell.addr=zs.map Promotion.shell := by
  rw [aside,List.map_map];rfl

theorem Layout.right (src : Layout J node l pre post L R x y zs)
    (ok : Prepared H J node dir zs) (upd : Patch.Installed J K node pre post (above zs) x) :
    Thread K l (L++y::R) ∧ Merger.Physical.Chain K 1 (aside zs) ∧
      ∀c∈aside zs,∃a,FingerTree.Code.read K c.addr 3=some (.ptr a) := by
  have fixed {i} (hi : i∈scope l (L++y::R)) (f) := upd.away i (fun h => src.apart h hi)
    (by rw [slots];intro h;exact src.prior _ (List.mem_append_right _ hi) (List.mem_append_left _ h)) f
  have fresh {i} (hi : i∈(aside zs).map Cell.addr) (f) :
      FingerTree.Code.read K i f=FingerTree.Code.read J i f := by
    rw [shells] at hi
    exact upd.away i (fun h => src.prior i (List.mem_append_left _ h) (List.mem_append_right _ hi))
      (by rw [slots];intro h;exact ok.apart.1 h (List.mem_append_left _ hi)) f
  have front := src.source.forward.copy (fun _ hi => fixed hi _)
  have thread : Thread K l (L++y::R) := by
    refine ⟨front,src.source.backward.copy (fun _ hi => fixed (by simpa only [scope,List.mem_cons,List.mem_reverse] using hi) _),
      src.source.unique,build_chain _ front.2 ?_⟩
    intro c hc
    have cell := Merger.Physical.SourceSplice.Chain.hasPayload src.source.cells hc
    exact ⟨(fixed (.tail _ (List.mem_map_of_mem hc)) _).trans cell.1,
      Merger.Physical.SharedHandle.base_copy cell.2 (upd.base src.data.chain ok.upper cell.2)⟩
  have copied := (Merger.Physical.SourceSplice.chain_fields ok.left).copy (fun _ hi => fresh hi _)
  refine ⟨thread,build_chain _ copied ?_,?_⟩
  · intro c hc
    have cell := Merger.Physical.SourceSplice.Chain.hasPayload ok.left hc
    exact ⟨(fresh (List.mem_map_of_mem hc) _).trans cell.1,
      Merger.Physical.SharedHandle.base_copy cell.2 (upd.base src.data.chain ok.upper cell.2)⟩
  intro c hc
  obtain ⟨a,read_⟩ := prepared_shell ok c hc
  exact ⟨a,(fresh (List.mem_map_of_mem hc) _).trans read_⟩

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
