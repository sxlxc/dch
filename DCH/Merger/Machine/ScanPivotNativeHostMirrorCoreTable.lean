module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDouble
public import DCH.Merger.Machine.ReplaceDirectSpace
import Mathlib.Tactic

/-! Place both guard tables of the selected source on the relocated cells and charge them to the size of the manager. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Creation
open BridgeCode PaperReplace PaperReplace.Direct ClippedLookup Overlay ApplyShortcuts SpliceView
open HeapFrame (Names)
open scoped Classical

variable {h k : Storage} {i : ℕ} {I : Inputs} {d : Bool} {φ : Names} {manager : Direct.Active I}
local notation "initial_" => List.toFinset (Inputs.side I d)
open BridgeCode.Capture SharedHandle.Alignment TwoSource

namespace Plan
variable {a₀ : Plan manager d} {v₁ : MarkedVertex} {g₁ : CutGuard} {k₁ : Shortcut}
local notation "cuts_" => (a₀.model.G)
local notation "board_" => (a₀.proof.slab)
local notation "path_" => (UpperChain (discretize initial_ cuts_))
local notation "side_" => (manager.source)
local notation "foot_" => (footprint (φ manager.source.root) (φ manager.source.l) (φ manager.source.r)
  (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ)) (book φ side_))

variable {id : Map} {edges : Incidents} {atlas : Atlas I (relocated φ manager.source)}
local notation "pub_" => (locate (book φ side_))
local notation "atRoom_" => (fun p => roomsAt φ side_ p true)

open ReversePatch
abbrev Addresses := ReversePatch.Links.Ref → ℕ

def station (a : Plan manager d) (addr : Addresses) :
    SiteEnd (I.side (!d)).toFinset (I.side d).toFinset a.model.G → ℕ :=
  addr ∘ Spine.address a.model.arc.high.point

def pending (a : Plan manager d) (addr : Addresses) : Incidents :=
  fun p g => BridgeCode.name ((a.model.cache.regs.moving (p,g)).map addr)

abbrev Table (a : Plan manager d) (φ : Names) (addr : Addresses) (h k : Storage) (cost : ℕ) :=
  Guide.Double h k a.model.arc.main (I.side d) (a.station addr) (relocated φ manager.source d) cost

variable {addr : Addresses} {cost : ℕ}
local notation "cells_" => (relocated φ manager.source d)
local notation "all_" => (addresses (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ)))

theorem sub : (cells_).map Cell.addr⊆all_ := by
  intro i m
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  exact List.mem_map_of_mem (Retained.side_in (d:=d) mx)

theorem table_runs (a : Plan manager d) (addr : Addresses) (port : Portal side_ φ h atlas) :
    ∃k cost,Nonempty (a.Table φ addr h k cost) := by
  have ready := port.ready
  have inc : Increasing (I.side d) := (BaseChain.of_canonical (ready.legal.side_canonical d)).increasing
  have unique : ((cells_).map Cell.addr).Nodup := by
    have whole := ready.shells
    rw [Alignment.addresses,List.map_append] at whole
    cases d
    · exact (List.nodup_append.mp whole).1
    exact (List.nodup_append.mp whole).2.1
  exact Guide.double a.model.arc.main inc (a.station addr) unique (ready.side_points d)
    (fun _ m => Retained.read_live (Retained.payload_old ready (Retained.side_in (d:=d) m)).1)

theorem table_cost (v : a₀.Table φ addr h k cost) (ok : manager.Valid) :
    cost≤1508*(I.left.length+I.right.length)+150 ∧
    k.keys.card≤h.keys.card+26*(I.left.length+I.right.length)+2 := by
  have size := (a₀.chosen.correct ok).1.volume
  unfold ArchiveSpace.volume at size
  obtain ⟨time,space⟩ := v.bound
  have side : (I.side d).length≤I.left.length+I.right.length := by cases d <;> simp [Inputs.side]
  constructor <;> omega

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
