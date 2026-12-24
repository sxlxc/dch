module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreReserve
import Mathlib.Tactic

/-! The generated streams and station cycle meet every geometric and physical premise of the reuse-classification program. -/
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
variable {addr : Addresses} {cost : ℕ}
local notation "cells_" => (relocated φ manager.source d)
local notation "all_" => (addresses (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ)))
local notation "whole_" => (a₀.model.arc.main)
local notation "eds_" => (a₀.pending addr)

variable {j : Storage} {l : Plan manager false} {r : Plan manager true}
  {other : Addresses}

variable {u n : Storage}
local notation "endpoints_" => (GuardIndex.ends a₀.model.arc.main.certs a₀.model.arc.main.equalities)
local notation "head_" => (a₀.model.arc.high.point)

theorem Placed.heights (v : a₀.Placed φ addr j k) (base : Portal side_ φ h atlas)
    (mid : Portal side_ φ j atlas) (s : Seated a₀ φ j id eds_) (frame : Guide.Shield j k all_)
    (free : Isolated a₀ id h) (sites : a₀.Line addr h k) :
    Heights (v.directory mid s frame) := by
  refine ⟨⟨⟨fun z m => (sites.sample z m).column,
    fun z m off => sites.away z m (Rooms.footprint_live base.ready off),?_⟩,
    sites.next⟩,sites.sample⟩
  intro w m
  have r : Label.record w.p∈a₀.labels :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m))
  have b : Label.binding w.p∈a₀.labels := List.mem_append_right _ (List.mem_map_of_mem m)
  refine ⟨fun q hit g eq => free.fresh _ r ((congrArg (·∈h.keys) eq).mp (room_live base q hit g)),
    fun q hit g eq => free.fresh _ b ((congrArg (·∈h.keys) eq).mp (room_live base q hit g)),?_⟩
  intro p mp eq
  have sample : Label.sample p∈a₀.labels :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem mp)))
  exact nomatch free.unique _ b _ sample eq

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
