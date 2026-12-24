module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBackAttach
import Mathlib.Tactic

/-! The station-source references survive both later stock extensions and writes to clip and guard fields. -/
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


theorem Shells.move (sh : a₀.Shells φ addr j) (frame : ∀i v,read j i 0=some v → read k i 0=some v) :
    a₀.Shells φ addr k := by
  intro c m
  obtain ⟨x,mx,eq,link⟩ := sh c m
  exact ⟨x,mx,eq,frame _ _ link⟩

theorem Shells.extend (sh : a₀.Shells φ addr j) (ex : Merger.Physical.Extends j k) :
    a₀.Shells φ addr k := sh.move fun _ _ => SourceSplice.Extends.read ex

theorem Shells.after (sh : a₀.Shells φ addr j) (clip : External side_ φ j u)
    (table : Guide.Shield u k all_) : a₀.Shells φ addr k :=
  sh.move fun _ _ r => table.other _ _ (by decide) (by decide) _ (clip.frame.other _ _ (by decide) _ r)

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
