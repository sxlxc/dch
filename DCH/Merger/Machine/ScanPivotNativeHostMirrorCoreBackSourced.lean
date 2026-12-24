module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBackCarry
import Mathlib.Tactic

/-! The station table meets the clip ownership conditions needed to retain every selected shell across the whole entry and classification pass. -/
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


structure Sourced {deck : Deck manager φ h d} (idx : Directory deck) : Prop extends Heights idx where
  shells : ∀c∈deck.model.arc.main.certs,∃x∈relocated φ manager.source (!d),
    x.point=c.origin ∧ read h (deck.node idx.addr (.selected c)) 0=some (.ptr x.addr)
  rooms : ∀c∈deck.model.arc.main.certs,deck.OffRoom (deck.node idx.addr (.selected c))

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


theorem Placed.sourced (v : a₀.Placed φ addr j k) (base : Portal side_ φ h atlas)
    (mid : Portal side_ φ j atlas) (s : Seated a₀ φ j id eds_) (frame : Guide.Shield j k all_)
    (free : Isolated a₀ id h) (sites : a₀.Line addr h k) (ref_ : a₀.Shells φ addr k) :
    Sourced (v.directory mid s frame) := by
  refine ⟨v.heights base mid s frame free sites,ref_,?_⟩
  intro c m q hit g eq
  have guard : SiteEnd.selected c∈endpoints_ := Finset.mem_union_left _ (Finset.mem_image_of_mem _ m)
  exact sites.away _ guard ((congrArg (·∈h.keys) eq).mp (room_live base q hit g))

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
