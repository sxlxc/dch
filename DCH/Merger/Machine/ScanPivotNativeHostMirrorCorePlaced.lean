module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreTable
import Mathlib.Tactic

/-! Supply the exact directional records, attachment fields and separation required at the guard-selection call. -/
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

/-- Both directional streams, still disjoint from the entire footprint
that preceded their construction. -/
structure Placed (a : Plan manager d) (φ : Names) (addr : Addresses) (h k : Storage) where
  names : Bool → Plan.Map
  installed : ∀g,Guide.Installed k (names g) g a.model.arc.main (I.side d)
    (a.station addr) (relocated φ manager.source d)
  fresh : ∀g,(∀z∈Guide.rows g a.model.arc.main (Guide.markerAt (names g)),z.addr∉h.keys) ∧
    (∀z∈Guide.refs (names g) (Guide.queue g (I.side d)),z.1∉h.keys)

def placed (v : a₀.Table φ addr h k cost) : a₀.Placed φ addr h k :=
  ⟨v.names,v.complete,v.fresh⟩

theorem Seated.sample_key (s : Seated a₀ φ h id edges) (p : Point) (m : p∈path_) :
    id (.sample p)∈h.keys := by
  obtain ⟨v,_,rx,_⟩ := (threaded s.rows.parts.1).2.2 _ m
  exact Retained.read_live rx

theorem Seated.incidentWord (s : Seated a₀ φ h id eds_) (port : Portal side_ φ h atlas)
    (v : MarkedVertex) (m : v∈a₀.proof.slab.marks) (g : Bool) :
    read h ((s.deck port).store.idx.mark v m).book (lostField g) =
      some (BridgeCode.name ((s.deck port).incident addr v.p g)) := by
  change read h (id (.binding v.p)) (lostField g)=some (pending a₀ addr v.p g)
  unfold FingerTree.Code.read
  rw [s.rows.parts.2.2.2 _ m]
  cases g <;> cases d <;> rfl

def Placed.directory (v : a₀.Placed φ addr h k) (base : Portal side_ φ h atlas)
    (s : Seated a₀ φ h id eds_) (frame : Guide.Shield h k all_) :
    Core.Directory ((frame.seated s).deck (frame.portal base)) where
  addr := addr
  rows := fun g => Guide.rows g whole_ (Guide.markerAt (v.names g))
  record := fun g => (v.installed g).side
  away := fun g _ m off => (v.fresh g).1 _ m (Rooms.footprint_live base.ready off)
  separate := fun g _ m q hq eq => (v.fresh g).1 _ m (eq.symm ▸ s.sample_key q hq)
  locations := fun g _ m off => (v.fresh g).2 _ m (Rooms.footprint_live base.ready off)
  edges := (frame.seated s).incidentWord (frame.portal base)

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
