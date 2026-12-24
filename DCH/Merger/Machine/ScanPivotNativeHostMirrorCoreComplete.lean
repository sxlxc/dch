module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreTrack
import Mathlib.Tactic

/-! The station allocations, clip construction, guard attachments and caller extension yield both full reuse-classification indexes. -/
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

def On (a : Plan manager d) (addr : Addresses) (φ : Names) (h : Storage) :=
  ∃deck : Deck manager φ h d,∃idx : Core.Directory deck,
    deck.model=a.model ∧ idx.addr=addr ∧ Sourced idx

theorem Setup.complete (v : Setup l r φ addr other j k cost)
    (ok : manager.Valid) (port : Portal side_ φ h atlas) (dis : exclusive I)
    (prior : Merger.Physical.Extends h j) (red : l.Line addr h j) (blue : r.Line other h j)
    (redBack : l.Shells φ addr j) (blueBack : r.Shells φ other j)
    (packet : Merger.Physical.Extends k u) :
    l.On addr φ u ∧ r.On other φ u := by
  have start := (external_of_extends port prior).frame.portal port
  obtain ⟨a,b,keep,_⟩ := v.clips.valid ok start dis
  have mid := keep.frame.portal start
  have frame := v.fields.shield.trans (shield_of_extends packet)
  have first := v.clips.first.correct ok start
  have second := v.clips.second.correct ok (first.frame.portal start)
  constructor
  · obtain ⟨site⟩ := (v.fields.red mid).transfer packet
    exact ⟨_,site.directory mid a frame,rfl,rfl,site.sourced port mid a frame
      (first.isolated prior.keys) (red.after keep frame) (redBack.after keep frame)⟩
  obtain ⟨site⟩ := v.fields.blue.transfer packet
  exact ⟨_,site.directory mid b frame,rfl,rfl,site.sourced port mid b frame
    (second.isolated (prior.keys.trans first.keep)) (blue.after keep frame) (blueBack.after keep frame)⟩

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
