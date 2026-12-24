module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreOrigin
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBackSourced
import Mathlib.Tactic

/-! Follow each station allocation by the backlink pass and keep the height, successor and source fields together. -/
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

structure Track (a : Plan manager d) (φ : Names) (h k : Storage) (id : Map) (cost : ℕ) where
  mid : Storage
  t : ℕ
  u : ℕ
  start : a.Origin h mid id t
  links : a.Backed φ id mid k u
  retained : Merger.Physical.Extends h k
  sample : a.Line (a.nameAt id) h k
  source : a.Shells φ (a.nameAt id) k
  charge : cost=t+u
  time : cost≤2084*(I.left.length+I.right.length)+682
  space : k.keys.card≤h.keys.card+12*(I.left.length+I.right.length)+1

theorem track (a : Plan manager d) (ok : manager.Valid) (port : Portal side_ φ h atlas) :
    ∃k id cost,Nonempty (a.Track φ h k id cost) := by
  obtain ⟨j,id,t,⟨src⟩⟩ := a.origin h ok
  obtain ⟨k,u,⟨b⟩,sh,ex,size,frame,bill⟩ := src.line.attach ok port
  refine ⟨k,id,t+u,⟨⟨j,t,u,src,b,ex,?_,sh,rfl,?_,?_⟩⟩⟩
  · apply src.sample.move (fun _ m => m)
    intro i f lo _ w r
    rw [frame i f (by intro eq;subst f;contradiction)]
    exact r
  · have spent := src.time
    omega
  · rw [size]
    exact src.space

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
