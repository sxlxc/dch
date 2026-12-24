module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreComplete
import Mathlib.Tactic

/-! Supply both directional station assignments from the two verified circuits, eliminating the pointer-stream parameters. -/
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

structure Sources (l : Plan manager false) (r : Plan manager true) (φ : Names) (h k : Storage)
    (addr other : Addresses) (cost : ℕ) where
  mid : Storage
  red : Map
  blue : Map
  left : ℕ
  right : ℕ
  first : l.Track φ h mid red left
  second : r.Track φ mid k blue right
  name₁ : addr=l.nameAt red
  name₂ : other=r.nameAt blue
  charge : cost=left+right

theorem sources (l : Plan manager false) (r : Plan manager true) (ok : manager.Valid)
    (port : Portal side_ φ h atlas) :
    ∃k addr other cost,Nonempty (Sources l r φ h k addr other cost) := by
  obtain ⟨m,i,t,⟨a⟩⟩ := l.track ok port
  obtain ⟨n,j,u,⟨b⟩⟩ := r.track ok ((external_of_extends port a.retained).frame.portal port)
  exact ⟨n,_,_,_,⟨⟨m,i,j,t,u,a,b,rfl,rfl,rfl⟩⟩⟩

theorem Sources.available (run : Sources l r φ h k addr other cost) :
    l.Line addr h k ∧ r.Line other h k ∧ Merger.Physical.Extends h k ∧
    l.Shells φ addr k ∧ r.Shells φ other k ∧
    cost≤4168*(I.left.length+I.right.length)+1364 ∧
    k.keys.card≤h.keys.card+24*(I.left.length+I.right.length)+2 := by
  obtain ⟨m,i,j,t,u,lo,hi,rfl,rfl,rfl⟩ := run
  refine ⟨lo.sample.extend hi.retained,hi.sample.move lo.retained.keys (fun _ _ _ _ _ r => r),
    lo.retained.trans hi.retained,lo.source.extend hi.retained,hi.source,?_⟩
  have a := lo.time
  have b := hi.time
  have c := lo.space
  have d := hi.space
  omega

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
