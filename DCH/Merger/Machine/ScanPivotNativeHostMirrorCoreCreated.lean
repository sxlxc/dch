module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreSources
import Mathlib.Tactic

/-! Connect both station circuits to the clipping and guard passes, including their time and storage costs. -/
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

/-- The names used by the two banks and guard directories come from the
station allocations in this same creation trace. -/
structure Created (l : Plan manager false) (r : Plan manager true) (φ : Names)
    (h k : Storage) (cost : ℕ) where
  mid : Storage
  red : Addresses
  blue : Addresses
  t : ℕ
  u : ℕ
  src : Sources l r φ h mid red blue t
  ready : Setup l r φ red blue mid k u
  charge : cost=l.elapsed+r.elapsed+t+u

theorem create (l : Plan manager false) (r : Plan manager true)
    (ok : manager.Valid) (port : Portal side_ φ h atlas) (dis : exclusive I) :
    ∃k cost,Nonempty (Created l r φ h k cost) := by
  obtain ⟨j,red,blue,t,⟨src⟩⟩ := sources l r ok port
  have next := (external_of_extends port src.available.2.2.1).frame.portal port
  obtain ⟨k,u,⟨ready⟩⟩ := setup_runs l r red blue ok next dis
  exact ⟨k,l.elapsed+r.elapsed+t+u,⟨⟨j,red,blue,t,u,src,ready,rfl⟩⟩⟩

theorem Created.bound (v : Created l r φ h k cost)
    (ok : manager.Valid) (port : Portal side_ φ h atlas) (dis : exclusive I) :
    cost≤7955*(I.left.length+I.right.length)+1792 ∧
    k.keys.card≤h.keys.card+85*(I.left.length+I.right.length)+6 := by
  obtain ⟨_,_,ex,_,_,bill,space⟩ := v.src.available
  obtain ⟨more,alloc⟩ := v.ready.bound ok ((external_of_extends port ex).frame.portal port) dis
  have a := (l.chosen.correct ok).2.2.2.2
  have b := (r.chosen.correct ok).2.2.2.2
  rw [v.charge]
  omega

theorem Created.opened (v : Created l r φ h k cost)
    (ok : manager.Valid) (port : Portal side_ φ h atlas) (dis : exclusive I)
    (packet : Merger.Physical.Extends k j) :
    l.On v.red φ j ∧ r.On v.blue φ j := by
  obtain ⟨left,right,ex,x,y,_⟩ := v.src.available
  exact v.ready.complete ok port dis ex left right x y packet

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
