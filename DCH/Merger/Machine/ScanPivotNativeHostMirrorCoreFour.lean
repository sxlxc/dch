module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBooks
import Mathlib.Tactic

/-! On one heap attach the two directional guard streams on both source sides. -/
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

structure Four (l : Plan manager false) (r : Plan manager true)
    (φ : Names) (addr other : Addresses) (h k : Storage) (cost : ℕ) where
  mid : Storage
  t : ℕ
  u : ℕ
  first : l.Table φ addr h mid t
  second : r.Table φ other mid k u
  charge : cost=t+u

theorem four (l : Plan manager false) (r : Plan manager true) (addr other : Addresses)
    (port : Portal side_ φ h atlas) :
    ∃k cost,Nonempty (Four l r φ addr other h k cost) := by
  obtain ⟨j,t,⟨one⟩⟩ := l.table_runs addr port
  obtain ⟨k,u,⟨two⟩⟩ := r.table_runs other ((one.shield sub).portal port)
  exact ⟨k,t+u,⟨⟨j,t,u,one,two,rfl⟩⟩⟩

theorem Four.shield (v : Four l r φ addr other h k cost) :
    Guide.Shield h k all_ := (v.first.shield sub).trans (v.second.shield sub)

def Four.red (v : Four l r φ addr other h k cost) (port : Portal side_ φ h atlas) :
    l.Placed φ addr h k := (placed v.first).survive v.second port

def Four.blue (v : Four l r φ addr other h k cost) :
    r.Placed φ other h k := (placed v.second).restrict v.first.keep

theorem Four.bound (v : Four l r φ addr other h k cost) (ok : manager.Valid) :
    cost≤3016*(I.left.length+I.right.length)+300 ∧
    k.keys.card≤h.keys.card+52*(I.left.length+I.right.length)+4 := by
  obtain ⟨c₁,s₁⟩ := table_cost v.first ok
  obtain ⟨c₂,s₂⟩ := table_cost v.second ok
  rw [v.charge]
  omega

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
