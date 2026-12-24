module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreFour
import Mathlib.Tactic

/-! Pair the four directional incidence scans with the two clip installations and recover the exact public guard index after caller allocations. -/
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

structure Setup (l : Plan manager false) (r : Plan manager true)
    (φ : Names) (addr other : Addresses) (h k : Storage) (cost : ℕ) where
  mid : Storage
  clipTime : ℕ
  tableTime : ℕ
  clips : Catalogues l r φ addr other h mid clipTime
  fields : Four l r φ addr other mid k tableTime
  charge : cost=clipTime+tableTime

theorem setup_runs (l : Plan manager false) (r : Plan manager true) (addr other : Addresses)
    (ok : manager.Valid) (port : Portal side_ φ h atlas) (dis : exclusive I) :
    ∃k cost,Nonempty (Setup l r φ addr other h k cost) := by
  obtain ⟨j,t,⟨clips⟩⟩ := books l r addr other ok port
  obtain ⟨_,_,keep,_⟩ := clips.valid ok port dis
  obtain ⟨k,u,⟨fields⟩⟩ := four l r addr other (keep.frame.portal port)
  exact ⟨k,t+u,⟨⟨j,t,u,clips,fields,rfl⟩⟩⟩

theorem Setup.bound (v : Setup l r φ addr other h k cost)
    (ok : manager.Valid) (port : Portal side_ φ h atlas) (dis : exclusive I) :
    cost≤3787*(I.left.length+I.right.length)+394 ∧
    k.keys.card≤h.keys.card+61*(I.left.length+I.right.length)+4 := by
  obtain ⟨_,_,_,c₁,s₁⟩ := v.clips.valid ok port dis
  obtain ⟨c₂,s₂⟩ := v.fields.bound ok
  rw [v.charge]
  omega

theorem shield_of_extends {as_ : List ℕ} (ex : Merger.Physical.Extends k j) :
    Guide.Shield k j as_ := by
  refine ⟨?_,fun _ _ _ _ _ => SourceSplice.Extends.read ex⟩
  intro i m _
  obtain ⟨w,old⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp m))
  exact (ex i w old).trans old.symm

theorem Setup.indexed (v : Setup l r φ addr other h k cost)
    (ok : manager.Valid) (port : Portal side_ φ h atlas) (dis : exclusive I)
    (ex : Merger.Physical.Extends k j) (d : Bool) :
    ∃deck : Deck manager φ j d,∃idx : Core.Directory deck,idx.addr=(if d then other else addr) := by
  obtain ⟨red,blue,keep,_⟩ := v.clips.valid ok port dis
  have frame := v.fields.shield.trans (shield_of_extends ex)
  have mid := keep.frame.portal port
  cases d
  · obtain ⟨tab⟩ := (v.fields.red mid).transfer ex
    exact ⟨_,tab.directory mid red frame,rfl⟩
  obtain ⟨tab⟩ := v.fields.blue.transfer ex
  exact ⟨_,tab.directory mid blue frame,rfl⟩

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
