module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreSurvive
import Mathlib.Tactic

/-! Populate the clip bindings with incident references from the selected source archives. -/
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

/-- The directional station names and their incident slots are
supplied in source order. They are installed before any guard
pointers are written into the encoded source cells. -/
structure Catalogues (l : Plan manager false) (r : Plan manager true)
    (φ : Names) (addr other : Addresses) (h k : Storage) (cost : ℕ) where
  mid : Storage
  red : Map
  blue : Map
  t : ℕ
  u : ℕ
  first : Install l φ red (l.pending addr) h mid t
  second : Install r φ blue (r.pending other) mid k u
  charge : cost=t+u

theorem books (l : Plan manager false) (r : Plan manager true) (addr other : Addresses)
    (ok : manager.Valid) (port : Portal side_ φ h atlas) :
    ∃k cost,Nonempty (Catalogues l r φ addr other h k cost) := by
  obtain ⟨i,j,t,⟨one⟩,st⟩ := l.install ok port (l.pending addr)
  obtain ⟨v,k,u,⟨two⟩,_⟩ := r.install ok (st.frame.portal port) (r.pending other)
  exact ⟨k,t+u,⟨⟨j,i,v,t,u,one,two,rfl⟩⟩⟩

theorem Catalogues.valid (v : Catalogues l r φ addr other h k cost)
    (ok : manager.Valid) (port : Portal side_ φ h atlas) (dis : exclusive I) :
    Seated l φ k v.red (l.pending addr) ∧ Seated r φ k v.blue (r.pending other) ∧
    External side_ φ h k ∧ cost≤771*(I.left.length+I.right.length)+94 ∧
    k.keys.card≤h.keys.card+9*(I.left.length+I.right.length) := by
  have first := v.first.correct ok port
  have second := v.second.correct ok (first.frame.portal port)
  refine ⟨first.coexist second port dis,second.rows,(first.external ok).trans (second.external ok),?_⟩
  have c₁ := first.time
  have c₂ := second.time
  have s₁ := first.space
  have s₂ := second.space
  simp [Inputs.side] at c₁ c₂ s₁ s₂
  rw [v.charge]
  omega

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
