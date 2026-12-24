module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreCircuit
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreReuseEntry
import Mathlib.Tactic

/-! Read and allocate station coordinates and successor links with a linear bound in the encoded input size. -/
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

/-- A station stream is kept separate from the original heap.
The terminal vertex is stored in the permanent header. -/
structure Line (a : Plan manager d) (addr : Addresses) (h k : Storage) : Prop where
  away : ∀z∈GuardIndex.ends a.model.arc.main.certs a.model.arc.main.equalities,a.station addr z∉h.keys
  sample : ∀z∈GuardIndex.ends a.model.arc.main.certs a.model.arc.main.equalities,
    Sample k (a.station addr z) z.point
  next : ∀z∈GuardIndex.ends a.model.arc.main.certs a.model.arc.main.equalities,
    read k (a.station addr z) 2=some (.ptr (addr (a.model.links.next (Spine.address a.model.arc.high.point z))))

abbrev Circuit (a : Plan manager d) (h k : Storage) (id : Map) (cost : ℕ) :=
  Axis.Circuit h k id a.model.arc.main a.model.arc.rev a.model.links cost

theorem stations (a : Plan manager d) (ok : manager.Valid) (h : Storage) :
    ∃k id cost,Nonempty (a.Circuit h k id cost) ∧ a.Line (Axis.addr id a.model.arc.high.point) h k ∧
      Merger.Physical.Extends h k ∧ cost≤312*(I.left.length+I.right.length)+26 ∧
      k.keys.card≤h.keys.card+12*(I.left.length+I.right.length)+1 := by
  have good := (a.chosen.correct ok).1
  obtain ⟨k,id,t,⟨run⟩⟩ := Axis.circuit h good.live
  obtain ⟨ex,line,apart,time,space⟩ := run.rows
  have paid := (ReversePatch.count_le _ _).trans good.volume
  refine ⟨k,id,t,⟨run⟩,⟨fun z m => apart _ (Axis.member run.line m),?_,
    fun z m => line.next _ (Axis.member run.line m)⟩,ex,by omega,by omega⟩
  intro z m
  have at_ := line.samples _ (Axis.member run.line m)
  rw [Spine.address,Spine.atGuard_point] at at_
  exact at_

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
