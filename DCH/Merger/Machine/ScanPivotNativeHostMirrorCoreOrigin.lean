module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreHit
import Mathlib.Tactic

/-! Derive both outgoing streams from the manager, including the station allocation, tag filter, incidence writes and reads. -/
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

open Cslib.Algorithms.Lean
def fields (a : Plan manager d) (xs : ReversePatch.Tape) (id : Map) :
    TimeM ℕ Incidents := do
  let hits ← Axis.incidents d a.model.links a.model.cache xs
  TimeM.tick (6*(I.side d).length+1)
  return fun p g => BridgeCode.name ((hits (p,g)).map (Axis.addr id a.model.arc.high.point))

def nameAt (a : Plan manager d) (id : Map) : Addresses := Axis.addr id a.model.arc.high.point

structure Origin (a : Plan manager d) (h k : Storage) (id : Map) (cost : ℕ) where
  visits : ℕ
  line : a.Circuit h k id visits
  charge : cost=visits+(a.fields line.tape id).time
  writes : (a.fields line.tape id).ret=a.pending (a.nameAt id)
  allocated : ∀p g r,a.model.cache.regs.moving (p,g)=some r →
    r∈none::ReversePatch.Links.refs line.tape
  sample : a.Line (a.nameAt id) h k
  retained : Merger.Physical.Extends h k
  time : cost≤1434*(I.left.length+I.right.length)+32
  space : k.keys.card≤h.keys.card+12*(I.left.length+I.right.length)+1

theorem origin (a : Plan manager d) (h : Storage) (ok : manager.Valid) :
    ∃k id cost,Nonempty (a.Origin h k id cost) := by
  obtain ⟨k,id,t,⟨run⟩,samples,ex,time,space⟩ := a.stations ok h
  have good := (a.chosen.correct ok).1
  obtain ⟨hits,bill⟩ := Axis.rebuilt good.indexed run.line
  refine ⟨k,id,_,⟨⟨t,run,rfl,?_,fun _ _ _ hit => Axis.hit_ref good.indexed run.line run.links hit,
    samples,ex,?_,space⟩⟩⟩
  · simp only [fields,TimeM.ret_bind,TimeM.ret_pure,hits]
    rfl
  have count := run.line.length.trans_le ((ReversePatch.count_le _ _).trans good.volume)
  have side : (I.side d).length≤I.left.length+I.right.length := by cases d <;> simp [Inputs.side]
  simp only [fields,TimeM.time_bind,TimeM.time_pure,TimeM.time_tick]
  omega

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
