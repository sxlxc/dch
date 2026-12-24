module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBackTargets
import Mathlib.Tactic

/-! The station field-zero pass after Axis.Circuit. Only fresh station rows may change and the heap size is preserved. The charge includes both header reads and the exhaustion checks. -/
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


local notation "fixed_" => (relocated φ manager.source (!d))
local notation "stop_" => (Axis.addr id head_ none)
local notation "root_" => (headers (φ manager.source.l) (φ manager.source.r) (!d))

theorem Circuit.attach (ok : manager.Valid) (port : Portal side_ φ h atlas) (run : a₀.Circuit h k id cost) :
    ∃j t,Nonempty (a₀.Backed φ id k j t) ∧ a₀.Shells φ (Axis.addr id head_) j ∧
      Merger.Physical.Extends h j ∧ j.keys=k.keys ∧
      (∀i (f : Fin 9),f≠0 → read j i f=read k i f) ∧
      t≤650*(1+I.left.length+I.right.length) := by
  let entry : Mem := ⟨fun i => match i.val with
    | 19 => .scalar 0
    | 144 => .ptr stop_
    | 146 => .ptr root_
    | _ => .nil,k⟩
  have args : Backlink.Args entry stop_ root_ := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨th,ord,points⟩ := stationary (d:=d) port
  obtain ⟨jobs,start⟩ := Axis.Circuit.jobs run
  obtain ⟨out,call,frame,linked,keep⟩ := Backlink.attach_runs args run.rows.1 jobs start th ord
  refine ⟨out.heap,_,⟨⟨entry,out,rfl,rfl,args,call,keep⟩⟩,Circuit.connected run points linked,
    frame.extends_ run.rows.1 jobs.fresh,frame.keys,frame.other,?_⟩
  have size := (ReversePatch.count_le _ _).trans (a₀.chosen.correct ok).1.volume
  have side : (fixed_).length≤I.left.length+I.right.length := by
    rw [←List.length_map (f:=Cell.point),points]
    cases d <;> simp [Inputs.side]
  simp only [Axis.queue,List.length_map,List.length_append,List.length_singleton,Links.refs,run.line.length]
  omega

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
