module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreStation
import Mathlib.Tactic

/-! Preserve the station samples and successor links through all clip and guard writes. Separate fresh clip addresses from both old bridge rooms. -/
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

theorem Line.move (line : a₀.Line addr h j) (prior : n.keys⊆h.keys)
    (frame : ∀i (f : Fin 9),2≤f.val → f.val≤5 → ∀w,read j i f=some w → read k i f=some w) :
    a₀.Line addr n k := by
  refine ⟨fun z m hit => line.away z m (prior hit),?_,
    fun z m => frame _ _ (by decide) (by decide) _ (line.next z m)⟩
  intro z m
  obtain ⟨p,at_,x,y,w⟩ := line.sample z m
  exact ⟨p,at_,frame _ _ (by decide) (by decide) _ x,frame _ _ (by decide) (by decide) _ y,
    frame _ _ (by decide) (by decide) _ w⟩

theorem Line.extend (line : a₀.Line addr h j) (ex : Merger.Physical.Extends j k) :
    a₀.Line addr h k :=
  line.move (fun _ m => m) (fun _ _ _ _ _ => SourceSplice.Extends.read ex)

theorem Line.after (line : a₀.Line addr h j) (clip : External side_ φ j u)
    (table : Guide.Shield u k all_) :
    a₀.Line addr h k := by
  refine line.move (fun _ m => m) ?_
  intro i f lo hi w rd
  exact table.other _ _ (by omega) (by omega) _ (clip.frame.other _ _ (by omega) _ rd)

structure Isolated (a : Plan manager d) (id : Map) (h : Storage) : Prop where
  fresh : ∀x∈a.labels,id x∉h.keys
  unique : ∀x∈a.labels,∀y∈a.labels,id x=id y → x=y

theorem Built.isolated (v : Built a₀ φ id edges j k cost) (prior : h.keys⊆j.keys) :
    Isolated a₀ id h := ⟨fun _ m hit => v.fresh _ m (prior hit),v.inj⟩

theorem room_live (port : Portal side_ φ h atlas) (q : Point)
    (m : q∈(manager.source.A.map (cell φ)++manager.source.B.map (cell φ)).map Cell.point)
    (f : Bool) : roomsAt φ side_ q f∈h.keys := by
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  obtain ⟨side,on⟩ : ∃d,x∈relocated φ side_ d :=
    (List.mem_append.mp mx).elim (fun ha => ⟨false,ha⟩) (fun hb => ⟨true,hb⟩)
  have slots := port.mixed.slots side x on
  cases eq : atlas.data x.point f with
  | none => exact Retained.read_live (slots.empty f eq)
  | some row => exact Retained.read_live (slots.used f row eq).edit

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
