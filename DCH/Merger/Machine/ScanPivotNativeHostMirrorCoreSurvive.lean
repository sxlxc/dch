module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreAccess
import Mathlib.Tactic

/-! The second source's two guard threads retain the first source's two threads and the caller can still allocate a packet. -/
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

theorem Placed.transfer (v : a₀.Placed φ addr h k) (ex : Merger.Physical.Extends k j) :
    Nonempty (a₀.Placed φ addr h j) := by
  have sh : Guide.Shield k j all_ := by
    refine ⟨?_,fun _ _ _ _ _ => SourceSplice.Extends.read ex⟩
    intro i m _
    obtain ⟨w,old⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp m))
    exact (ex i w old).trans old.symm
  exact ⟨⟨v.names,fun g => (v.installed g).transfer sh (fun _ _ _ => SourceSplice.Extends.read ex),
    v.fresh⟩⟩

def Placed.restrict (v : a₀.Placed φ addr k j) (keep : h.keys⊆k.keys) :
    a₀.Placed φ addr h j :=
  ⟨v.names,v.installed,fun g => ⟨fun _ m hit => (v.fresh g).1 _ m (keep hit),
    fun _ m hit => (v.fresh g).2 _ m (keep hit)⟩⟩

def Placed.survive (v : l.Placed φ addr h k) (w : r.Table φ other k j cost)
    (port : Portal side_ φ h atlas) : l.Placed φ addr h j := by
  have dis : ((relocated φ side_ false).map Cell.addr).Disjoint ((relocated φ side_ true).map Cell.addr) := by
    have nd := port.ready.shells
    rw [Alignment.addresses,List.map_append] at nd
    exact fun _ m n => (List.nodup_append.mp nd).2.2 _ m _ n rfl
  exact ⟨v.names,fun g => w.right.preserve (w.left.preserve (v.installed g) (.inr dis)) (.inr dis),v.fresh⟩

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
