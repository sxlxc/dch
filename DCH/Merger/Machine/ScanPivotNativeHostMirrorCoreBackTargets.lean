module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBackTour
import Mathlib.Tactic

/-! The physical station cycle contains the request for each selected point. Portal supplies the sorted stationary chain, so every request has a distinct matching shell. -/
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

def Shells (a : Plan manager d) (φ : Names) (addr : Addresses) (k : Storage) :=
  ∀c∈a.model.arc.main.certs,∃x∈relocated φ manager.source (!d),
    x.point=c.origin ∧ read k (a.station addr (.selected c)) 0=some (.ptr x.addr)

theorem stationary (port : Portal side_ φ h atlas) :
    SourceSplice.Thread h root_ fixed_ ∧
    (fixed_).Pairwise (fun a b => a.point.1<b.point.1) ∧
    (fixed_).map Cell.point=I.side (!d) := by
  have points : (fixed_).map Cell.point=I.side (!d) := port.ready.side_points (!d)
  refine ⟨?_,?_,points⟩
  · cases d
    · exact port.ready.roots.rightSource
    exact port.ready.roots.leftSource
  have ordered := (BaseChain.of_canonical (port.ready.legal.side_canonical (!d))).increasing
  rw [←points,List.pairwise_map] at ordered
  exact ordered

theorem Circuit.connected (run : a₀.Circuit h k id cost)
    (points : (fixed_).map Cell.point=I.side (!d))
    (matches_ : Backlink.Connected j (Axis.queue id head_ run.tape) fixed_) :
    a₀.Shells φ (Axis.addr id head_) j := by
  intro c mem
  have named : SiteEnd.selected c∈endpoints_ := Finset.mem_union_left _ (Finset.mem_image_of_mem _ mem)
  have target := Axis.member run.line named
  have rot : (Links.refs run.tape++[none]).Perm (none::Links.refs run.tape) := List.perm_append_comm
  have member := List.mem_map_of_mem (f:=Axis.item id head_) (rot.mem_iff.mpr target)
  have present : c.origin∈(fixed_).map Cell.point := by
    rw [points]
    exact List.mem_toFinset.mp (upperVertices_subset _ c.rays.vertex)
  obtain ⟨x,mx,same⟩ := List.mem_map.mp present
  refine ⟨x,mx,same,matches_ _ member x mx ?_⟩
  rw [same,Axis.item,Spine.address,Spine.atGuard_point]
  rfl

structure Backed (a : Plan manager d) (φ : Names) (id : Map) (k j : Storage) (t : ℕ) where
  start : Mem
  finish : Mem
  before : start.heap=k
  after : finish.heap=j
  ports : Backlink.Args start (Axis.addr id a.model.arc.high.point none)
    (headers (φ manager.source.l) (φ manager.source.r) (!d))
  run : Backlink.attach.Runs start finish t k.keys.card
  keep : ∀i : Reg,i.val<144 → finish.reg i=start.reg i

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
