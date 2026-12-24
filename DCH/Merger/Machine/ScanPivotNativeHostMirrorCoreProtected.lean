module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreShield
import Mathlib.Tactic

/-! Preserve the union chain, all private bridge slots and all four equality fields under the source attachment writes. -/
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

namespace Guide
variable {A B : List Cell} {dir l r : ℕ} {es : List Item} {m : Memory}
  {W : SourceImage I} {atlas : Atlas I (relocated φ W)}
local notation "al_" => (W.A.map (cell φ))
local notation "br_" => (W.B.map (cell φ))
local notation "handles_" => (book φ W)
local notation "pre_" => (roomsAt φ W)
local notation "shells_" => (addresses al_ br_)

theorem Shield.portal (w : Shield h k shells_) (old : Portal W φ h atlas) : Portal W φ k atlas := by
  have shown (i) (mem : i∈I.visible.map (locate handles_)) : i∉shells_ := by
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp mem
    exact old.ready.indexed.separate _ (points_of_ready old.ready (Tie.visible_point pm))
  have src (d) (x : Cell) (m : x∈relocated φ W d) : x.point∈(al_++br_).map Cell.point :=
    List.mem_map_of_mem (Retained.side_in (d:=d) m)
  have free (d) (x) (m : x∈relocated φ W d) (g) : pre_ x.point g∉shells_ := by
    intro hit
    apply old.private_ _ (src d x m) g
    exact .tail _ (.tail _ (.tail _ (List.mem_append_left _ (List.mem_append_left _ hit))))
  refine ⟨w.ready old.ready,⟨?_,?_⟩,⟨?_,fun d c mc => w.other _ _ (by decide) (by decide) _
    (old.mixed.backlink d c mc)⟩,fun d c m f => w.pass (free d c m true) (old.lost d c m f),
    old.private_,old.unique⟩
  · exact Retained.links_transfer old.chain.forward (fun i m _ r => w.pass (shown i m) r)
  · exact Retained.links_transfer old.chain.backward
      (fun i m _ r => w.pass (shown i (List.mem_reverse.mp m)) r)
  intro d x m
  have slot := old.mixed.slots d x m
  refine ⟨w.pass (old.ready.indexed.separate _ (src d x m)) slot.first,w.pass (free d x m true) slot.second,
    fun g eq => w.pass (free d x m g) (slot.empty g eq),?_⟩
  intro g data eq
  have used := slot.used g data eq
  exact ⟨w.pass (free d x m g) used.edit,w.pass (free d x m g) used.keep,w.pass (free d x m g) used.target⟩

end Guide

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
