module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreProtected
import Mathlib.Tactic

/-! Bind the source cells without disturbing either installed clip table. -/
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

theorem Shield.trans {as_ : List ℕ} {j : Storage}
    (one : Shield h j as_) (two : Shield j k as_) : Shield h k as_ := by
  refine ⟨?_,fun i f a b v r => two.other _ _ a b v (one.other _ _ a b v r)⟩
  intro i mi free
  have eq := one.off i mi free
  have mem : i∈j.keys := Finmap.mem_keys.mpr (Finmap.lookup_isSome.mp (by
    rw [eq]
    exact Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp mi)))
  exact (two.off i mem free).trans eq

theorem Shield.seated {a : Plan manager d} {id : Plan.Map} {edges : Plan.Incidents}
    (w : Shield h k (addresses (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ))))
    (old : Plan.Seated a φ h id edges) : Plan.Seated a φ k id edges := by
  refine ⟨?_,fun v m => w.other _ _ (by decide) (by decide) _ (old.reference _ m),old.private_⟩
  intro z m
  have live := old.rows z m
  refine (w.off _ (Finmap.mem_of_lookup_eq_some live) ?_).trans live
  intro hit
  have mem : z.1∈a.labels := by
    rw [←a.fst_layout id edges]
    exact List.mem_map_of_mem m
  exact old.private_ _ mem (.tail _ (.tail _ (.tail _
    (List.mem_append_left _ (List.mem_append_left _ hit)))))

end Guide

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
