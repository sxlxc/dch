module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWritten
import Mathlib.Tactic

/-! Attach the fresh rows and keep the old portal and the new directory simultaneously valid. -/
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

variable {t t₁ t₂ t₃ : ℕ} {u j : Storage}
local notation "linked_" => (Hook k id pub_ atRoom_ a₀.proof.slab.marks u t)

theorem Written.stamped (w : Written a₀ id edges h k) (port : Portal side_ φ h atlas)
    (run : linked_) : Stamped side_ φ h u := by
  constructor
  · intro i mem
    refine (run.outside ?_).trans (w.old _ (Rooms.footprint_live port.ready mem))
    exact fun v m eq => port.private_ _ (sourceRoom port m).1 true (eq ▸ mem)
  intro i f ne word r
  rw [run.other _ _ ne]
  unfold FingerTree.Code.read
  rw [w.old _ (Retained.read_live r)]
  exact r

theorem Written.seated (w : Written a₀ id edges h k) (port : Portal side_ φ h atlas)
    (run : linked_) : Seated a₀ φ u id edges := by
  constructor
  · intro z m
    have on : z.1∈a₀.labels := by
      rw [←fst_layout a₀ id edges]
      exact List.mem_map_of_mem m
    refine (run.outside ?_).trans (w.loaded z m)
    exact fun v mv eq => w.away _ on (eq.symm ▸ (sourceRoom port mv).2.2)
  · apply run.all
    exact fun v m b n eq =>
      (port.unique _ (sourceRoom port m).1 _ (sourceRoom port n).1 _ _ eq).1
  exact fun z m mem => w.away z m (Rooms.footprint_live port.ready mem)

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
