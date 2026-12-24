module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCorePair
import Mathlib.Tactic

/-! The only modifications to old rows lie inside the relocated source image and affect only field eight. -/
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

variable {t : ℕ} {p : Point}

theorem links (a : Plan manager d) (ok : manager.Valid) :
    manager.source.links ∧ manager.source.cache := by
  obtain ⟨valid,same,_⟩ := a.chosen.correct ok
  rw [←same]
  exact ⟨valid.bridge,valid.eqs⟩

theorem room_key (links : manager.source.links) (m : p∈I.side d) :
    manager.source.room p true∈manager.source.heap.keys := by
  obtain ⟨_,ready⟩ := links.ready
  have eq : (cells d manager.source.A manager.source.B).map Cell.point=I.side d := by
    cases d
    · exact ready.left
    exact ready.right
  rw [←eq] at m
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
  exact Retained.read_live (links.arcs.slots d c mc).second

structure External (W : SourceImage I) (φ : Names) (h k : Storage) : Prop where
  frame : Stamped W φ h k
  keep : h.keys⊆k.keys
  off : ∀i∈h.keys,(∀j∈W.heap.keys,i≠φ j) → k.lookup i=h.lookup i

theorem Built.external (b : Built a₀ φ id edges h k t) (ok : manager.Valid) :
    External side_ φ h k :=
  ⟨b.frame,b.keep,fun _ m neq => b.off _ m (fun _ mem => neq _ (room_key (a₀.links ok).1 mem))⟩

theorem External.trans {W : SourceImage I} {j : Storage}
    (a : External W φ h j) (b : External W φ j k) : External W φ h k :=
  ⟨⟨fun _ m => (b.frame.footprint_ _ m).trans (a.frame.footprint_ _ m),
    fun i f ne w r => b.frame.other i f ne w (a.frame.other i f ne w r)⟩,
    a.keep.trans b.keep,fun i m ne => (b.off i (a.keep m) ne).trans (a.off i m ne)⟩

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
