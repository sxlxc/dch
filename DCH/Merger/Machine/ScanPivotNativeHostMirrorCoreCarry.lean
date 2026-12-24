module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBank
import Mathlib.Tactic

/-! The caller may allocate its replacement packet after creating the two clip tables. -/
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

variable {j : Storage}

theorem external_of_extends (port : Portal side_ φ h atlas) (ex : Merger.Physical.Extends h k) :
    External side_ φ h k := by
  have off (i) (live : i∈h.keys) : k.lookup i=h.lookup i := by
    obtain ⟨row,r⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
    exact (ex i row r).trans r.symm
  exact ⟨⟨fun _ m => off _ (Rooms.footprint_live port.ready m),
    fun _ _ _ _ => SourceSplice.Extends.read ex⟩,ex.keys,fun _ m _ => off _ m⟩

theorem Seated.carry (s : Seated a₀ φ h id edges) (ex : Merger.Physical.Extends h k) :
    Seated a₀ φ k id edges :=
  ⟨fun _ m => ex _ _ (s.rows _ m),fun _ m => SourceSplice.Extends.read ex (s.reference _ m),s.private_⟩

end Plan

variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {J : Inputs} {dir l r : ℕ} {A B : List Cell} {D : Physical.Directory} {loc name : Point → ℕ}
local notation "hidden_" => (v₀.core.raw.store.source)
local notation "heap_" => (v₀.core.raw.store.source.heap)
local notation "mgr_" => (v₀.core.raw.store)
local notation "pad_" => (c.inner.pad v₀.core.raw.inputs)


variable {cost : ℕ} {j : Storage}

def Bank.carry (b : Bank c v₀ φ h k cost) (ex : Merger.Physical.Extends k j) (d : Bool) :
    Deck mgr_ φ j d :=
  let prior := b.record.frame.frame.portal b.portal
  let here := (Plan.external_of_extends prior ex).frame.portal prior
  match d with
  | false => (b.record.left.carry ex).deck here
  | true => (b.record.right.carry ex).deck here

theorem Bank.host (b : Bank c v₀ φ h k cost) (ex : Merger.Physical.Extends k j)
    (base : Housing c v₀ φ D dir l r A B I loc h) : Housing c v₀ φ D dir l r A B I loc j :=
  (Plan.external_of_extends (b.record.frame.frame.portal b.portal) ex).housing (b.after base)

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
