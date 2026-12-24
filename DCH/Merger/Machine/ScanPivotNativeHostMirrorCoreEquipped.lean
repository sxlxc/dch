module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDeposit
import Mathlib.Tactic

/-! The side-independent heap invariant required for entering the two-phase replacement. -/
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

variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {J : Inputs} {dir l r : ℕ} {A B : List Cell} {D : Physical.Directory} {loc name : Point → ℕ}
local notation "hidden_" => (v₀.core.raw.store.source)
local notation "heap_" => (v₀.core.raw.store.source.heap)
local notation "mgr_" => (v₀.core.raw.store)
local notation "pad_" => (c.inner.pad v₀.core.raw.inputs)


/-- Representation for entering the first phase. It is independent of the
choice of side and remains available after the caller allocates a packet. -/
structure Equipped (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner)
    (φ : Names) (D : Physical.Directory) (dir l r : ℕ) (A B : List Cell)
    (I : Inputs) (loc name : Point→ℕ) (h : Storage) : Prop where
  state : Tagged c v₀ I name
  fits : I.points⊆c.domain
  dis : exclusive I
  openAt : ∀j, Merger.Physical.Extends h j →
    Shortcuts.Access c v₀ φ D dir l r A B I loc j ∧
    ∀d,∃deck : Deck v₀.core.raw.store φ j d,∃idx : Core.Directory deck,Sourced idx

theorem Equipped.extend (e : Equipped c v₀ φ D dir l r A B I loc name h)
    (ex : Merger.Physical.Extends h k) : Equipped c v₀ φ D dir l r A B I loc name k :=
  ⟨e.state,e.fits,e.dis,fun j add => e.openAt j (ex.trans add)⟩

theorem Equipped.access (e : Equipped c v₀ φ D dir l r A B I loc name h) :
    Shortcuts.Access c v₀ φ D dir l r A B I loc h :=
  (e.openAt h (Merger.Physical.Extends.refl h)).1

theorem Born.equipped {cost : ℕ} (b : Born c v₀ φ h k cost)
    (state : Tagged c v₀ I name) (fits : I.points⊆c.domain) (dis : exclusive I)
    (base : Housing c v₀ φ D dir l r A B I loc h) :
    Equipped c v₀ φ D dir l r A B I loc name k :=
  ⟨state,fits,dis,fun _ ex => b.opened base ex⟩

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
