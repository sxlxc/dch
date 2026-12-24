module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreFirstReuse
import Mathlib.Tactic

/-! Pay for the initial archive account on either input and bound the relocated source volume. -/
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


def deposit (n : ℕ) := 9*(214*(Startup.archival 125*(n+16)))

theorem Deck.funded (deck : Deck manager φ h d) (valid : manager.Valid) :
    9*deck.potential≤9*(214*(Startup.archival 125*(I.left.length+I.right.length))) :=
  Nat.mul_le_mul_left 9 (Nat.mul_le_mul_left 214
    (Startup.reserve_bound (I:=I) (d:=d) (deck.chosen.correct valid).1.ready 125))

theorem padded_size (state : Tagged c v₀ I name) :
    (pad_).left.length+(pad_).right.length=I.left.length+I.right.length+16 := by
  obtain ⟨_,_,st,_⟩ := state
  rw [st.ready.1]
  simp [Rim.Frame.pad,Rim.Frame.left,Rim.Frame.right,Rim.Ends.wrap,Tie.Coding.paint]
  omega

theorem funded (state : Tagged c v₀ I name) (deck : Deck mgr_ φ h d) :
    9*deck.potential≤deposit (I.left.length+I.right.length) := by
  have size := padded_size state
  obtain ⟨_,_,st,_⟩ := state
  have bill := deck.funded st.ready.2.1
  rw [size] at bill
  exact bill

theorem source_size (state : Tagged c v₀ I name) :
    (heap_).keys.card≤9*(I.left.length+I.right.length)+153 := by
  have size := padded_size state
  obtain ⟨_,_,st,_⟩ := state
  have bound := (show (mgr_).model.Valid from st.ready.2.1).bounded.trans (Direct.footprint_linear _)
  change (heap_).keys.card≤9*(1+(pad_).left.length+(pad_).right.length) at bound
  omega

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
