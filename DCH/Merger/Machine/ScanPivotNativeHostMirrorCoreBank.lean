module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCorePrepared
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreCutEntry
import Mathlib.Tactic

/-! Install both decks from the relocated source image, with no supplied clip or mark layout. -/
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


variable {cost : ℕ}

structure Bank (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner)
    (φ : Names) (h k : Storage) (cost : ℕ) where
  left : Plan v₀.core.raw.store false
  right : Plan v₀.core.raw.store true
  atlas : Atlas (c.inner.pad v₀.core.raw.inputs) (relocated φ v₀.core.raw.store.source)
  portal : Portal v₀.core.raw.store.source φ h atlas
  record : Plan.Prepared left right φ h k cost

def Bank.deck (b : Bank c v₀ φ h k cost) (d : Bool) : Deck mgr_ φ k d :=
  b.record.deck b.portal d

theorem Bank.after (b : Bank c v₀ φ h k cost)
    (base : Housing c v₀ φ D dir l r A B I loc h) : Housing c v₀ φ D dir l r A B I loc k :=
  b.record.frame.housing base

theorem Bank.charge (b : Bank c v₀ φ h k cost) (state : Tagged c v₀ I name) :
    cost≤771*(I.left.length+I.right.length)+12430 ∧
    k.keys.card≤h.keys.card+9*(I.left.length+I.right.length)+144 := by
  obtain ⟨_,_,st,_⟩ := state
  have size : (pad_).left.length+(pad_).right.length=I.left.length+I.right.length+16 := by
    rw [st.ready.1]
    simp [Rim.Frame.pad,Rim.Frame.left,Rim.Frame.right,Rim.Ends.wrap,Tie.Coding.paint]
    omega
  have time := b.record.time
  have space := b.record.space
  rw [size] at time space
  omega

theorem bank_runs (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (base : Housing c v₀ φ D dir l r A B I loc h)
    (res : Mirror.Resident hidden_ φ h) :
    ∃k cost,Nonempty (Bank c v₀ φ h k cost) := by
  have ok := base.1.1.index.choose_spec.legal
  obtain ⟨lft,_⟩ := both_plans state fits ok false
  obtain ⟨rgt,_⟩ := both_plans state fits ok true
  obtain ⟨_,_,st,_⟩ := state
  have valid := st.ready.2.1
  have domain := ((Specialized.allowed fits ok).domain c.code ∅).geometry c.cover
  rw [←st.ready.1] at domain
  obtain ⟨links,cache⟩ := lft.links valid
  obtain ⟨atlas,port⟩ := relocate links cache res.1 res.2
  obtain ⟨k,t,⟨run⟩⟩ := lft.prepare rgt valid port domain.2
  exact ⟨k,t,⟨⟨lft,rgt,atlas,port,run⟩⟩⟩

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
