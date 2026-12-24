module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreCreated
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreGuardEntry
import Mathlib.Tactic

/-! Both sets of directory entries, heights and lost-equality pointers are outputs of initialization. -/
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


variable {j : Storage} {cost : ℕ}

structure Born (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner)
    (φ : Names) (h k : Storage) (cost : ℕ) where
  left : Plan v₀.core.raw.store false
  right : Plan v₀.core.raw.store true
  atlas : Atlas (c.inner.pad v₀.core.raw.inputs) (relocated φ v₀.core.raw.store.source)
  portal : Portal v₀.core.raw.store.source φ h atlas
  valid : v₀.core.raw.store.Valid
  dis : exclusive (c.inner.pad v₀.core.raw.inputs)
  run : Plan.Created left right φ h k cost

theorem Born.opened (b : Born c v₀ φ h k cost)
    (base : Housing c v₀ φ D dir l r A B I loc h) (ex : Merger.Physical.Extends k j) :
    Shortcuts.Access c v₀ φ D dir l r A B I loc j ∧
    ∀d,∃deck : Deck mgr_ φ j d,∃idx : Core.Directory deck,Sourced idx := by
  have keep := (Plan.external_of_extends b.portal b.run.src.available.2.2.1)
  obtain ⟨_,_,frame,_⟩ := b.run.ready.clips.valid b.valid (keep.frame.portal b.portal) b.dis
  refine ⟨(b.run.ready.fields.shield.trans (Plan.shield_of_extends ex)).access (b.left.links b.valid).1
    (frame.housing (keep.housing base)),?_⟩
  obtain ⟨⟨deck,idx,_,_,left⟩,⟨other,tab,_,_,right⟩⟩ := b.run.opened b.valid b.portal b.dis ex
  rintro (_|_)
  · exact ⟨deck,idx,left⟩
  exact ⟨other,tab,right⟩

private theorem padded {m t h k : ℕ}
    (paid : t≤7955*(m+16)+1792 ∧ k≤h+85*(m+16)+6) :
    t≤7955*m+129072 ∧ k≤h+85*m+1366 := by
  rw [Nat.mul_add 7955,Nat.mul_add 85,Nat.add_assoc (7955*m),Nat.add_assoc h,Nat.add_assoc (85*m)] at paid
  rw [Nat.add_assoc h]
  exact paid

theorem born_runs (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (base : Housing c v₀ φ D dir l r A B I loc h) (res : Mirror.Resident hidden_ φ h) :
    ∃k cost,Nonempty (Born c v₀ φ h k cost) ∧
      cost≤7955*(I.left.length+I.right.length)+129072 ∧
      k.keys.card≤h.keys.card+85*(I.left.length+I.right.length)+1366 := by
  have ok := base.1.1.index.choose_spec.legal
  obtain ⟨lft,_⟩ := both_plans state fits ok false
  obtain ⟨rgt,_⟩ := both_plans state fits ok true
  obtain ⟨_,_,st,_⟩ := state
  have valid := st.ready.2.1
  have domain := ((Specialized.allowed fits ok).domain c.code ∅).geometry c.cover
  rw [←st.ready.1] at domain
  obtain ⟨links,cache⟩ := lft.links valid
  obtain ⟨atlas,port⟩ := relocate links cache res.1 res.2
  obtain ⟨k,t,⟨run⟩⟩ := Plan.create lft rgt valid port domain.2
  refine ⟨k,t,⟨⟨lft,rgt,atlas,port,valid,domain.2,run⟩⟩,?_⟩
  have size : (pad_).left.length+(pad_).right.length=I.left.length+I.right.length+16 := by
    rw [st.ready.1]
    simp [Rim.Frame.pad,Rim.Frame.left,Rim.Frame.right,Rim.Ends.wrap,Tie.Coding.paint]
    omega
  have paid := run.bound valid port domain.2
  rw [size] at paid
  exact padded paid

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
