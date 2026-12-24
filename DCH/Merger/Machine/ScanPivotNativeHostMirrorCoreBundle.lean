module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreGuardBuild
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreGuardEntry
import Mathlib.Tactic

/-! Materialize both clip and guard indexes, including their source fields, from the supplied ordered station and incident streams. -/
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


variable {addr other : Plan.Addresses} {j : Storage} {cost : ℕ}

structure Bundle (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner)
    (φ : Names) (addr other : Plan.Addresses) (h k : Storage) (cost : ℕ) where
  left : Plan v₀.core.raw.store false
  right : Plan v₀.core.raw.store true
  atlas : Atlas (c.inner.pad v₀.core.raw.inputs) (relocated φ v₀.core.raw.store.source)
  portal : Portal v₀.core.raw.store.source φ h atlas
  valid : v₀.core.raw.store.Valid
  dis : exclusive (c.inner.pad v₀.core.raw.inputs)
  run : Plan.Setup left right φ addr other h k cost

theorem Bundle.opened (b : Bundle c v₀ φ addr other h k cost)
    (base : Housing c v₀ φ D dir l r A B I loc h) (ex : Merger.Physical.Extends k j) :
    Shortcuts.Access c v₀ φ D dir l r A B I loc j ∧
    ∀d,∃deck : Deck mgr_ φ j d,∃idx : Core.Directory deck,idx.addr=if d then other else addr := by
  obtain ⟨_,_,frame,_⟩ := b.run.clips.valid b.valid b.portal b.dis
  exact ⟨(b.run.fields.shield.trans (Plan.shield_of_extends ex)).access (b.left.links b.valid).1
    (frame.housing base),b.run.indexed b.valid b.portal b.dis ex⟩

private theorem padding_bound {m t h k : ℕ}
    (paid : t≤3787*(m+16)+394 ∧ k≤h+61*(m+16)+4) :
    t≤3787*m+60986 ∧ k≤h+61*m+980 := by
  rw [Nat.mul_add 3787,Nat.mul_add 61,Nat.add_assoc (3787*m),Nat.add_assoc h,Nat.add_assoc (61*m)] at paid
  rw [Nat.add_assoc h]
  exact paid

theorem bundle_runs (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (base : Housing c v₀ φ D dir l r A B I loc h) (res : Mirror.Resident hidden_ φ h)
    (addr other : Plan.Addresses) :
    ∃k cost,Nonempty (Bundle c v₀ φ addr other h k cost) ∧
      cost≤3787*(I.left.length+I.right.length)+60986 ∧
      k.keys.card≤h.keys.card+61*(I.left.length+I.right.length)+980 := by
  have ok := base.1.1.index.choose_spec.legal
  obtain ⟨lft,_⟩ := both_plans state fits ok false
  obtain ⟨rgt,_⟩ := both_plans state fits ok true
  obtain ⟨_,_,st,_⟩ := state
  have valid := st.ready.2.1
  have domain := ((Specialized.allowed fits ok).domain c.code ∅).geometry c.cover
  rw [←st.ready.1] at domain
  obtain ⟨links,cache⟩ := lft.links valid
  obtain ⟨atlas,port⟩ := relocate links cache res.1 res.2
  obtain ⟨k,t,⟨run⟩⟩ := Plan.setup_runs lft rgt addr other valid port domain.2
  refine ⟨k,t,⟨⟨lft,rgt,atlas,port,valid,domain.2,run⟩⟩,?_⟩
  have size : (pad_).left.length+(pad_).right.length=I.left.length+I.right.length+16 := by
    rw [st.ready.1]
    simp [Rim.Frame.pad,Rim.Frame.left,Rim.Frame.right,Rim.Ends.wrap,Tie.Coding.paint]
    omega
  have paid := run.bound valid port domain.2
  rw [size] at paid
  exact padding_bound paid

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
