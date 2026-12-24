module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreExternal
public import DCH.Merger.Machine.ScanPivotNativeHostOverlay
public import DCH.Merger.Machine.ScanPivotNativeHostFrame
import Mathlib.Tactic

/-! The double clip installation preserves the outer merger's source, visibility and routing cache. -/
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


theorem Plan.External.housing (e : Plan.External hidden_ φ h k)
    (old : Housing c v₀ φ D dir l r A B I loc h) : Housing c v₀ φ D dir l r A B I loc k := by
  obtain ⟨stored,cache,live⟩ := old
  have readOff {i : ℕ} (apart : ∀j∈(heap_).keys,i≠φ j)
      {f w} (rd : read h i f=some w) : read k i f=some w := by
    unfold FingerTree.Code.read
    rw [e.off _ (Retained.read_live rd) apart]
    exact rd
  have handle (p) (m : p∈(A++B).map Cell.point) : ∀j∈(heap_).keys,loc p≠φ j := by
    intro j hj eq
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact (cache.apart j hj).2.2 (List.mem_map.mpr ⟨z,mz,eq⟩)
  have frame : Zip.Frame h k dir l r A B loc := by
    refine ⟨⟨?_,?_,?_,fun p m _ _ _ => readOff (handle p m)⟩,?_⟩
    · intro i m f _ w
      exact readOff fun j hj eq => (cache.apart j hj).1 (eq ▸ m)
    · intro x m f _ w
      exact readOff fun j hj eq => (cache.apart j hj).2.1 (List.mem_map.mpr ⟨x,m,eq⟩)
    · intro x m f mf w
      apply e.frame.other
      simp at mf
      rcases mf with rfl|rfl <;> decide
    intro p mp f _
    unfold FingerTree.Code.read
    rw [e.off _ ((keys_active stored).handle p mp) (handle p mp)]
  have pass := e.frame.other
  have lay := cache.lay
  refine ⟨frame.stored stored,⟨⟨⟨lay.inj,?_⟩,fun i x rd => pass _ _ (by decide) _ (lay.scalar i x rd),
    ?_,fun _ _ _ rd r => pass _ _ (by decide) _ (lay.shell _ _ _ rd r)⟩,cache.apart,
    ⟨pass _ _ (by decide) _ cache.bounds.1,pass _ _ (by decide) _ cache.bounds.2⟩,
    fun _ _ m => pass _ _ (by decide) _ (cache.front _ _ m),
    fun _ m => pass _ _ (by decide) _ (cache.back _ m)⟩,fun i m => e.keep (live i m)⟩
  · intro i f j hf rd
    exact pass _ _ (by rcases hf with rfl|rfl <;> decide) _ (lay.ptr i f j hf rd)
  intro i f j hf rd
  exact pass _ _ (by rcases hf with rfl|rfl|rfl <;> decide) _ (lay.more i f j hf rd)

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
