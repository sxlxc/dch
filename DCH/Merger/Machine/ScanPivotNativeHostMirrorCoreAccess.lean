module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCorePlaced
import Mathlib.Tactic

/-! The guard writes leave the outer caller interface readable even when a private source field has changed. -/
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


local notation "internal_" => (addresses (v₀.core.raw.store.source.A.map (cell φ))
  (v₀.core.raw.store.source.B.map (cell φ)))

theorem Guide.Shield.access (w : Guide.Shield h k internal_) (links : SourceImage.links hidden_)
    (prior : Housing c v₀ φ D dir l r A B I loc h) :
    Shortcuts.Access c v₀ φ D dir l r A B I loc k := by
  obtain ⟨stored,cache,_⟩ := prior
  have free (p : Point) (mem : p∈(A++B).map Cell.point) : loc p∉internal_ := by
    obtain ⟨_,ready⟩ := links.ready
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mem
    intro wrong
    rw [ids_relocated] at wrong
    obtain ⟨a,ma,eq⟩ := List.mem_map.mp wrong
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp ma
    have live := Retained.read_live (Retained.payload_old ready mz).1
    exact (cache.apart _ live).2.2 (List.mem_map.mpr ⟨x,mx,eq.symm⟩)
  have f : Zip.Frame h k dir l r A B loc := by
    constructor
    · constructor <;> intro i mi f mf v r <;> refine w.other _ _ ?_ ?_ _ r <;>
        simp at mf <;> grind
    intro p m f _
    unfold FingerTree.Code.read
    rw [w.off _ ((keys_active stored).handle p m) (free p m)]
  refine ⟨f.stored stored,?_⟩
  intro p m
  obtain ⟨_,es,ready,_⟩ := stored.1.expose
  exact w.pass (free p (points_of_ready ready m)) (cache.back _ m)

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
