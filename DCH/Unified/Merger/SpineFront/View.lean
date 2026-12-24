module
public import DCH.Unified.Merger.SpineCore
public import DCH.Unified.Merger.DisjointCoreWindow.RetirePreserve
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath (State)
open Extract Overlay Historical SpineCore.Init
open SpineCore.Init.Cross (Model)
variable {D : Directory} {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {h f : Heap} {b flip : Bool} {p : Point} {xs : List Point} {s : State}


/-- The canonical graph is used for geometry and credits. The projected graph is
the one actually read. Only the pivot and two neighbors must be decoded. -/
structure AtView (D : Directory) (root : ℕ) (I : Inputs) (K : Finset Point)
    (u : Name) (k : ℕ) (h : Heap) (x : Data) (p : Point) : Prop where
  canonical : ∃ prior, AtGraph D root I K u k prior x ∧ h.keys = prior.keys ∧
    ∀ τ A c, Geometry τ A x prior c → Geometry τ A x h c
  physical : ∃ base g tab, ViewGraph x root base g tab ∧ SpineOverlay x g h
  header : h.lookup root = some (headerRow x)
  plain : ∀ {b a lo hi}, DisjointCoreFront.Neighbors x b a lo hi → a.pivot.addr = u p →
    Decoded h lo a.pivot hi

variable {x : Data}

theorem AtGraph.view (a : AtGraph D root I K u k h x) (p : Point) :
    AtView D root I K u k h x p := by
  have old := a
  obtain ⟨base,tab,g,live,_,_,_,ov,hdr⟩ := a
  exact ⟨⟨h,old,rfl,fun _ _ _ => id⟩,⟨base,g,tab,live.view,ov⟩,hdr,
    fun near _ => decoded_of_live live ov near⟩

theorem AtView.space (a : AtView D root I K u k h x p) :
    h.keys.card ≤ C_core * volume I := by
  obtain ⟨prior,old,eq,_⟩ := a.canonical
  obtain ⟨_,_,core,ov⟩ := old.rep.underlying
  rw [eq,ov.keys];exact core.live_space

theorem AtView.live_space (a : AtView D root I K u k h x p) :
    h.keys.card ≤ C_spine * volume I := by
  obtain ⟨prior,old,eq,_⟩ := a.canonical
  rw [eq];exact old.rep.live_space

end DCH.Unified.Merger.SpineCore
