module
public import DCH.Unified.Merger.PhysMergerFinal.PivotCopy
public import DCH.Unified.Merger.TwoPhaseEngine.FrontPath
import Mathlib.Tactic

/-! The temporary copy goes into the frame of the padded search tree.
The exterior retains the current pins and both patch endpoints. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out}

theorem Enclosed.copied_frame (a : Enclosed w t) :
    ∃ frame, Split (copied t w.a.pivot).heap w.o frame ∧ PinnedLane w.data frame b ∧
      SymbolicApply.TaggedPointRow frame w.lo.cache w.lo.point ∧
      SymbolicApply.TaggedPointRow frame w.hi.cache w.hi.point ∧
      CertRefine.Seed.Contains w.ext frame ∧
      SymbolicApply.TaggedPointRow frame (copyAddr t) w.a.pivot.point := by
  obtain ⟨rest,core,sp,part,_⟩ := a.frame
  let frame := rest.insert (copyAddr t) (cutPointRow w.a.pivot.point)
  have fresh := sp.fresh (copyAddr_fresh t)
  have split : Split (copied t w.a.pivot).heap w.o frame :=
    swapSplit ((swapSplit sp).insert fresh.1 _)
  have inc : CertRefine.Seed.Contains w.ext frame := by
    intro i row rd
    have mem : rest.lookup i = some row := by
      apply (swapSplit part).read
      rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)]
      exact rd
    have ne : i ≠ copyAddr t := fun eq => fresh.2 (eq ▸ Finmap.mem_of_lookup_eq_some mem)
    exact (Finmap.lookup_insert_of_ne _ ne).trans mem
  have pin := front_pinned w.post inc b
  obtain ⟨_,_,_,span⟩ := w.post.model.span
  exact ⟨frame,split,pin,pin.caches _ (by simp [span]),pin.caches _ (by simp [span]),
    inc,_,Finmap.lookup_insert _,rfl,rfl,rfl⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
