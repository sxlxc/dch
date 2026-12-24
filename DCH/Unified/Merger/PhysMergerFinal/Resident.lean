module
public import DCH.Unified.Merger.PhysMergerFinal.Straddles
public import DCH.Unified.Merger.TwoPhaseEngine.MixedModes
import Mathlib.Tactic

/-! Recover the refinement invariant from the stamped heap. The splitter
representation for open sites follows from the physical opening. An
established end needs access to its facing line in the new exterior. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open SplitterFast (fastSplitter)
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work r I J K G u b flip p xs h f s out} (a : Enclosed w t) {z : SiteData}

/-- Only an established selection can request a shadow probe. -/
def AvailableEnd (x : Data) (d : Bool) (base : Heap) (v : BoundRec) :=
  v.kind = .established → Access.Visible base v ∧
    ∀ l ∈ v.line, Access.Cache base l.a ∧ Access.Cache base l.b ∧
      ∀ i ∈ l.hitA, ∀ j ∈ l.hitB, ColumnRay.Oriented x (!d) i j

include a

theorem Enclosed.resident (mem : z ∈ stream false w.hist)
    (tree : z.closed = true → fastSplitter.closed z.handle z.entries
      (CertRefine.SplitterIO.allBoth _) z.splitterPhi z.storage)
    (ends : ∀ v ∈ [z.lo,z.hi], AvailableEnd w.data (!b) w.ext v)
    (bank : Fin R_tp → Word) :
    Refine.Resident w.data (!b) w.ext (Mixed.current ⟨bank,t.heap⟩ z) z := by
  have pay := a.stationary mem
  refine ⟨pay.storage,pay.header_ready tree a.paths,?_,pay.lines,?_,?_,?_⟩
  · simp (disch := apply Fusion.slots_ne; decide) [Mixed.current,Mixed.putFlags,
      Fusion.reg_saved,Store.put]
  · exact ⟨fun k => (ends z.lo (by simp) k).1,fun k => (ends z.hi (by simp) k).1⟩
  · have cache (v) (hv : v ∈ [z.lo,z.hi]) (l) (hl : l ∈ facingLine v) :
        Access.Cache w.ext l.a ∧ Access.Cache w.ext l.b := by
      unfold facingLine at hl
      split at hl
      next ok =>
        have hit := (ends v hv ok).2 _ hl
        exact ⟨hit.1,hit.2.1⟩
      contradiction
    exact fun l m => m.elim (cache _ (by simp) l) (cache _ (by simp) l)
  intro s hs d hd ok l ml
  obtain rfl := List.mem_singleton.mp hs
  exact ((ends d hd ok).2 l ml).2.2

/-- Open sites with two equality boundaries need no color or cache
hypotheses to be accepted as resident. -/
theorem Enclosed.open_equalities (mem : z ∈ stream false w.hist)
    (opened : z.closed = false) (left : z.lo.kind = .equality) (right : z.hi.kind = .equality)
    (bank : Fin R_tp → Word) :
    Refine.Resident w.data (!b) w.ext (Mixed.current ⟨bank,t.heap⟩ z) z := by
  apply a.resident mem (by simp [opened])
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl <;> simp [AvailableEnd,left,right]

end DCH.Unified.Merger.PhysMergerFinal.Start
