module
public import DCH.Unified.Merger.PhysMergerFinal.EnclosedBands
public import DCH.Unified.Merger.PhysMergerFinal.Resident
import Mathlib.Tactic

/-! Which jobs can be started on the physical queue without replacing
their boundary records? The characterization quantifies over every job,
including ones with different witnesses for the two endpoints. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work r I J K G u b flip p xs h f s out} (a : Enclosed w t)

include a

/-- The lookup and cursor conditions cost no additional hypotheses.
Both the payload keys and the two facing records must still be valid. -/
theorem Enclosed.reuse_iff :
    ∀ᶠ τ in levels, ∀ z ∈ stream false w.hist,
      let S := ((painted τ J G).side (!b)).toFinset
      let V := ((painted τ I K).side b).toFinset
      let T := ((painted τ J G).side b).toFinset
      let H := w.x.family τ b
      let U := discretize T H
      ∃ (i j : SiteEnd S V H) (l : Updated T U H i) (r : Updated T U H j),
        z.lo.matches τ false i ∧ z.hi.matches τ true j ∧ i.Ordered j ∧
        ((z.keys = Candidate.keys z.inner ∧ Cursor.Reusable τ false z.lo l ∧
            Cursor.Reusable τ true z.hi r) ↔
          ∃ job : Refine.Job S T H, job.z = z ∧ Refine.Pending w.data (!b) τ job ∧
            Refine.Straddles w.data (!b) τ t.heap job ∧
            RoofSite S T U H job.a.point.1 job.d.point.1) ∧
        (l.current.inversions ≠ 0 ∨ r.current.inversions ≠ 0 →
          ¬ ∃ job : Refine.Job S T H, job.z = z ∧ Refine.Pending w.data (!b) τ job) := by
  filter_upwards [a.pending,a.straddles,w.ordered] with τ spec guards data
  intro z mem S V T H U
  obtain ⟨e,_⟩ := data
  obtain ⟨i,j,l,r,lo,hi,_,ord,_,test⟩ := spec z mem
  refine ⟨i,j,l,r,lo,hi,ord,⟨?_,?_⟩,Cursor.inverted_no_pending e.fr.oldGP e.fr.oldDis
    e.fr.gp e.fr.dis lo hi l r⟩
  · intro passed
    obtain ⟨job,rfl,pending,roof,_⟩ := test.mp passed
    exact ⟨job,rfl,pending,(guards job mem pending.low pending.high).2,roof⟩
  rintro ⟨job,rfl,ready,_⟩
  exact ⟨ready.keys,
    (Cursor.reusable_iff e.fr.oldGP e.fr.oldDis e.fr.gp e.fr.dis lo l).mpr ⟨_,ready.low⟩,
    (Cursor.reusable_iff e.fr.oldGP e.fr.oldDis e.fr.gp e.fr.dis hi r).mpr ⟨_,ready.high⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
