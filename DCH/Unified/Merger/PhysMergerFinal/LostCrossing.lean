module
public import DCH.Unified.Merger.PhysMergerFinal.Queue
public import DCH.Unified.Merger.TwoPhaseEngine.VacatedBand
public import DCH.Unified.Merger.TwoPhaseEngine.SplitPending
import Mathlib.Tactic

/-! The old stationary list cannot always be passed to the current
splitter. Even with both cursor fields set, the disappearing crossing
after deleting a single point needs separate treatment. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

variable {r : ℕ} {u : Name} {p : Point} {h f : Heap} {s out : Memory}
  (w : Work r (single p) ⟨[],[]⟩ ∅ ∅ u true false p [] h f s out)

/-- No change of the new cut family can make the old lower boundary
a current site end. -/
theorem Work.singleton_lost :
    ∀ᶠ τ in levels,
      let S := (painted τ ⟨[],[]⟩ ∅).left.toFinset
      let V := (painted τ (single p) ∅).right.toFinset
      let T := (painted τ ⟨[],[]⟩ ∅).right.toFinset
      ∃ z ∈ stream false w.hist, ∃ e : EdgeEquality S V (w.x.family τ true),
        z.lo.matches τ false (.equality e) ∧ e.point ∉ upperClosure T ∧
        ∀ {H}, ¬ ∃ i : SiteEnd S T H, z.lo.matches τ false i := by
  filter_upwards [w.ordered,Cursor.singleton_vacated p,(single_delete p).geometry]
    with τ ready gap edit
  obtain ⟨e,_,_,_,_,_,order,_⟩ := ready
  intro S V T
  have visible : e.view.old ∈ upperVertices (S ∪ V : Finset Point) := by
    rw [e.old]
    exact mem_upperChain.mp edit.1.edit.exposed
  rw [←e.old] at gap
  apply gap.incompatible e.w.faces.part.live order.aligned
    ⟨e.w.faces.left,e.w.faces.right⟩ (pivot_above e.w visible) _
    e.fr.oldGP e.fr.oldDis e.fr.gp e.fr.dis
  rw [discretize_innerSpan]
  exact DCH.Merger.Historical.span_before e.fr.shrink (e.fr.domain _ ⟨e.w.faces.left.le,e.w.faces.right.le⟩).2

theorem Work.singleton_no_job :
    ∀ᶠ τ in levels,
      let S := (painted τ ⟨[],[]⟩ ∅).left.toFinset
      let T := (painted τ ⟨[],[]⟩ ∅).right.toFinset
      ∃ z ∈ stream false w.hist, ∀ H,
        ¬ ∃ j : Refine.Job S T H, j.z = z ∧ Refine.Pending w.data false τ j := by
  filter_upwards [w.singleton_lost] with τ bad
  obtain ⟨z,mem,_,_,_,lost⟩ := bad
  refine ⟨z,mem,?_⟩
  rintro H ⟨j,rfl,prepared⟩
  exact lost (H:=H) ⟨_,prepared.low⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
