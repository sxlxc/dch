module
public import DCH.Unified.Merger.DisjointCoreWindow.EditSides
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}

open Historical Overlay
open TieBookWrapper (winner)
variable {flip : Bool}

/-- In either edit mode the old perturbed winner is absent from the new
edited lane. Even on a tie flip the demoted point evaluates differently. -/
theorem edit_stationary_iff (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, ∀ d, (painted τ I K).side d = (painted τ J G).side d ↔ d = !b := by
  filter_upwards [edit.geometry] with τ geom
  obtain ⟨step,gone,_⟩ := geom
  obtain ⟨view,ok,_,_,old,_⟩ := step.edit.splice_view step.legal gone
  have off := removed_absent ok
  rw [step.result,old] at off
  intro d
  by_cases e : d = b
  · subst d
    exact ⟨fun eq => (off (List.mem_toFinset.mpr (eq ▸ step.edit.present))).elim,
      fun bad => by cases b <;> contradiction⟩
  exact iff_of_true (ticket_other step e).symm (by cases b <;> cases d <;> first | rfl | contradiction)

/-- A historical pass with this winner as its old point has exactly one
possible source polarity. This uses the old archive in FringeInput itself. -/
theorem fringe_direction {τ : Params} {d : Bool} {S T : Finset Point}
    {H L : Finset Shortcut} {table : CandidateTable S}
    {oldTab : CandidateTable ((painted τ I K).side (!d)).toFinset}
    {a₀ b₀ p₀ q₀ : SiteEnd S ((painted τ I K).side (!d)).toFinset H}
    {archive : Sites table a₀ b₀} {part : archive.Local p₀ q₀}
    {prior : Opposite (K:=L) oldTab archive.bands} {view : SpliceView} {l r : Point}
    (step : PosState.TicketStep (painted τ I K) b (winner τ I K p)
      ((packet flip b xs).map (TaggedPoint.eval τ)) (painted τ J G))
    (fringe : FringeInput part prior view l r T) (old : view.old = winner τ I K p) :
    d = !b := by
  have m := upperVertices_subset _ fringe.edit.old_vertex
  rw [old] at m
  have hit := List.mem_toFinset.mpr step.edit.present
  have sep := Finset.disjoint_left.mp step.apart
  cases b <;> cases d
  · exact (sep hit m).elim
  · rfl
  · rfl
  exact (sep m hit).elim

/-- A cut can remain stored when a defining point leaves the lane. -/
theorem TestCase.off_lane_definition {τ : Params} {A B : Inputs} {view : SpliceView}
    {c : Cut} {data : Data}
    (test : TestCase x b a lo hi τ A (B.side b).toFinset view)
    (graph : Graph x r h) (legal : A.Legal) (chords : Chords x b) (mc : c ∈ x.cuts b)
    (tip : c.left.point = a.pivot.point ∨ c.right.point = a.pivot.point)
    (geo : Geometry τ A B x data b)
    (src : (data.lane b).map (Loc.eval τ) = B.side b) {base} (lane : Lane data base b) :
    ∃ z ∈ data.cuts b, (z.left ∉ data.lane b ∨ z.right ∉ data.lane b) ∧
      base.lookup z.left.cache = some (cutPointRow z.left.point) ∧
      base.lookup z.right.cache = some (cutPointRow z.right.point) := by
  obtain ⟨z,m,off⟩ := test.fixed_family_excludes_lane_endpoints graph legal chords mc tip geo.exactFamily src
  refine ⟨z,m,off,?_⟩
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨left,right,_⟩ := lane.cut i lt
  exact ⟨left,right⟩

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
