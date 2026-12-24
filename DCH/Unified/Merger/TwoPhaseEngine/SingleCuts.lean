module
public import DCH.Unified.Merger.TwoPhaseEngine.SingleShape
public import DCH.Unified.Merger.TwoPhaseEngine.Unified
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical
open DisjointCoreCreate.Bridge

variable {A : Inputs} {d : Bool} {k : Shortcut}

/-- Any three ordered points on one padded lane straddle an exposed
point on the other lane. -/
theorem SingleShape.separates (shape : SingleShape A) (ok : A.Legal)
    {u v w : Point} (mu : u ∈ A.side d) (mv : v ∈ A.side d) (mw : w ∈ A.side d)
    (uv : u.1 < v.1) (vw : v.1 < w.1) :
    ∃ y ∈ A.side (!d), y ∈ A.visible ∧ u.1 < y.1 ∧ y.1 < w.1 := by
  obtain ⟨a,l,r,z,h,g,y,j,n,left,right,vis⟩ := shape
  have ord := upperChain_increasing A.points
  change A.visible.Pairwise _ at ord
  rw [vis] at ord
  have seq := (BaseChain.of_canonical (ok.side_canonical d)).increasing
  cases d
  · refine ⟨y,by simp [Inputs.side,right],by simp [vis],?_⟩
    simp [Inputs.side,left] at mu mv mw seq
    simp at ord
    grind
  suffices (u.1 < l.1 ∧ l.1 < w.1) ∨ (u.1 < r.1 ∧ r.1 < w.1) by
    rcases this with hl|hr
    · exact ⟨l,by simp [Inputs.side,left],by simp [vis],hl⟩
    exact ⟨r,by simp [Inputs.side,left],by simp [vis],hr⟩
  simp [Inputs.side,right] at mu mv mw seq
  simp at ord
  grind (splits := 20)

theorem SingleShape.noCut (shape : SingleShape A) (ok : A.Legal)
    (vl : k.left ∈ upperVertices (A.side d).toFinset)
    (vr : k.right ∈ upperVertices (A.side d).toFinset)
    (eff : k.effective (A.side d).toFinset)
    (safe : k.Local (upperClosure (A.side (!d)).toFinset) (upperClosure (A.side d).toFinset)) :
    False := by
  obtain ⟨q,mq,lt⟩ := eff
  obtain ⟨u,v⟩ := (strict_iff_inside vl vr mq).mp lt
  have mem {p : Point} (m : p ∈ upperVertices (A.side d).toFinset) :=
    List.mem_toFinset.mp (upperVertices_subset _ m)
  obtain ⟨p,mp,top,l,r⟩ := shape.separates ok (mem vl) (mem mq) (mem vr) u v
  have sub := upperClosure_mono (show (A.side d).toFinset ⊆ A.points from
    fun _ m => Tie.side_in (List.mem_toFinset.mp m))
  have above : k.height p.1 < p.2 :=
    upperVertex_strictly_above_chord (mem_upperChain.mp top) (sub vl.1) (sub vr.1) l r
  have on := (convex_upperClosure (A.side d).toFinset).segment_subset vl.1 vr.1
    (chord_graph k.ordered ⟨l.le,r.le⟩)
  exact above.not_ge ((safe p (subset_upperClosure _ (List.mem_toFinset.mpr mp)) _ on rfl le_rfl).elim
    (fun m => m.le) And.left)

end DCH.Unified.Merger.TwoPhaseEngine
