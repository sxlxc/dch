module
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedRoute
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

open ColumnRay CertRefine SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan
namespace Wing

open FingerTree24Mut
variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f h g : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {cur : Word} {s : State}

variable {k : Cut} {d : Line}

theorem interior_below {z : Point} {u : Shortcut}
    (inside : z ∈ interior (clippedRegion (upperClosure T) G)) (mem : u ∈ G) :
    z.2 < u.height z.1 := by
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
  have higher : (z.1,z.2+ε/2) ∈ clippedRegion (upperClosure T) G := by
    apply ball
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    simp [abs_of_pos pos,pos]
  exact lt_of_lt_of_le (by linarith : z.2 < z.2+ε/2) ((mem_clippedRegion.mp higher).2 u mem)

theorem segment_front {u : Shortcut} (mem : u ∈ G)
    (l : u.left ∈ clippedRegion (upperClosure T) G)
    (r : u.right ∈ clippedRegion (upperClosure T) G) {w : ℝ} (mw : w ∈ Set.Icc (0:ℝ) 1) :
    segmentAt u.left u.right w ∈ frontier (clippedRegion (upperClosure T) G) := by
  have surface : (segmentAt u.left u.right w).2 = u.height (segmentAt u.left u.right w).1 := by
    simp only [segmentAt,Shortcut.height,edgeSlope]
    field_simp [(sub_pos.mpr u.ordered).ne']
    ring
  refine ⟨subset_closure ?_,fun inside => (interior_below inside mem).ne surface⟩
  exact convex_clippedRegion (convex_upperClosure T) G l r (sub_nonneg.mpr mw.2) mw.1
    (by ring : 1-w+w=1)

theorem above_ray {u : Shortcut} (mem : u ∈ G)
    (edge : Adjacent (upperVertices S) (d.a.eval τ) (d.b.eval τ))
    (origin : (endpoint back d.a d.b).eval τ = c.origin)
    (loc : c.origin.1 ∈ Set.Icc u.left.1 u.right.1) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, (segmentAt u.left u.right t).1 = c.origin.1 ∧
      0 < orientReal (d.a.eval τ) (d.b.eval τ) (segmentAt u.left u.right t) := by
  let t := (c.origin.1-u.left.1)/(u.right.1-u.left.1)
  have den := sub_pos.mpr u.ordered
  have col : segmentAt u.left u.right t = (c.origin.1,u.height c.origin.1) := by
    simp only [segmentAt,Shortcut.height,edgeSlope,t,Prod.mk.injEq]
    constructor <;> field_simp [den.ne'] <;> ring
  refine ⟨t,⟨div_nonneg (sub_nonneg.mpr loc.1) den.le,
    (div_le_one den).mpr (by linarith [loc.2])⟩,by rw [col],?_⟩
  rw [col]
  have pos := mul_pos (sub_pos.mpr edge.2.2.1) (sub_pos.mpr (interior_below c.inside mem))
  rw [←origin] at pos ⊢
  cases back <;> simp only [DisjointCoreCreate.Anchors.endpoint,orientReal,Bool.false_eq_true,ite_false,ite_true] at pos ⊢ <;>
    nlinarith

end Wing
end DCH.Unified.Merger.TwoPhaseEngine
