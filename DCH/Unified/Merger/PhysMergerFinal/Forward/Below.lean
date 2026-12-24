module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Selected
import Mathlib.Tactic

/-! Within a gap only the first and last raw edges can support an
inverted pivot. Strict coverage at both internal endpoints forces the
entire intervening chord above the shortcut. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {bottom : Word}
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


open Set

private theorem strictChord (k : Shortcut) {a b : Point} {x : ℝ}
    (left : k.height a.1 < a.2) (right : k.height b.1 < b.2)
    (lo : a.1 ≤ x) (hi : x < b.1) :
    k.height x < edgeHeight a b x := by
  let m := edgeSlope k.left k.right
  let e := k.left.2 - m * k.left.1
  rw [k.height_as_affine] at left right ⊢
  obtain ⟨y,ey,ly⟩ := exists_between (show e < min (a.2 - m*a.1) (b.2 - m*b.1) from
    lt_min (lt_sub_iff_add_lt'.mpr left) (lt_sub_iff_add_lt'.mpr right))
  have a' : m*a.1 + y ≤ a.2 := (le_sub_iff_add_le'.mp (ly.le.trans (min_le_left ..)))
  have b' : m*b.1 + y ≤ b.2 := (le_sub_iff_add_le'.mp (ly.le.trans (min_le_right ..)))
  exact (add_lt_add_right ey (m*x)).trans_le (edgeHeight_ge_in_slab (lo.trans_lt hi) a' b' ⟨lo,hi.le⟩)

variable {a b : Loc} {p u v : Point}

theorem gap_flag (surf : Ribbon.Surface x sd h τ T H)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T)) (vertex : p ∈ upperVertices S)
    (gap : Ribbon.Gap x sd a b)
    (west : Adjacent (ClippedChain T ∅) (a.eval τ) u)
    (east : Adjacent (ClippedChain T ∅) v (b.eval τ)) (lo : u.1 ≤ p.1) (hi : p.1 < v.1) :
    decide (Wing.height T H p ≤ p.2) = false := by
  rw [Contact.raw_chain] at west east
  have lt := west.2.2.1.trans_le lo
  have gt := hi.trans east.2.2.1
  obtain ⟨i,own,own'⟩ := gap.link.resolve_left fun pr =>
    gt.not_ge (((pr.eval surf.lane.chain.order).2.2.2 _ west.2.1 west.2.2.1).trans lo)
  obtain ⟨k,mk,rfl⟩ := surf.lane.pin.owner _ gap.left _ own
  obtain ⟨c,ec,ca⟩ := (surf.owners _ gap.left _ mk).mp own
  obtain ⟨d,ed,cb⟩ := (surf.owners _ gap.right _ mk).mp own'
  obtain rfl := Option.some.inj (ec.symm.trans ed)
  have mc : c ∈ x.family τ sd := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨k,mk,ec⟩)
  have high := strictChord c ca cb lt.le gt
  let z : Point := (p.1,edgeHeight (a.eval τ) (b.eval τ) p.1)
  have mem : z ∈ upperClosure T := (convex_upperClosure _).segment_subset
    west.1.1 east.2.1.1 (chord_graph (lt.trans gt) ⟨lt.le,gt.le⟩)
  have dom : InnerSpan (UpperChain T) p.1 :=
    ⟨⟨_,mem_upperChain.mpr west.1,west.2.2.1.trans_le lo⟩,_,mem_upperChain.mpr east.1,hi⟩
  rw [←Contact.raw_flag cuts vertex dom]
  apply decide_eq_false
  intro ge
  have mem' : z ∈ upperClosure (discretize T ∅) := by
    simpa [discretize_exact,clippedRegion] using mem
  have below : z.2 ≤ p.2 := (closure_iff_roof.mp mem').2.trans ge
  have on : z ∈ upperClosure S := by
    obtain ⟨q,hq,ok⟩ := vertex.1
    exact ⟨q,below.trans hq,ok⟩
  have inside := (clipped_classification cuts on).1.mpr mem
  rw [←surf.region] at inside
  exact high.not_ge ((mem_clippedRegion.mp inside).2 c mc)

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
