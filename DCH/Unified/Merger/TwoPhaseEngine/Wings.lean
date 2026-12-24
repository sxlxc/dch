module
public import DCH.Unified.Merger.TwoPhaseEngine.WingLimit
public import DCH.Unified.Merger.TwoPhaseEngine.Zones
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

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}

open Set GuardIndex SpliceView
variable {S V T : Finset Point} {H L : Finset Shortcut} {view : SpliceView}
  {l y : Point} {tab : CandidateTable V} {src : CandidateTable S}
  {a c i j : SiteEnd S V H} {all : Sites src a c} {part : all.Local i j}
  {back : Opposite (K:=L) tab all.bands}

theorem closed_wing_bounds (fr : FringeInput part back view l y T) :
    WingLimit T H i.point.1 l.1 ∧ WingLimit T H y.1 j.point.1 := by
  have lo := (fr.edit.old_left_link fr.left).2.2.1
  have hi := (fr.edit.old_right_link fr.right).2.2.1
  have west : i.point.1 < view.old.1 := fr.first.bound lo
  have east : view.old.1 < j.point.1 := neg_lt_neg_iff.mp (fr.last.bound (neg_lt_neg hi))
  have wings := Sites.choice_wings part fr.left fr.right fr.first fr.last
  obtain ⟨⟨u,mu,ule⟩,_⟩ := brackets fr.first.record
  obtain ⟨_,⟨w,mw,wle⟩⟩ := brackets fr.last.record
  constructor
  · apply wing_limit fr.edit fr.spaced _
      (fun _ hx => .inl ⟨_,fr.left,hx.2⟩) ⟨u,mu,ule⟩ ⟨w,mw,(lo.trans east).le.trans wle⟩
      (wing_markers fr.first fr.apart)
    exact fun x hx => wings x ⟨hx.1,hx.2.trans (lo.trans east)⟩ (.inl ⟨_,fr.left,hx.2⟩)
  refine wing_limit fr.edit fr.spaced ?_ (fun _ hx => .inr ⟨_,fr.right,hx.1⟩)
    ⟨u,mu,ule.trans (west.trans hi).le⟩ ⟨w,mw,wle⟩ ?_
  · exact fun x hx => wings x ⟨(west.trans hi).trans hx.1,hx.2⟩ (.inr ⟨_,fr.right,hx.1⟩)
  simpa only [markerCount,GuardIndex.key,↓reduceIte,mem_Ioo,neg_lt_neg_iff,and_comm]
    using wing_markers fr.last fr.apart

def closedColumns (T : Finset Point) (H : Finset Shortcut) (lo hi : ℝ) :=
  (UpperChain (discretize T H)).filter fun z => decide (z.1 ∈ Icc lo hi)

theorem WingLimit.columns {lo hi : ℝ} (h : WingLimit T H lo hi) :
    (closedColumns T H lo hi).length ≤ 19 := by
  apply le_trans _ (show 16 ≤ 19 by decide)
  apply h _ ((upperChain_increasing _).filter _)
  intro z m
  obtain ⟨mem,rng⟩ := List.mem_filter.mp m
  exact ⟨by simpa only [ClippedChain,upperVertices,discretize_exact] using mem_upperChain.mp mem,
    of_decide_eq_true rng⟩

theorem Slab.wing_columns (s₀ : Slab τ scan) :
    let U := ((painted τ J G).side b).toFinset
    let F := scan.x.family τ b
    (closedColumns U F s₀.w.faces.p.point.1 (scan.lo.eval τ).1).length ≤ 19 ∧
    (closedColumns U F (scan.hi.eval τ).1 s₀.w.faces.q.point.1).length ≤ 19 :=
  ⟨(closed_wing_bounds s₀.fr).1.columns,(closed_wing_bounds s₀.fr).2.columns⟩

end DCH.Unified.Merger.TwoPhaseEngine
