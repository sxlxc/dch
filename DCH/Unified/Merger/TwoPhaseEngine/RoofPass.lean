module
public import DCH.Unified.Merger.TwoPhaseEngine.RoofCharge
public import DCH.Merger.ReverseInterval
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
  {scan : ReachableScan D r I J K G u b flip p xs f s}


namespace Second
open OracleArray Reestablish Fusion
variable {S T : Finset Point} {H L : Finset Shortcut} {tab : CandidateTable T}
    {arr last : ColumnArray (UpperChain T)} {n k : ℕ} {F : List (SiteBand S T H)}
    {blocks : List (HeldSegment S L tab)} {ys : List SiteData}
    {core : Opposite (K:=L) tab F}

/-- Align each physical candidate with its source lookup and the
stationary roof cursor used to produce the corresponding held segment.
The two counters separate rank search and refinement work. -/
inductive RoofPass (τ : Params) (b : Bool) (S : Finset Point) (L : Finset Shortcut)
    (tab : CandidateTable T) : ColumnArray (UpperChain T) → List (HeldSegment S L tab) →
      List SiteData → ColumnArray (UpperChain T) → ℕ → ℕ → Prop
  | done (a) : RoofPass τ b S L tab a [] [] a 0 0
  | step (a : ColumnArray (UpperChain T)) (z : HeldSegment S L tab) (y : SiteData)
      (candidate : CandidateModels (!b) τ z y)
      (x y₁ : Point) (lx : z.a.point = x) (rx : z.b.point = y₁)
      (rows : SliceRows x y₁ (tab.interval a x y₁).handle)
      (same : y.inner.map (Loc.eval τ) =
        (tab.interval a x y₁).handle.items.map SiteInput.p)
      (finger : Cursor (UpperChain (discretize S L)) x.1)
      (run : RefineSegment tab x y₁
        (tab.interval a x y₁).handle finger z used)
      (tail : RoofPass τ b S L tab (tab.interval a x y₁).rest segs zs last_ look more) :
    RoofPass τ b S L tab a (z::segs) (y::zs) last_
      ((tab.interval a x y₁).work + look) (used + more)

theorem roof_pass (trace : SecondTrace (sharpWindows T (discretize S L)) tab arr core last k n)
    (aligned : core.blocks.Forall₂ (CandidateModels (!b) τ) ys) :
    ∃ time, RoofPass τ b S L tab arr core.blocks ys last k time ∧
      time ≤ 34*n + 18*(F.map (SiteBand.reverseColumns (UpperChain (discretize S L)))).sum +
        103*core.blocks.length := by
  induction trace generalizing ys with
  | done =>
    cases aligned
    exact ⟨_,.done _,by simp [Opposite.blocks]⟩
  | forward p q more ih =>
    obtain ⟨time,run,bill⟩ := ih aligned
    refine ⟨_,run,?_⟩
    simp only [List.map_cons,List.sum_cons,SiteBand.reverseColumns,Opposite.blocks]
    omega
  | backward arr e f a b' left right width lo hi bs es log ordered built cells saved more ih =>
    rw [Opposite.blocks] at aligned
    cases aligned with
    | cons model rest =>
      obtain ⟨time,run,bill⟩ := ih rest
      obtain ⟨finger⟩ := History.cursor (upperChain_increasing (discretize S L)) e.point.1
      obtain ⟨cost,segment,paid⟩ := refine_segment finger left right width ordered built saved
      have rows := tab.interval_correct arr e.point f.point width.le lo hi
      have pts := model.2.2.1
      simp only [left,right] at pts
      refine ⟨cost+time,?_,?_⟩
      · exact .step arr _ _ model _ _ left right rows (pts.trans rows.points.symm) finger segment run
      simp only [List.map_cons,List.sum_cons,SiteBand.reverseColumns,ReverseEnd.column,
        Opposite.blocks,List.length_cons]
      omega

end Second

end DCH.Unified.Merger.TwoPhaseEngine
