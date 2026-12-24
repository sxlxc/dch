module

public import DCH.Merger.BoundaryNeighbors
public import DCH.Merger.JoinedFragment
import Mathlib.Tactic

/-! The two old opposite-polarity pass traces and the new empty equality
report determine the joined construction site. Its left and right opener
come from the old runs. Its endpoints and colors are reconstructed after
the splice, and the special closed splitter is charged to the old buffers. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter OracleArray
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {tab : CandidateTable V}
local notation "X" => EdgeEquality S V G
local notation "E" => EdgeEquality V S K
local notation "Old" => PointCertificate V S K
local notation "New" => PointCertificate T S K
local notation "U" => discretize T G
local notation "D" => discretize S K
local notation "Prior" => discretize V G

theorem StoredSecondStep.openings {a b : X} {aa last : ColumnArray (UpperChain V)} {result : List (CertifiedPiece S V G K)} {look : ℕ}
    {w : EdgeWindows V D} (step : StoredSecondStep w tab aa (.reversed (.equality a) (.equality b)) last result look)
    (model : RoofSite V S D K a.point.1 b.point.1)
    (less : ∀ x∈Ioo a.point.1 b.point.1, roof (UpperChain V) x<roof (UpperChain D) x)
    {z : Point} (inside : z∈upperVertices V) (range : z.1∈Ioo a.point.1 b.point.1) :
    ∃ (a' b' : E), a'.point=a.point ∧ b'.point=b.point ∧
      (∃ p : Old, p.origin.1≤b.point.1 ∧ Nonempty (Archived tab (.equality a') (.selected p))) ∧
      (∃ q : Old, a.point.1≤q.origin.1 ∧ Nonempty (Archived tab (.selected q) (.equality b'))) := by
  cases step with
  | backward aa _ _ a' b' sameA sameB width lo hi sites run saved members =>
    have frame := CandidateFrame.start tab aa a.point b.point width.le lo hi
    have prior : CandidateFrame tab a'.point b'.point (tab.interval aa a.point b.point).handle := by rwa [sameA,sameB]
    have rep : RoofSite V S D K a'.point.1 b'.point.1 := by rwa [sameA,sameB]
    obtain ⟨⟨p,L,mL⟩,q,R,mR⟩ := retained_ends run saved prior rep (by rwa [sameA,sameB]) inside (by rwa [sameA,sameB])
    have bands := (run.certificate rep).1.in_range.2
    have left_ := bands _ (List.mem_map_of_mem mL)
    have right_ := bands _ (List.mem_map_of_mem mR)
    exact ⟨a',b',sameA,sameB,⟨p,sameB ▸ left_.2.2,⟨L⟩⟩,⟨q,sameA ▸ right_.1,⟨R⟩⟩⟩

theorem coalescence {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    {start e f stop : X} (aSide : l.1∈Ioo start.point.1 e.point.1) (bSide : r.1∈Ioo f.point.1 stop.point.1)
    (leftLost : e.point.1<v.old.1) (rightLost : v.old.1<f.point.1)
    {w : EdgeWindows V D} {a₁ a₂ a₃ a₄ : ColumnArray (UpperChain V)} {c₁ c₂ : List (CertifiedPiece S V G K)} {k₁ k₂ : ℕ}
    (before : StoredSecondStep w tab a₁ (.reversed (.equality start) (.equality e)) a₂ c₁ k₁)
    (after : StoredSecondStep w tab a₃ (.reversed (.equality f) (.equality stop)) a₄ c₂ k₂)
    (oldLeft : ∀ x∈Ioo start.point.1 e.point.1, roof (UpperChain V) x<roof (UpperChain D) x)
    (oldRight : ∀ x∈Ioo f.point.1 stop.point.1, roof (UpperChain V) x<roof (UpperChain D) x)
    (former : RoofSite V S D K start.point.1 stop.point.1) (reverse : RoofSite T S D K start.point.1 stop.point.1)
    (forward : RoofSite S T U G e.point.1 f.point.1)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure T)) (revCuts : ∀ k∈K, k.Local (upperClosure T) (upperClosure S))
    (shrink : upperClosure T⊆upperClosure V) {F : List (SiteBand S T G)} (tile : SiteBand.Tiling U e.point.1 f.point.1 F)
    (exact_ : ∀ z : Point, z.1∈Icc e.point.1 f.point.1 →
      ((∃ e∈F.flatMap SiteBand.handles, e.point=z) ↔ z∈upperHull S ∧ z∈upperHull T))
    (empty : F.flatMap SiteBand.handles=[]) :
    SiteBand.fuse F=[.reversed (.cut e.point.1) (.cut f.point.1)] ∧
    ∃ (el fr : E) (p q : Old) (L : Archived tab (.selected p) (.equality el)) (R : Archived tab (.equality fr) (.selected q)),
      el.point=e.point ∧ fr.point=f.point ∧ ∀ (lo : OpenBoundary L) (hi : OpenBoundary R),
      ∃ (a b : New) (d : SiteInput T) (added : List New) (calls : ℕ),
      a.origin=p.origin ∧ b.origin=q.origin ∧
      let mid := v.fresh.map Prod.fst
      let keys := lo.block.items++mid++hi.block.items
      keys=siteKeys T a.origin b.origin ∧
      Refines (chainRecord T d) a b keys (TreeSplitter.join lo.block hi.block mid) added calls ∧
      calls=2*added.length+1 ∧ (a::(added++[b])).IsChain (fun u w => u.right.1<w.left.1 ∧ Nonempty (TangentGap u w)) := by
  have lr := leftLost.trans rightLost
  obtain ⟨single,frag⟩ := joined_fragment lr tile forward (clippedRegion_mono shrink G) cuts exact_ empty
  obtain ⟨el₀,el,h0,he,_,p,low,⟨L⟩⟩ := before.openings (former.restrict le_rfl (lr.trans (bSide.1.trans bSide.2)).le)
    oldLeft (edit.old_left_link left).1 aSide
  obtain ⟨fr,fr₁,hf,h1,⟨q,high,⟨R⟩⟩,_⟩ := after.openings (former.restrict ((aSide.1.trans aSide.2).trans lr).le le_rfl)
    oldRight (edit.old_right_link right).2.1 bSide
  refine ⟨single,el,fr,p,q,L,R,he,hf,?_⟩
  intro lo hi
  exact joined_boundaries edit left right p q el fr L R lo hi (he ▸ ⟨aSide.2,leftLost⟩) (hf ▸ ⟨rightLost,bSide.1⟩)
    (former.restrict low high) (reverse.restrict low high) (he ▸ hf ▸ forward) cuts revCuts shrink (he ▸ hf ▸ frag)

end DCH.Merger
