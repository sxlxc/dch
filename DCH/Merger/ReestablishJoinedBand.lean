module

public import DCH.Merger.ReestablishJoinedLayout
import Mathlib.Tactic

/-! Construct the forward certificate for the whole new reverse streak
between the two surviving exterior equalities. Strict polarity in the
old margins persists under shrinking, including the two temporary joins. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V}
variable {v : SpliceView} {l r : Point}
local notation "Old" => SiteEnd S V G
local notation "F" => EdgeEquality S T G
local notation "U" => discretize T G

private def stableCross (edit : v.Valid V T) (shrunk : upperClosure T⊆upperClosure V) (e : EdgeEquality S V G) (stable : ¬v.InEdit e.point.1) : F :=
  ⟨e.point,e.l,e.r,e.edge,e.along,e.column,Classical.byContradiction (fun no => stable (edit.lost_in_edit shrunk e.facing no))⟩

theorem JoinedLayout.band {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) tab all.bands}
    (h : FringeInput s prior v l r T) (layout : JoinedLayout s prior l r) (model : RoofSite S T U G a.point.1 b.point.1)
    {Fused : List (SiteBand S T G)} {x y : ℝ} (clean : SiteBand.Fused U p.point.1 q.point.1 Fused) (placed : .reversed (.cut x) (.cut y)∈Fused) :
    ∃ (i j : F) (middle : Sites table (.equality i) (.equality j)),
      i.point=layout.a₀.point ∧ j.point=layout.b₁.point ∧ middle.bands=[SiteBand.reversed (.equality i) (.equality j)] ∧ middle.energy=0 ∧ middle.selected=∅ := by
  let L := layout.left
  let R := layout.right
  have xold : x=layout.a₁.point.1 := (clean.ends _ placed).1 rfl |>.trans (congrArg (fun z : Old => z.point.1) layout.beginEq)
  have yold : y=layout.b₀.point.1 := (clean.ends _ placed).2 rfl |>.trans (congrArg (fun z : Old => z.point.1) layout.endEq)
  have low : layout.a₀.point.1<l.1 := (congrArg Prod.fst L.start).symm.trans_lt layout.leftInside.1
  have high : r.1<layout.b₁.point.1 := layout.rightInside.2.trans_eq (congrArg Prod.fst R.stop)
  let i := stableCross h.edit h.shrink layout.a₀ (fun no => low.asymm (no.1 l h.left))
  let j := stableCross h.edit h.shrink layout.b₁ (fun no => high.asymm (no.2 r h.right))
  obtain ⟨sound,_,step,_⟩ := clean.tiling.restrictions _ placed
  change x<y at step
  have u : i.point.1<x := low.trans ((layout.leftInside.2.trans_eq (congrArg Prod.fst L.stop)).trans_eq xold.symm)
  have w : y<j.point.1 := ((yold.trans (congrArg Prod.fst R.start).symm).trans_lt layout.rightInside.1).trans high
  have width := u.trans (step.trans w)
  have ll : a.point.1 ≤ i.point.1 := layout.expanded.front.order.trans_eq (congrArg (fun e : Old => e.point.1) layout.start)
  have rr : j.point.1 ≤ b.point.1 := (congrArg (fun e : Old => e.point.1) layout.stop).symm.trans_le layout.expanded.back.order
  have priorRoof (t : ℝ) (within : t∈Ioo i.point.1 j.point.1) : roof (UpperChain U) t≤roof (UpperChain (discretize V G)) t := by
    have mem : (t,roof (UpperChain U) t)∈upperClosure U := closure_iff_roof.mpr ⟨model.span ⟨ll.trans within.1.le,within.2.le.trans rr⟩,le_rfl⟩
    rw [discretize_exact] at mem
    have old := clippedRegion_mono h.shrink G mem
    rw [←discretize_exact] at old
    exact (closure_iff_roof.mp old).2
  have neg (t : ℝ) (within : t∈Ioo i.point.1 j.point.1) : roof (UpperChain U) t<roof (UpperChain S) t := by
    rcases lt_trichotomy t x with lt|rfl|gt
    · exact (priorRoof t within).trans_lt (L.negative t ⟨within.1,lt.trans_eq xold⟩)
    · exact sound.1
    rcases lt_trichotomy t y with lt|rfl|gt'
    · exact sound.2.2 t ⟨gt,lt⟩
    · exact sound.2.1
    · exact (priorRoof t within).trans_lt (R.negative t ⟨yold.symm.trans_lt gt',within.2⟩)
  exact ⟨i,j,.step (.reverse i j width neg) (.done _),rfl,rfl,rfl,rfl,by simp [Sites.selected,selectionsAt]⟩

end DCH.Merger.Historical
