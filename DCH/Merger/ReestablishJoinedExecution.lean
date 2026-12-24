module

public import DCH.Merger.ReestablishJoinedPair
public import DCH.Merger.ReestablishEditedPotential
public import DCH.Merger.ReestablishJoinedTest
import Mathlib.Tactic

/-! Both roof passes on an actual double-cut first-phase result. The
stationary phase drops are absorbed into the input potential. The
edited-side charges are absorbed into the global edited vertex potential. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V}
variable {v : SpliceView} {l r : Point}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "U" => discretize T G
local notation "D" => discretize S K

def Sites.Local.JoinedCase {a b p q : Old} {all : Sites table a b} (s : all.Local p q) (prior : Opposite (K:=K) tab all.bands)
    (arr : ColumnArray (UpperChain U)) (rows : CandidateTable T) (csp limit : ℕ) : Prop :=
  ∃ (initial : Updated T U G p) (F : List (SiteBand S T G)) (pass : Pass (sharpWindows S U) s.live initial arr F) (z : Expenses) (es : List (PhaseEvent S T G)),
    SiteBand.Tiling U p.point.1 q.point.1 F ∧ Account (sharpWindows S U) pass z es ∧ DispatchLog (sharpWindows S U) p.point.1 q.point.1 es ∧
    (∀ u : Point, u.1∈Icc p.point.1 q.point.1 → ((∃ e∈F.flatMap SiteBand.handles,e.point=u) ↔ u∈upperHull S ∧ u∈upperHull T)) ∧
    ((∃ x y, .reversed (.cut x) (.cut y)∈SiteBand.fuse F) ↔ ∀ t∈Icc p.point.1 q.point.1, roof (UpperChain U) t<roof (UpperChain S) t) ∧
    ∀ x y, .reversed (.cut x) (.cut y)∈SiteBand.fuse F →
      ∃ (start stop_ : New) (forward : Sites table start stop_) (reverse : Opposite (K:=K) rows forward.bands) (work : ℕ) (selected : Finset Point),
        start.point=a.point ∧ stop_.point=b.point ∧ forward.selected=all.selected\s.live.selected ∧ selected⊆reverse.selections.image PointCertificate.origin ∧
        (∀ u∈T, u∈prior.selections.image PointCertificate.origin → u∈reverse.selections.image PointCertificate.origin) ∧
        let view := arr.splitSites s.live.cuts
        view.work+(view.cuts.map (fun row => SplitArray.potential row.1.keys.size)).sum+SplitArray.potential view.last.keys.size+
          z.rounds+z.visits+z.rayWork+work+forward.energy+reverse.energy+
          5*(∑ t∈S, (phase S T forward.selected t).credit csp)+(∑ t∈T, (phase T S (reverse.selections.image PointCertificate.origin) t).credit csp) ≤ limit

set_option maxHeartbeats 900000 in
theorem Sites.Repaired.joined_case {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) tab all.bands}
    (h : FringeInput s prior v l r T) {arr : ColumnArray (UpperChain U)} {back : ColumnArray (UpperChain T)} {rows : CandidateTable T} {csp limit : ℕ}
    (run : Sites.Repaired s arr back rows K csp limit) (large : 37≤csp) (model : RoofSite S T U G a.point.1 b.point.1) :
    s.JoinedCase prior arr rows csp (limit+prior.energy+(13+2*csp)*v.fresh.length+503+2*(∑ t∈S, (phase S V all.selected t).credit csp)+(∑ t∈V, (phase V S (prior.selections.image PointCertificate.origin) t).credit csp)) := by
  obtain ⟨start,F,pass,z,es,_,tile,account,log,_,eqs,_,kept,_,_,out,last,look,second,effort,_,_,bound⟩ := run
  have patch := model.restrict s.before.order s.after.order
  have located := SiteBand.fuse_correct tile patch
  have width := (h.first.bound (h.edit.old_left_link h.left).2.2.1).trans (neg_lt_neg_iff.mp (h.last.bound (neg_lt_neg (h.edit.old_right_link h.right).2.2.1)))
  refine ⟨start,F,pass,z,es,tile,account,log,eqs,located.join_iff patch width,?_⟩
  intro x y placed
  have only := (located.only_join placed).2.2
  have empty : siteOrigins F=∅ := by rw [←fuse_origins,only]; rfl
  obtain ⟨a',b',forward,reverse,work,selected,aCol,bCol,sel,energy,keptNew,survivedEdited,_,_,charge⟩ := h.joined_pair rows model located placed
  have survived (u : Point) (_ : u∈S) (old : u∈all.selected) (inside : u∈interior (upperClosure T)) : u∈forward.selected := by
    rw [sel]
    exact Finset.mem_sdiff.mpr ⟨old,fun m => Finset.notMem_empty _ (empty ▸ kept u m inside)⟩
  have settled := settle S T V all.selected forward.selected csp p.point.1 q.point.1 h.shrink survived
  have fee := charge csp large
  have edited := settle_edited (S:=S) h.edit h.shrink (prior.selections.image PointCertificate.origin) (reverse.selections.image PointCertificate.origin) selected csp (fun u m was _ => survivedEdited u m was)
  change _ + editedClaims (S:=S) (V:=V) (T:=T) _ _ selected csp≤_ at edited
  have factor : (10+csp)*v.fresh.length+(csp+3)*v.fresh.length=(13+2*csp)*v.fresh.length := by ring
  have names : (all.selected\s.live.selected)∪siteOrigins F=forward.selected := by rw [empty,Finset.union_empty,sel]
  dsimp only at bound
  rw [names] at bound
  refine ⟨a',b',forward,reverse,work,selected,aCol,bCol,sel,keptNew,survivedEdited,?_⟩
  dsimp only
  omega

end DCH.Merger.Historical
