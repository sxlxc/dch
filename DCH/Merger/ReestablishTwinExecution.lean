module

public import DCH.Merger.ReestablishTwinPair
public import DCH.Merger.ReestablishSingleExecution
import Mathlib.Tactic

/-! The complete two-phase charge when the two open streaks end at distinct boundaries of the retained core. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {oldTab : CandidateTable V} {rows : CandidateTable T} {v : SpliceView} {l r : Point}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "U" => discretize T G
local notation "D" => discretize S K

def Sites.Local.TwinCase {a b p q : Old} {all : Sites table a b} (s : all.Local p q) (prior : Opposite (K:=K) oldTab all.bands)
    (arr : ColumnArray (UpperChain U)) (back : ColumnArray (UpperChain T)) (rows : CandidateTable T) (csp limit : ℕ) : Prop :=
  ∃ (initial : Updated T U G p) (raw : List (SiteBand S T G)) (pass : Pass (sharpWindows S U) s.live initial arr raw) (z : Expenses) (es : List (PhaseEvent S T G)),
    SiteBand.Tiling U p.point.1 q.point.1 raw ∧ Account (sharpWindows S U) pass z es ∧ DispatchLog (sharpWindows S U) p.point.1 q.point.1 es ∧
    (∀ u : Point, u.1∈Icc p.point.1 q.point.1 → ((∃ e∈raw.flatMap SiteBand.handles,e.point=u) ↔ u∈upperHull S ∧ u∈upperHull T)) ∧
    let bands := (SiteBand.fuse raw).filter (fun b => !b.fringe)
    ∃ (pieces : List (List (CertifiedPiece S T G K))) (last : ColumnArray (UpperChain T)) (lookup : ℕ)
      (second : StoredSecond (sharpWindows T D) rows back bands last pieces lookup) (effort : ℕ) (core : Opposite (K:=K) rows bands),
      bands.Forall₂ (fun b ps => CertifiedPiece.Tiles b.lo b.hi ps) pieces ∧ SecondCosts (sharpWindows T D) second effort ∧ core.energy≤effort ∧
      ∀ (x y : ℝ) (f g : EdgeEquality S T G), SiteBand.reversed (.cut x) (.equality f)∈SiteBand.fuse raw →
        SiteBand.reversed (.equality g) (.cut y)∈SiteBand.fuse raw →
        ∃ (start stop_ : New) (forward : Sites table start stop_) (reverse : Opposite (K:=K) rows forward.bands) (work : ℕ),
          start.point=a.point ∧ stop_.point=b.point ∧ forward.selected=(all.selected\s.live.selected)∪siteOrigins raw ∧
          (∀ u∈T, u∈prior.selections.image PointCertificate.origin → u∈reverse.selections.image PointCertificate.origin) ∧
          let view := arr.splitSites s.live.cuts
          view.work+(view.cuts.map (fun row => SplitArray.potential row.1.keys.size)).sum+SplitArray.potential view.last.keys.size+
            z.rounds+z.visits+z.rayWork+lookup+(effort-core.energy)+SplitArray.potential last.keys.size+work+forward.energy+reverse.energy+
            7*(∑ t∈S, (phase S T forward.selected t).credit csp)+(∑ t∈T, (phase T S (reverse.selections.image PointCertificate.origin) t).credit csp) ≤ limit

theorem Sites.Repaired.twin_case {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) {arr : ColumnArray (UpperChain U)} {back : ColumnArray (UpperChain T)} {csp limit : ℕ}
    (run : Sites.Repaired s arr back rows K csp limit) (large : 37≤csp) (model : RoofSite S T U G a.point.1 b.point.1) :
    s.TwinCase prior arr back rows csp (limit+prior.energy+(19+3*csp)*v.fresh.length+834+4*(∑ t∈S, (phase S V all.selected t).credit csp)+(∑ t∈V, (phase V S (prior.selections.image PointCertificate.origin) t).credit csp)) := by
  obtain ⟨start,raw,pass,z,es,_,tile,account,log,saved,eqs,_,kept,_,_,out,last,look,second,effort,cover,paid,bound⟩ := run
  obtain ⟨core,energy⟩ := paid.store
  refine ⟨start,raw,pass,z,es,tile,account,log,eqs,out,last,look,second,effort,core,cover,paid,energy,?_⟩
  intro x y f g left right
  obtain ⟨result⟩ := h.twin_pair model pass tile saved core left right
  have settled := result.settle h kept csp large
  have bank := result.stored
  have factor : 2*((8+csp)*v.fresh.length+417)+(csp+3)*v.fresh.length=(19+3*csp)*v.fresh.length+834 := by ring
  refine ⟨result.start,result.stop_,result.forward,result.reverse,result.work,result.source.1,result.source.2,result.marks,result.survived,?_⟩
  dsimp only at bound settled ⊢
  rw [←result.marks] at bound
  omega

end DCH.Merger.Historical
