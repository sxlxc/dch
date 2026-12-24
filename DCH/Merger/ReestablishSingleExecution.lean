module

public import DCH.Merger.ReestablishSinglePair
import Mathlib.Tactic

/-! Both complete archives and both vertex potentials after either
single-open repair with an outward guard on the opposite side. The core
of the second phase contributes its visits and its unretained energy. -/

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

theorem WindowResult.settle {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    {blocks : List (HeldSegment S K rows)} {origins : Finset Point} {raw : List (SiteBand S T G)} {saved counted weight : ℕ} {fee : ℕ→ℕ} (out : WindowResult v s prior rows l r raw blocks origins saved counted fee weight)
    (h : FringeInput s prior v l r T) (retained : ∀ z∈s.live.selected, z∈interior (upperClosure T) → z∈origins)
    (csp : ℕ) (large : 37≤csp) :
    out.work+out.reverse.energy+weight*(∑ z∈S, (phase S T out.forward.selected z).credit csp)+(∑ z∈T, (phase T S (out.reverse.selections.image PointCertificate.origin) z).credit csp) ≤
    prior.energy+counted+fee csp+weight*(∑ z∈S, (phase S V all.selected z).credit csp)+(∑ z∈V, (phase V S (prior.selections.image PointCertificate.origin) z).credit csp)+(csp+3)*v.fresh.length := by
  have survives (u : Point) (_ : u∈S) (old : u∈all.selected) (inside : u∈interior (upperClosure T)) : u∈out.forward.selected := by
    rw [out.marks]
    by_cases active : u∈s.live.selected
    · exact Finset.mem_union_right _ (retained u active inside)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨old,active⟩)
  have stationary := Nat.mul_le_mul_left weight (Historical.settle S T V all.selected out.forward.selected csp p.point.1 q.point.1 h.shrink survives)
  rw [Nat.mul_add] at stationary
  have edited := settle_edited (S:=S) h.edit h.shrink _ _ out.selected csp (fun u m old _ => out.survived u m old)
  change _+editedClaims (S:=S) (V:=V) (T:=T) _ _ _ csp≤_ at edited
  have work := out.paid csp large
  omega

def Sites.Local.SingleCase {a b p q : Old} {all : Sites table a b} (s : all.Local p q) (prior : Opposite (K:=K) oldTab all.bands)
    (l r : Point) (arr : ColumnArray (UpperChain U)) (back : ColumnArray (UpperChain T)) (rows : CandidateTable T) (csp limit : ℕ) : Prop :=
  ∃ (initial : Updated T U G p) (raw : List (SiteBand S T G)) (pass : Pass (sharpWindows S U) s.live initial arr raw) (z : Expenses) (es : List (PhaseEvent S T G)),
    SiteBand.Tiling U p.point.1 q.point.1 raw ∧ Account (sharpWindows S U) pass z es ∧ DispatchLog (sharpWindows S U) p.point.1 q.point.1 es ∧
    (∀ u : Point, u.1∈Icc p.point.1 q.point.1 → ((∃ e∈raw.flatMap SiteBand.handles,e.point=u) ↔ u∈upperHull S ∧ u∈upperHull T)) ∧
    let bands := (SiteBand.fuse raw).filter (fun b => !b.fringe)
    ∃ (pieces : List (List (CertifiedPiece S T G K))) (last : ColumnArray (UpperChain T)) (lookup : ℕ)
      (second : StoredSecond (sharpWindows T D) rows back bands last pieces lookup) (effort : ℕ) (core : Opposite (K:=K) rows bands),
      bands.Forall₂ (fun b ps => CertifiedPiece.Tiles b.lo b.hi ps) pieces ∧ SecondCosts (sharpWindows T D) second effort ∧ core.energy≤effort ∧
      ∀ (d : Bool) (x : ℝ) (f : EdgeEquality S T G), (if d then p.toRight.1≤l.1 else r.1≤q.toLeft.1) →
        (if d then SiteBand.reversed (.equality f) (.cut x) else .reversed (.cut x) (.equality f))∈SiteBand.fuse raw →
        ∃ (start stop_ : New) (forward : Sites table start stop_) (reverse : Opposite (K:=K) rows forward.bands) (work : ℕ),
          start.point=a.point ∧ stop_.point=b.point ∧ forward.selected=(all.selected\s.live.selected)∪siteOrigins raw ∧
          (∀ u∈T, u∈prior.selections.image PointCertificate.origin → u∈reverse.selections.image PointCertificate.origin) ∧
          let view := arr.splitSites s.live.cuts
          view.work+(view.cuts.map (fun row => SplitArray.potential row.1.keys.size)).sum+SplitArray.potential view.last.keys.size+
            z.rounds+z.visits+z.rayWork+lookup+(effort-core.energy)+SplitArray.potential last.keys.size+work+forward.energy+reverse.energy+
            5*(∑ t∈S, (phase S T forward.selected t).credit csp)+(∑ t∈T, (phase T S (reverse.selections.image PointCertificate.origin) t).credit csp) ≤ limit

theorem Sites.Repaired.single_case {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) {arr : ColumnArray (UpperChain U)} {back : ColumnArray (UpperChain T)} {csp limit : ℕ}
    (run : Sites.Repaired s arr back rows K csp limit) (large : 37≤csp) (model : RoofSite S T U G a.point.1 b.point.1) :
    s.SingleCase prior l r arr back rows csp (limit+prior.energy+(11+2*csp)*v.fresh.length+417+2*(∑ t∈S, (phase S V all.selected t).credit csp)+(∑ t∈V, (phase V S (prior.selections.image PointCertificate.origin) t).credit csp)) := by
  obtain ⟨start,raw,pass,z,es,_,tile,account,log,saved,eqs,_,kept,_,_,out,last,look,second,effort,cover,paid,bound⟩ := run
  obtain ⟨core,energy⟩ := paid.store
  refine ⟨start,raw,pass,z,es,tile,account,log,eqs,out,last,look,second,effort,core,cover,paid,energy,?_⟩
  intro d x f other placed
  have answer : Nonempty (WindowResult v s prior rows l r raw core.blocks (siteOrigins raw) z.saved core.energy (fun csp => (8+csp)*v.fresh.length+417) 2) := by
    cases d
    · exact h.left_pair model other pass tile saved core placed
    · exact h.right_pair model other pass tile saved core placed
  obtain ⟨result⟩ := answer
  have settled := result.settle h kept csp large
  have bank := result.stored
  have factor : (8+csp)*v.fresh.length+(csp+3)*v.fresh.length=(11+2*csp)*v.fresh.length := by ring
  refine ⟨result.start,result.stop_,result.forward,result.reverse,result.work,result.source.1,result.source.2,result.marks,result.survived,?_⟩
  dsimp only at bound settled ⊢
  rw [←result.marks] at bound
  omega

end DCH.Merger.Historical
