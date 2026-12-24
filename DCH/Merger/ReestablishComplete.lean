module

public import DCH.Merger.SecondTrace
public import DCH.Merger.ReestablishBalancedBudget
public import DCH.Merger.ReestablishWindowCases
public import DCH.Merger.ReestablishSingleExecution
import Mathlib.Tactic

/-! Both complete directional archives and the end-to-end cost of the two roof passes for every bracketed two-neighbor source splice. -/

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

def Sites.Local.Complete {a b p q : Old} {all : Sites table a b} (s : all.Local p q) (v : SpliceView) (prior : Opposite (K:=K) oldTab all.bands)
    (arr : ColumnArray (UpperChain U)) (back : ColumnArray (UpperChain T)) (rows : CandidateTable T) (l r : Point) (csp limit : ℕ) : Prop :=
  ∃ (initial : Updated T U G p) (raw : List (SiteBand S T G)) (pass : Pass (sharpWindows S U) s.live initial arr raw) (z : Expenses) (es : List (PhaseEvent S T G)),
    SiteBand.Tiling U p.point.1 q.point.1 raw ∧ Account (sharpWindows S U) pass z es ∧ DispatchLog (sharpWindows S U) p.point.1 q.point.1 es ∧
    (∀ u : Point, u.1∈Icc p.point.1 q.point.1 → ((∃ e∈raw.flatMap SiteBand.handles,e.point=u) ↔ u∈upperHull S ∧ u∈upperHull T)) ∧
    let bands := (SiteBand.fuse raw).filter (fun b => !b.fringe)
    ∃ (pieces : List (List (CertifiedPiece S T G K))) (last : ColumnArray (UpperChain T)) (lookup : ℕ)
      (second : StoredSecond (sharpWindows T D) rows back bands last pieces lookup) (effort : ℕ) (core : Opposite (K:=K) rows bands),
      bands.Forall₂ (fun b ps => CertifiedPiece.Tiles b.lo b.hi ps) pieces ∧ SecondCosts (sharpWindows T D) second effort ∧ core.energy≤effort ∧
        (∃ steps, SecondTrace (sharpWindows T D) rows back core last lookup steps ∧ steps+core.energy=effort) ∧
        ∃ (start stop_ : New) (forward : Sites table start stop_) (reverse : Opposite (K:=K) rows forward.bands) (work : ℕ),
          start.point=a.point ∧ stop_.point=b.point ∧ forward.selected=(all.selected\s.live.selected)∪siteOrigins raw ∧
          (∀ u∈T, u∈prior.selections.image PointCertificate.origin → u∈reverse.selections.image PointCertificate.origin) ∧
          ∃ patch : ArchivePatch s forward raw.length,
          let view := arr.splitSites s.live.cuts
          let phaseWork := view.work+(view.cuts.map (fun row => SplitArray.potential row.1.keys.size)).sum+SplitArray.potential view.last.keys.size+
            z.rounds+z.visits+z.rayWork+lookup+(effort-core.energy)+SplitArray.potential last.keys.size+work
          let bank := forward.energy+reverse.energy+
            7*(∑ t∈S, (phase S T forward.selected t).credit csp)+(∑ t∈T, (phase T S (reverse.selections.image PointCertificate.origin) t).credit csp)
          (patch.old.low.point.1<l.1 ∧ r.1<patch.old.high.point.1) ∧
          p.point.1<q.point.1 ∧ patch.old.Reached l r ∧ core.blocks <:+: reverse.blocks ∧
          LocatedTrace v p.point q.point prior.blocks (SiteBand.fuse raw) core.blocks reverse.blocks work s.before.spans s.after.spans ∧
          ClosedFrom patch.old raw patch.window.live.bands ∧ patch.low.point.1<patch.high.point.1 ∧ raw.length≤phaseWork+168 ∧
          patch.old.localPart.live.records.length≤26 ∧
          PublicationBudget patch.old.localPart.live.records.length patch.window.live.records.length phaseWork bank limit ∧
          (∀u∈S, u∈all.selected → u∈interior (upperClosure T) → u∈forward.selected) ∧
          ∀ (edit : SpliceView), edit.Valid V T → upperClosure T⊆upperClosure V →
            ∀ entryWork fee, entryWork+limit≤all.energy+prior.energy+
              7*(∑z∈S,(phase S V all.selected z).credit csp)+
              (∑z∈V,(phase V S (prior.selections.image PointCertificate.origin) z).credit csp)+fee →
            ∀ retireCost emitCost, entryWork+phaseWork+retireCost*patch.old.localPart.live.records.length+
                emitCost*patch.window.live.records.length+(emitCost+1)*archivePotential S T forward.selected
                  (reverse.selections.image PointCertificate.origin) forward.energy reverse.energy csp ≤
              (emitCost+1)*archivePotential S V all.selected (prior.selections.image PointCertificate.origin) all.energy prior.energy csp+
                (emitCost+1)*(fee+6*((csp+3)*edit.fresh.length))+26*retireCost+170*emitCost

theorem Sites.Repaired.complete_archive {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) oldTab all.bands}
    (h : FringeInput s prior v l r T) {arr : ColumnArray (UpperChain U)} {back : ColumnArray (UpperChain T)} {csp limit : ℕ}
    (run : Sites.Repaired s arr back rows K csp limit) (large : 37≤csp) (model : RoofSite S T U G a.point.1 b.point.1) :
    s.Complete v prior arr back rows l r csp (limit+prior.energy+(19+3*csp)*v.fresh.length+834+4*(∑ t∈S, (phase S V all.selected t).credit csp)+(∑ t∈V, (phase V S (prior.selections.image PointCertificate.origin) t).credit csp)) := by
  obtain ⟨start,raw,pass,z,es,_,tile,account,log,saved,eqs,_,kept,_,_,out,last,look,second,effort,cover,paid,bound⟩ := run
  obtain ⟨core,steps,trace,spent⟩ := paid.trace
  have energy : core.energy≤effort := by omega
  refine ⟨start,raw,pass,z,es,tile,account,log,eqs,out,last,look,second,effort,core,cover,paid,energy,⟨steps,trace,spent⟩,?_⟩
  obtain ⟨result⟩ := h.window model pass tile saved core
  have settled := result.settle h kept csp large
  have bank := result.stored
  have factor : 2*((8+csp)*v.fresh.length+417)+(csp+3)*v.fresh.length=(19+3*csp)*v.fresh.length+834 := by ring
  refine ⟨result.start,result.stop_,result.forward,result.reverse,result.work,result.source.1,result.source.2,result.marks,result.survived,result.patch,?_⟩
  have short := (Sites.choice_size s h.edit h.left h.right h.first h.last (Finset.union_comm S V ▸ h.oldGP)
    h.oldDis.symm h.cuts h.shrink h.owners h.owned h.separate h.apart h.spaced).1
  obtain ⟨oldCount,newCount⟩ := result.patch.publication_volume account short
  dsimp only at bound settled ⊢
  rw [←result.marks] at bound
  refine ⟨result.bracket,h.width,result.reached,result.within,result.trace,result.closed,?_,?_,oldCount,?_,?_⟩
  · rw [result.patch.lowColumn,result.patch.highColumn]
    exact ((result.patch.old.left.sites table).order.trans_lt h.width).trans_le (result.patch.old.right.sites table).order
  · have produced := account.output_volume
    omega
  · exact publication_budget oldCount (by omega) (by omega)
  constructor
  · intro u _ old inside
    rw [result.marks]
    by_cases m : u∈s.live.selected
    · exact Finset.mem_union_right _ (kept u m inside)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨old,m⟩)
  · intro view ed shrinks extra fee charge retireCost emitCost
    apply PublicationBudget.balanced ed shrinks result.survived _ charge retireCost emitCost
    exact publication_budget oldCount (by omega) (by omega)

end DCH.Merger.Historical
