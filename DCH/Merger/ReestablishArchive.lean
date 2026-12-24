module

public import DCH.Merger.MixedTwoPhase
public import DCH.Merger.RetainedArchive
import Mathlib.Tactic

/-! Restore both directional certificates on an ordinary working slab.
The saved splitters, endpoint handles, returned selected points and
accounting all refer to the same two executed refinements. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "U" => discretize T G
local notation "D" => discretize S K

theorem SiteBand.Fused.closed_ends {l r : ℝ} {F : List (SiteBand S T G)} (clean : SiteBand.Fused U l r F)
    (guards : roof (UpperChain S) l≤roof (UpperChain U) l ∧ roof (UpperChain S) r≤roof (UpperChain U) r) :
    F.filter (fun b => !b.fringe)=F := by
  apply List.filter_eq_self.mpr
  intro b mem
  have sound := (clean.tiling.restrictions b mem).1
  have ends := clean.ends _ mem
  cases b with
  | ordinary => rfl
  | reversed a b =>
    cases a with
    | cut x =>
      have eq : x=l := ends.1 rfl
      exact (sound.1.not_ge (eq ▸ guards.1)).elim
    | equality e =>
      cases b with
      | cut x =>
        have eq : x=r := ends.2 rfl
        exact (sound.2.1.not_ge (eq ▸ guards.2)).elim
      | equality => rfl

theorem SiteBand.Tiling.pieces {l r : ℝ} {F : List (SiteBand S T G)} (tile : SiteBand.Tiling U l r F)
    {R : List (List (CertifiedPiece S T G K))} (cover : F.Forall₂ (fun b ps => CertifiedPiece.Tiles b.lo b.hi ps) R) :
    CertifiedPiece.Tiles l r R.flatten := by
  induction tile generalizing R with
  | nil => cases cover; rfl
  | cons _ _ _ _ ih => cases cover with | cons h rest => exact h.append (ih rest)

namespace Historical

theorem Sites.Repaired.mono {a b p q : Old} {all : Sites table a b} {s : all.Local p q}
    {arr : ColumnArray (UpperChain U)} {revArr : ColumnArray (UpperChain T)} {tab : CandidateTable T}
    {csp limit next : ℕ} (run : Sites.Repaired s arr revArr tab K csp limit) (more : limit≤next) :
    Sites.Repaired s arr revArr tab K csp next := by
  obtain ⟨st,F,pass,z,es,h,tile,cost,log,saved,eqs,new_,kept,fringe,ends,out,last,look,trace,steps,cover,paid,bound⟩ := run
  exact ⟨st,F,pass,z,es,h,tile,cost,log,saved,eqs,new_,kept,fringe,ends,out,last,look,trace,steps,cover,paid,bound.trans more⟩

/-- Both passes close every site when the working guards survive. This
condition is observable at the two post-edit vertical incidences. It
also admits inward guards whose old equalities remain on the new hull. -/
theorem Sites.Repaired.restore {a b p q : Old} {all : Sites table a b} {s : all.Local p q}
    {arr : ColumnArray (UpperChain U)} {revArr : ColumnArray (UpperChain T)} {tab : CandidateTable T}
    {csp limit : ℕ} (run : Sites.Repaired s arr revArr tab K csp limit)
    (model : RoofSite S T U G p.point.1 q.point.1) (width : p.point.1<q.point.1)
    (guards : roof (UpperChain S) p.point.1≤roof (UpperChain U) p.point.1 ∧
      roof (UpperChain S) q.point.1≤roof (UpperChain U) q.point.1) :
    ∃ (start : Updated T U G p) (F : List (SiteBand S T G)) (first : Pass (sharpWindows S U) s.live start arr F)
      (z : Expenses) (log : List (PhaseEvent S T G)) (l r : New) (next : Sites table l r),
      Account (sharpWindows S U) first z log ∧ DispatchLog (sharpWindows S U) p.point.1 q.point.1 log ∧
      (∀ u : Point, u.1∈Icc p.point.1 q.point.1 →
        ((∃ e∈F.flatMap SiteBand.handles, e.point=u) ↔ u∈upperHull S ∧ u∈upperHull T)) ∧
      l.point.1=p.point.1 ∧ r.point.1=q.point.1 ∧ next.bands=SiteBand.fuse F ∧ next.energy=z.saved ∧
      PhaseEvent.selections log⊆next.selected ∧
      (∀ z∈s.live.selected, z∈interior (upperClosure T) → z∈next.selected) ∧
      ∃ (out : List (List (CertifiedPiece S T G K))) (last : ColumnArray (UpperChain T)) (look : ℕ)
        (second : StoredSecond (sharpWindows T D) tab revArr (SiteBand.fuse F) last out look) (effort : ℕ),
        CertifiedPiece.Tiles p.point.1 q.point.1 out.flatten ∧
        (∀ ps∈out.flatten, Nonempty (ps.Archived table tab)) ∧ SecondCosts (sharpWindows T D) second effort ∧
        let sel := (all.selected \ s.live.selected)∪next.selected
        let view := arr.splitSites s.live.cuts
        view.work+(view.cuts.map (fun row => SplitArray.potential row.1.keys.size)).sum+SplitArray.potential view.last.keys.size+
        z.rounds+next.energy+z.visits+z.rayWork+look+effort+SplitArray.potential last.keys.size+s.before.energy+s.after.energy+
        3*(∑ z∈S, (phase S T sel z).credit csp)≤limit := by
  obtain ⟨start,F,pass,z,log,_,tile,cost,dispatch,_,eqs,new_,kept,_,_,out,last,look,trace,effort,cover,paid,bound⟩ := run
  have clean := SiteBand.fuse_correct tile model
  have complete := clean.closed_ends guards
  have transfer {X Y : List (SiteBand S T G)} (eq : X=Y)
      (c : StoredSecond (sharpWindows T D) tab revArr X last out look) (h : SecondCosts (sharpWindows T D) c effort) :
      ∃ c : StoredSecond (sharpWindows T D) tab revArr Y last out look, SecondCosts (sharpWindows T D) c effort := by
    subst Y
    exact ⟨c,h⟩
  obtain ⟨trace,paid⟩ := transfer complete trace paid
  rw [complete] at cover
  have available : Available table (SiteBand.fuse F) := fun a b mem => pass.available a b ((SiteBand.fuse_normal a b).mp mem)
  obtain ⟨l,starts⟩ := updated_guard start guards.1
  obtain ⟨r,temporary,shape,ends⟩ := of_fused clean available guards l starts
  obtain ⟨next,bands,_,energy⟩ := cost.restored temporary shape
  have origins : siteOrigins F=next.selected := by
    rw [←fuse_origins,←bands,next.nonempty_origins (starts ▸ ends ▸ width)]
  refine ⟨start,F,pass,z,log,l,r,next,cost,dispatch,eqs,starts,ends,bands,energy,origins ▸ new_,
    origins ▸ kept,out,last,look,trace,effort,clean.tiling.pieces cover,trace.archived available,paid,?_⟩
  simpa only [energy,←origins] using bound

end Historical
end DCH.Merger
