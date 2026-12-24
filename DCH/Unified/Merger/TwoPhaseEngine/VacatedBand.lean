module
public import DCH.Unified.Merger.TwoPhaseEngine.SingleWindow
import Mathlib.Tactic

/-! After a singleton edit, one stationary site has a lower endpoint
above the edited lane. A job using the same header would need the old
column to stay in the edited upper closure. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp Overlay Filter PhysMergerStep DisjointCoreTwoPhase ColumnRay Historical CutList
open scoped Classical

namespace Cursor


variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {tab : CandidateTable S} {a d : SiteEnd S V H} {view : SpliceView}
  {hist : List (Bool × SiteData)} {c : ℝ}

private theorem Vacated.forward (gap : Vacated S V T c)
    (inside : a.point.1 < c ∧ c ≤ d.point.1)
    (sound : (Band.normal a d).Sound (discretize V H)) :
    a.point ∉ upperVertices S ∧ a.point ∉ upperClosure T := by
  obtain ⟨l,top,away,lt,clear⟩ := gap
  apply clear a.point _ (site_height a)
  refine ⟨lt_of_not_ge ?_,inside.1⟩
  intro le
  have range : l.1 ∈ Set.Icc a.point.1 d.point.1 := ⟨le,lt.le.trans inside.2⟩
  have mem : l ∈ upperClosure (discretize V H) := closure_iff_roof.mpr
    ⟨span_between (endpoint_mem a) (endpoint_mem d) range,
      (RoofSite.vertex_height top).le.trans (sound.2 l.1 range)⟩
  rw [discretize_exact] at mem
  exact away (mem_clippedRegion.mp mem).1

theorem Vacated.stationary (gap : Vacated S V T c) (sites : Sites tab a d)
    (aligned : sites.bands.Forall₂ (HistoricalRow τ view L) hist)
    (inside : a.point.1 < c ∧ c < d.point.1)
    (above : roof (UpperChain S) c < roof (UpperChain (discretize V H)) c)
    (span : InnerSpan (UpperChain (discretize V H)) c) :
    ∃ z ∈ stream false hist, ∃ e : EdgeEquality S V H,
      z.lo.matches τ false (.equality e) ∧ e.point ∉ upperClosure T := by
  induction sites generalizing hist with
  | done => exact (inside.1.not_ge inside.2.le).elim
  | @step a b d cell tail ih =>
    rw [Sites.bands] at aligned
    cases aligned with
    | @cons _ rz _ rest row more =>
      obtain ⟨tag,z⟩ := rz
      by_cases reach : c ≤ b.point.1
      · cases cell with
        | forward i j _ sound =>
          cases tag
          · obtain ⟨no,away⟩ := gap.forward ⟨inside.1,reach⟩ sound
            cases a with
            | selected p => exact (no p.rays.vertex).elim
            | equality e => exact ⟨z,List.mem_cons_self,e,row.1,away⟩
          exact row.elim
        | reverse l r width below =>
          have right : c ≤ r.point.1 := reach
          rcases right.eq_or_lt with eq|lt
          · exfalso
            rw [eq,←r.height] at above
            rw [eq] at span
            apply r.facing.2
            rw [←discretize_exact]
            exact interior_iff_roof.mpr ⟨span,above⟩
          exact (above.asymm (below c ⟨inside.1,lt⟩)).elim
      obtain ⟨w,mem,bad⟩ := ih more ⟨lt_of_not_ge reach,inside.2⟩
      refine ⟨w,?_,bad⟩
      cases tag
      · exact .tail _ mem
      exact mem

theorem Vacated.incompatible (gap : Vacated S V T c) (sites : Sites tab a d)
    (aligned : sites.bands.Forall₂ (HistoricalRow τ view L) hist)
    (inside : a.point.1 < c ∧ c < d.point.1)
    (above : roof (UpperChain S) c < roof (UpperChain (discretize V H)) c)
    (span : InnerSpan (UpperChain (discretize V H)) c)
    (oldGP : GeneralPosition (S ∪ V : Finset Point)) (oldDis : Disjoint S V)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T) :
    ∃ z ∈ stream false hist, ∃ e : EdgeEquality S V H,
      z.lo.matches τ false (.equality e) ∧ e.point ∉ upperClosure T ∧
      ∀ {K}, ¬ ∃ i : SiteEnd S T K, z.lo.matches τ false i := by
  obtain ⟨z,mem,i,low,away⟩ := gap.stationary sites aligned inside above span
  refine ⟨z,mem,i,low,away,?_⟩
  change (SiteEnd.equality i).point ∉ upperClosure T at away
  rintro K ⟨a,now⟩
  have hit := endpoint_mem a
  rw [discretize_exact] at hit
  rw [same_point (same_column oldGP oldDis gp dis low now)] at away
  exact away (mem_clippedRegion.mp hit).1

end Cursor

end DCH.Unified.Merger.TwoPhaseEngine
