module
public import DCH.Unified.Merger.TwoPhaseEngine.CellBands
public import DCH.Unified.Merger.TwoPhaseEngine.RefineLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open DCH.Merger OracleArray Overlay Set
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
local notation "End" => SiteEnd S T H
local notation "Cert" => PointCertificate S T H
local notation "Ev" => PhaseEvent S T H


open DisjointCore PerturbCmp
variable {p q : SiteEnd S T H} {s : PayloadState S} {F : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {ys : List SiteData} {τ : Params} {tab : CandidateTable S}

theorem CellTrace.slab (run : CellTrace W p q s F es)
    (model : RoofSite S T U H p.point.1 q.point.1)
    {a b : End} {u : PayloadState S} (m : .normal a b u ∈ F) :
    Nonempty (SlabWitness S T H a.toRight b.toLeft) :=
  ((run.certificate model).2 _ m).2.1

private theorem aligned_saved {cells : StoredSites p q} (cert : Saved F cells)
    (rows : List.Forall₂ (Refine.Matches τ) F ys)
    (available : ∀ a b st, StoredBand.normal a b st ∈ F →
      CandidateFrame tab a.point b.point st.rows) :
    ∃ held : HeldSites tab p q, aligned τ held ys ∧
      cellBands held = (F.map StoredBand.band).map SiteBand.ordinary := by
  induction cert generalizing ys with
  | done a => cases rows;exact ⟨.done _,rfl,rfl⟩
  | step u ok rest ih =>
    cases rows with
    | cons head tail =>
      obtain ⟨held,model,eq⟩ := ih tail (fun a b st h => available a b st (.tail _ h))
      obtain ⟨lo,hi,pts,_⟩ := head
      refine ⟨.step (.payload ⟨u,ok,available _ _ u List.mem_cons_self⟩) held,
        ⟨lo,hi,pts,model⟩,?_⟩
      rw [cellBands,eq];rfl

/-- Construct the actual archived cells, with exactly the payload rows
matched by the loop, without recomputing a logical pivot sequence. -/
theorem CellTrace.held (run : CellTrace W p q s F es)
    (model : RoofSite S T U H p.point.1 q.point.1)
    (frame : CandidateFrame tab p.point q.point s.rows)
    (rows : List.Forall₂ (Refine.Matches τ) F ys) :
    ∃ held : HeldSites tab p q, aligned τ held ys ∧
      SiteBand.Tiling U p.point.1 q.point.1 (cellBands held) := by
  have normal (e f : EdgeEquality S T H) (m : .inverted e f ∈ F) : False := by
    clear run
    induction rows with
    | nil => cases m
    | cons h _ ih =>
      rcases List.mem_cons.mp m with eq|mem
      · subst_vars;exact h
      exact ih mem
  obtain ⟨_,cert⟩ := run.saved normal
  obtain ⟨held,al,eq⟩ := aligned_saved cert rows (fun a b st h =>
    (run.archives tab frame a b st h).2)
  exact ⟨_,al,eq.symm ▸ run.tiling model⟩

end DCH.Unified.Merger.TwoPhaseEngine
