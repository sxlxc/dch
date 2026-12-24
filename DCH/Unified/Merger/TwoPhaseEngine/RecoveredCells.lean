module
public import DCH.Unified.Merger.TwoPhaseEngine.ForwardSlab
public import DCH.Unified.Merger.TwoPhaseEngine.CellCertificate
public import DCH.Merger.ReestablishWindowCases
import Mathlib.Tactic

/-! Restore the geometric witness for each normal band directly from the
machine's cell trace. The candidate table can be chosen independently of
the slice used during the run because coverage is a pointwise property. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Second
open DCH.Merger Overlay Set OracleArray
open scoped Classical
variable {S T U : Finset Point} {H : Finset Shortcut} {l r : ℝ}
  {W : EdgeWindows S U} {raw : List (SiteBand S T H)} {es : List (PhaseEvent S T H)} {n : ℕ}

private theorem rebuild (table : CandidateTable S) {p q : SiteEnd S T H} {s : PayloadState S}
    (v : (StoredBand.normal p q s).Valid) : Nonempty (Archived table p q) := by
  obtain ⟨rows,ord,bits,cov⟩ := v
  have covers := rows.search_covered (p:=p) (q:=q) bits cov
  let a := ColumnArray.build (UpperChain S) (upperChain_increasing S)
  have ok (x : ℝ) : a.Valid x := ColumnArray.valid_build (upperChain_increasing S) _
  have found := table.interval_correct a p.point q.point ord.1.le (ok _) (ok _)
  have frame := CandidateFrame.start table a p.point q.point ord.1.le (ok _) (ok _)
  let f := PayloadQuery.fresh (p:=p) (q:=q) found
  rcases f.dichotomy with hp|hr
  · obtain ⟨pause⟩ := hp
    exact ⟨⟨pause.saved,⟨found,ord,f.bits,pause.covered⟩,frame⟩⟩
  obtain ⟨pivot⟩ := hr
  have free := f.uncolored pivot.rank pivot.bound pivot.free
  have mem := List.getElem_mem (show pivot.rank < (table.interval a p.point q.point).handle.items.length by simpa [PayloadState.fresh] using pivot.bound)
  erw [Slice.atIndex _ _ pivot.bound] at mem
  exact False.elim ((covers _ (found.contained _ mem)).elim free.1 free.2)

theorem Fragments.available (f : Fragments W l r raw es n) (g : RoofSite S T U H l r)
    (table : CandidateTable S) : DCH.Merger.Available table raw := by
  induction f with
  | nil => exact fun _ _ m => by simp at m
  | reverse a b _ width _ ih =>
    intro p q m
    exact ih (g.restrict width.le le_rfl) p q ((List.mem_cons.mp m).resolve_left (by simp))
  | @normal _ p q s cells _ _ _ _ trace width tail ih =>
    refine Available.append ?_ (ih (g.restrict width le_rfl))
    have valid := (trace.certificate (g.restrict le_rfl tail.span)).2
    intro u v m
    obtain ⟨x,mx,e⟩ := List.mem_map.mp m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp my
    cases z with
    | inverted => cases e
    | normal a b t =>
      obtain ⟨rfl,rfl⟩ := Band.normal.inj (SiteBand.ordinary.inj e)
      exact rebuild table (valid _ mz).1

theorem archive_credit (table : CandidateTable S) (w : DCH.Merger.Available table raw) :
    ∃ k, SavedCredit table raw k := by
  induction raw with
  | nil => exact ⟨0,⟨.nil⟩⟩
  | cons b bs ih =>
    obtain ⟨k,⟨ledger⟩⟩ := ih (fun p q m => w p q (.tail _ m))
    cases b with
    | reversed => exact ⟨_,⟨ledger⟩⟩
    | ordinary c =>
      cases c with
      | inverted => exact ⟨_,⟨ledger⟩⟩
      | normal p q =>
        obtain ⟨cell⟩ := w p q List.mem_cons_self
        exact ⟨_,⟨.cons cell ledger⟩⟩

end DCH.Unified.Merger.TwoPhaseEngine.Second
