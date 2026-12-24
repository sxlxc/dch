module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FragmentOrder
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.ArchiveOrder
open DCH.Merger Historical Overlay Fusion
open scoped Classical

variable {S T U V : Finset Point} {H D : Finset Shortcut} {tab : CandidateTable S}
    {W : EdgeWindows S U} {bs : List (SiteBand S T H)} {p q : SiteEnd S V D}

theorem Ordered.vacant {m : ℕ} (h : Ordered bs m) : Ordered bs 1 := by
  obtain ⟨ops,ok,len,run⟩ := h
  exact ⟨ops,ok,len,fun slot stack free => run slot stack (fun _ => free (by decide))⟩

theorem reverse (lo hi : ReverseEnd S T H) : Ordered [.reversed lo hi] 1 := by
  cases lo <;> cases hi
  all_goals first | exact (direct [] 0 (by simp)).suffix _ _ | apply direct; simp [allowed]

theorem stored {c : StoredCell p q} {a b} (run : StoredCellRun W c a b bs) :
    Ordered bs 1 := by
  cases run with
  | opened _ _ _ _ _ _ _ _ h => exact (payload h).vacant
  | suspended _ _ _ _ _ _ _ _ h =>
    cases h with
    | retained => apply direct; simp [allowed]
    | reopened _ _ _ _ left right => exact (payload left).append (payload right).vacant

theorem cell {c : Cell tab p q} {a b} (step : Historical.Step W c a b bs) :
    Ordered bs 1 := by
  cases step with
  | reverse => exact reverse ..
  | forward _ _ _ _ _ _ _ run =>
    exact stored run

theorem pass {sites : Sites tab p q} {a arr} (run : Historical.Pass W sites a arr bs) :
    Ordered bs 1 := by
  induction run with
  | done => exact direct _ _ (by simp)
  | step _ _ _ _ front _ ih => exact (cell front).append ih

/-- There is one header per raw band. A suffix cannot be pushed directly.
The one-slot execution finishes with no outstanding suffix and the
coalescer reads exactly the reverse of the historical pass. -/
theorem scan {sites : Sites tab p q} {a arr} (run : Historical.Pass W sites a arr bs) :
    ∃ ops stack, ops.all allowed ∧ writes ops = bs.length ∧
      execute ops none [] = some (none,stack) ∧ stack = bs.reverse ∧
      (scanBands stack).2 = ArchiveWindow.interiorBands bs := by
  obtain ⟨ops,ok,len,go⟩ := pass run
  exact ⟨ops,bs.reverse,ok,len,by simpa using go none [] (fun _ => rfl),rfl,
    congrArg Prod.snd (scanBands_spec bs)⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.ArchiveOrder
