module

public import DCH.Merger.Machine.ScanPivotResult
import Mathlib.Tactic

/-! A pivot retains the label on the record it just found. The indexing in labels specifies which labels accompany the candidate rows in the splitter. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
open OracleArray ProtectedSearch Cslib.Algorithms.Lean
open scoped Classical
variable {n : ℕ} {c : ProtectedColoring n} {α : Type} {i : ℕ}

open Historical Overlay Publish
variable {S T : Finset Point} {G : Finset Shortcut}
  {p q : SiteEnd S T G} {s : PayloadState S} {f : PayloadQuery s p q}
local notation "W" => sharpWindows S (discretize T G)

def labels (r : Router) (s : PayloadState S) (i : ℕ) :=
  r.choose (s.rows.first+(i-1))

def Returned (r : Router) {s : PayloadState S} {p q : SiteEnd S T G}
    (f : PayloadQuery s p q) (ref : PhaseRef) :=
  Inspections (s.rows.oracle (fun v => v.test p.redExit q.blueExit) f.colors f.bits)
    (labels r s) (s.state.shrink f.change) f.answer.2 (some (some ref))

theorem pivot {r : Router} {ref : PhaseRef} (a : PayloadPivot f)
    (hit : r.choose (s.rows.first+a.rank)=some ref) : Returned r f ref := by
  have h := a.observed
  let reads := s.rows.oracle (fun v => v.test p.redExit q.blueExit) f.colors f.bits
  let start := s.state.shrink f.change
  have log := inspected reads (labels r s) start
  unfold Returned PayloadQuery.answer Slice.query
  unfold PayloadQuery.answer Slice.query at h
  dsimp only at h ⊢
  change Inspections reads (labels r s) start _ _
  cases eq : (OracleArray.State.query reads start).reply with
  | pause =>
    unfold reads start at eq
    rw [eq] at h
    contradiction
  | split i ok =>
    rw [eq,retain] at log
    unfold reads start at eq
    rw [eq] at h
    change Slice.Answer.cut (s:=s.rows) i ok=Slice.Answer.cut (a.rank+1) a.free at h
    obtain rfl := Slice.Answer.cut.inj h
    simpa only [labels,Nat.add_sub_cancel,hit] using log

end DCH.Merger.Physical.PaperReplace.EqualityIndex.Pivot
