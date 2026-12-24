module
public import DCH.Unified.Merger.ColumnRay.SliceVertical
public import DCH.Unified.Merger.ColumnRay.PaddedWindows
public import DCH.Unified.Merger.ColumnRay.GateRun
public import DCH.Unified.Merger.ColumnRay.Engine
public import DCH.Unified.Merger.ColumnRay.Coverage
public import DCH.Unified.Merger.ColumnRay.SplitVertical
public import DCH.Unified.Merger.ColumnRay.Windows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical

/- The tree carries its physical degree credits and an independent size
reserve. The latter covers the two-ended search and the logarithmic term
in the verified physical split. Only strictly interior, visited columns
are charged. The terminal comparison and both boundary columns are
included in the fixed overhead per ray. -/

open DisjointCoreFront PerturbCmp DisjointCoreTwoPhase.Scan

/-- Project the cache pointers, route, semantic bound and the local
orientation clause of the archive invariant from either child. -/
theorem Done.fields {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
    {x : Data} {sd back : Bool} {τ : Params} {j : Shot} {h : Rows}
    (result : Done x sd τ c j back h) :
    ∃ (a : Loc) (b : Option Loc) (rt : Option ℕ) (row : Record), h.lookup j.line.addr = some row ∧
      row 0 = .ptr j.line.a.cache ∧ row 1 = .ptr j.line.b.cache ∧
      row 2 = .ptr a.cache ∧ row 3 = DCH.Unified.JoinDelete.optPtr (b.map Loc.cache) ∧
      row 4 = DCH.Unified.JoinDelete.optPtr rt ∧
      (installHit (j.bound back) j.line a b rt).matches τ back (.selected c) ∧
      ∀ y ∈ b, Oriented x sd a y := by
  obtain ⟨a,b,rt,_,_,_,_,line,cert,orient⟩ := result
  have eq : boundary (finished j.site back j.line a b rt) back =
      installHit (j.bound back) j.line a b rt := by cases back <;> rfl
  rw [eq] at cert orient
  exact ⟨a,b,rt,_,line,rfl,rfl,rfl,rfl,rfl,cert,orient _ rfl _ rfl⟩

theorem registers : DisjointCoreTwoPhase.R_tp ≤ R_col := le_rfl

end DCH.Unified.Merger.ColumnRay
