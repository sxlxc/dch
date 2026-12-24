module

public import DCH.Merger.DispatchReserve
public import DCH.Merger.SpliceSlabBudget
import Mathlib.Tactic

/-! Pay for the second-phase site lookups from the actual recursion
which produced them, including the number of leaves, endpoint scans,
and reopened suspended splitters. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter
open scoped Classical

variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "Old" => SiteEnd S V K
local notation "IE" => InitialEnd S T U H

theorem OpenExpenses.outputs {W : EdgeWindows S U} {p q : IE} {s F z} {run : PayloadInitial W p q s F}
    (ex : OpenExpenses W run z) : F.length≤2*z.events+z.scans+1 := by
  induction ex with
  | collapsed => simp
  | refined run es log ord size => simpa using size.size
  | allLeft | allRight => simp
  | prefixStep _ _ _ _ _ _ _ _ ih | suffixStep _ _ _ _ _ _ _ _ ih =>
    simp only [List.length_cons,List.length_append,List.length_nil,Expenses.edge]; omega

theorem ResumeExpenses.outputs {W : EdgeWindows S U} {p q : PointCertificate S V K} {s : PayloadState S}
    {a : Former p T U H} {b : Former q T U H} {F z} {run : ResumeRun W s a b F}
    (ex : ResumeExpenses W s run z) : F.length≤2*z.events+5 := by
  cases ex with
  | retained c d ep eq run es trace ordered size => have := size.size; simp; omega
  | @reopened F G m n left right inv o t cl l r a b =>
    have L := a.outputs
    have R := b.outputs
    have cap (v : IE) : v.inversions≤1 := by cases v <;> simp [InitialEnd.inversions]
    have scans {p q : IE} {sl bs z} {g : PayloadInitial W p q sl bs} (data : OpenExpenses W g z) : z.scans≤2 := by
      have := data.scans_bound; have := cap p; have := cap q; omega
    have := scans a; have := scans b
    simp only [Expenses.reopen,Expenses.join,List.length_append]
    omega

theorem CellExpenses.outputs {W : EdgeWindows S U} {p q : Old} {c : StoredCell p q}
    {a : Updated T U H p} {b : Updated T U H q} {F z} {run : StoredCellRun W c a b F}
    (ex : CellExpenses W run z) : F.length≤2*z.events+5 := by
  cases ex with
  | suspended _ _ _ _ _ _ _ _ _ paid => exact paid.outputs
  | opened p q s rows edge ord a b r paid =>
    have bound := paid.outputs
    have scans := paid.scans_bound
    have cap (v : IE) : v.inversions≤1 := by cases v <;> simp [InitialEnd.inversions]
    have := cap a.current; have := cap b.current; omega

theorem DispatchExpenses.outputs {W : EdgeWindows S U} {p q : Old} {ss : StoredSites p q} {a : Updated T U H p} {arr F z}
    {pass : StoredDispatch W ss a arr F} (ex : DispatchExpenses W pass z) : F.length≤2*z.events+5*ss.cuts.length := by
  induction ex with
  | done => simp [StoredSites.cuts]
  | step _ _ _ _ _ _ paid _ ih =>
    have front := paid.outputs
    simp only [List.length_append,Expenses.join,StoredSites.cuts,List.length_cons]; omega

theorem SiteBand.fuse_length (xs : List (SiteBand S T H)) : (SiteBand.fuse xs).length≤xs.length := by
  have add (b : SiteBand S T H) (tail : List (SiteBand S T H)) : (SiteBand.put b tail).length≤tail.length+1 := by
    unfold SiteBand.put
    split <;> simp
  induction xs with
  | nil => simp [SiteBand.fuse]
  | cons b xs ih =>
    change (SiteBand.put b.normalize (SiteBand.fuse xs)).length≤xs.length+1
    exact (add ..).trans (Nat.add_le_add_right ih 1)

local notation "Ev" => PhaseEvent S T H

theorem dispatch_output_payment {p q : Old} {ss : StoredSites p q} {a : Updated T U H p} {arr F}
    (pass : StoredDispatch (sharpWindows S U) ss a arr F) (model : RoofSite S T U H p.point.1 q.point.1)
    (cuts : ∀ h∈H, h.Local (upperClosure S) (upperClosure T)) (old : Finset Point) (csp : ℕ) (large : 87≤csp)
    (shrunk : upperClosure T⊆upperClosure V) (past : ∀ v∈upperVertices S, v.1∈Ioo p.point.1 q.point.1 → v∈interior (upperClosure V))
    (covers : ∀ v∈upperVertices S, v.1∈Ioo p.point.1 q.point.1 → v∈old → v.1∈ss.cuts) :
    ∃ (z : Expenses) (es : List Ev), DispatchExpenses (sharpWindows S U) pass z ∧ DispatchLog (sharpWindows S U) p.point.1 q.point.1 es ∧ (es.map (PhaseEvent.work (sharpWindows S U))).sum=z.rayWork ∧
      ∀ new : Finset Point, PhaseEvent.selections es ⊆ new → (∀ v∈S, v∈old → v∈interior (upperClosure T) → v∈new) →
      23*(SiteBand.fuse F).length+z.rounds+z.saved+z.visits+z.rayWork+(∑ v∈S, (phase S T new v).credit csp) ≤
      ss.energy+6*openColumns (UpperChain U) p.point.1 q.point.1+400*ss.cuts.length+∑ v∈S, (phase S V old v).credit csp := by
  obtain ⟨z,ex,expenses⟩ := dispatch_payment pass model
  obtain ⟨es,log,_,events,work⟩ := ex.log
  refine ⟨z,es,ex,log,work,?_⟩
  intro new keep survive
  let R := dispatchReserve S U p.point.1 q.point.1 es
  have produced := ex.outputs
  have reduced := SiteBand.fuse_length F
  have geom := log.work sharpWindows_tight
  have ep := log.pivot_count
  have inv := inversion_count_le (S:=S) (U:=U) (l:=p.point.1) (r:=q.point.1) es
  have cut := log.old_count old ss.cuts covers
  have amount := log.phase_reserve model cuts old new csp shrunk past keep survive
  have count := Finset.card_sdiff_add_card_inter R old
  have funding := Nat.mul_le_mul_left (R \ old).card large
  change (∑ v∈S, (phase S T new v).credit csp)+(R \ old).card*csp≤_ at amount
  change _≤R.card at ep inv
  change (R∩old).card≤_ at cut
  unfold endpointColumns at expenses
  omega

end DCH.Merger
