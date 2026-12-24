module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanCharges
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact (Bank)
open GuardWindowBridge Schedule
variable {W : EdgeWindows S (discretize T H)} {more : List (Job S T H)}
  {events : List Event} {extra : Bank} {out : Triple} {after_ cost k limit : ℕ}
  {q : PayloadQuery j.state j.a j.d}

variable {input initial : Triple} {jobs : List (Job S T H)} {closed : List SiteData}
  {prior : List Event} {fees : List ℕ}


theorem reportColumns_card (rs : List (Report S T H)) :
    (reportColumns rs).card ≤ 2 * decisions rs := by
  have side (es : List (PhaseEvent S T H)) :
      (es.map columns).sum.card ≤ 2 * es.length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      cases e <;> simp [columns] <;> omega
  induction rs with
  | nil => simp [reportColumns,decisions]
  | cons r rs ih =>
    have := side r.2
    simp only [reportColumns,decisions,List.map_cons,List.sum_cons,Multiset.card_add] at ih ⊢
    omega

theorem Emissions.bound {rs : List (Report S T H)} {later : List Event}
    (out : Emissions τ prior later rs) :
    later.length ≤ prior.length + 2 * decisions rs := by
  obtain ⟨fresh,rfl,_,cols⟩ := out
  have h := reportColumns_card rs
  rw [←cols,Multiset.coe_card,List.length_map] at h
  rw [List.length_append]
  omega

theorem reportEvents_card (rs : List (Report S T H)) :
    (reportEvents rs).card = decisions rs := by
  induction rs with
  | nil => simp [reportEvents,decisions]
  | cons r rs ih =>
    simp only [reportEvents,decisions,List.map_cons,List.sum_cons,Multiset.card_add,Multiset.coe_card] at ih ⊢
    rw [ih]

/-- Tree reserves are charged at the same scale as the downstream journal.
Only the measured cursor and ray costs remain outside the fixed per-turn bill. -/
def ScanPaid (jobs : List (Job S T H)) (ys : List SiteData) (rs : List (Report S T H))
    (work : ℕ) :=
  ∃ entries : List (PhaseEvent S T H × Point),
    (entries.map Prod.fst : Multiset _) = reportEvents rs ∧ entries.length = decisions rs ∧
    (∀ p ∈ entries, p.2 ∈ ClippedChain T ∅ ∧ p.2.1 ≤ p.1.pivot.p.1) ∧
    TreeBill (reserve jobs []) (archiveReserve ys) work
      ((opFee+70)*(jobs.length+2*entries.length) + (entries.map measured).sum + 1)

theorem Priced.bill {rs : List (Report S T H)} {ys : List SiteData} {ops : List (ℕ × ℕ)}
    {work total : ℕ} (priced : Priced ops.length rs total)
    (trace : TreeBill.Trace (reserve jobs []) (archiveReserve ys) ops)
    (fee : ∀ op ∈ ops, op.2 = opFee) (count : ops.length = jobs.length + 2*decisions rs)
    (run : work = (ops.map Prod.fst).sum + total + 2*ops.length + 1) :
    ScanPaid jobs ys rs work := by
  obtain ⟨entries,eq,starts,pay⟩ := priced
  have len := reportEvents_card rs
  rw [←eq,Multiset.coe_card,List.length_map] at len
  have bound := trace.bounded (b:=opFee) (fun op m => (fee op m).le)
  refine ⟨entries,eq,len,starts,?_⟩
  rw [len,←count,Nat.add_mul]
  unfold TreeBill at bound ⊢
  omega

end DCH.Unified.Merger.TwoPhaseEngine.Refine
