module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanLoop
public import DCH.Unified.Merger.TwoPhaseEngine.ScanLedger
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

theorem Visit.clean (seen : Visit x sd τ h loc limit W initial jobs closed prior input js done events fees)
    (held : ∀ z ∈ closed, Clean initial.heap z) :
    ∀ z ∈ done, Clean input.heap z := by
  cases seen with
  | start => exact held
  | next _ turn => exact turn.clean

/-- The loop is driven by the physical worklist head. Every turn uses the
dedicated classifier and charges the extracted tree operation separately. -/
theorem scanLoop_runs (data : ScanData x sd τ h S T H loc)
    (ready : Available x sd τ h loc limit W initial jobs [] prior)
    (size : initial.size ≤ limit) (exit : jobs = [] → Halt initial)
    (log : Contact.Log initial.heap prior)
    (head : initial.reg (primary (slot (Emit.source 3))) = headE prior) :
    ∃ out ys later charges results ops work,
      scanLoop.Runs initial out work limit ∧ SweepAudit scanLoop initial out work limit ∧ Halt out ∧
      Visit x sd τ h loc limit W initial jobs [] prior out [] ys later charges ∧
      (∀ z ∈ ys, Clean out.heap z) ∧ List.IsSuffix prior later ∧ Contact.Log out.heap later ∧
      out.reg (primary (slot (Emit.source 3))) = headE later ∧ Reports W jobs results ∧
      Emissions τ prior later results ∧ later.length ≤ prior.length + 2*decisions results ∧
      ScanPaid jobs ys results work ∧
      (∃ bs : List (StoredBand S T H), (bs : Multiset _) = closedBands results ∧
        List.Forall₂ (Matches τ) bs ys) ∧
      TreeBill.Trace (reserve jobs []) (archiveReserve ys) ops ∧
      (∀ op ∈ ops, op.2 = opFee) ∧ ops.length = jobs.length + 2*decisions results ∧
      ops.length ≤ probes jobs ∧ Priced ops.length results charges.sum ∧
      work = (ops.map Prod.fst).sum + charges.sum + 2*ops.length + 1 := by
  obtain ⟨_,_,_,charges,_,_,_,go,halt,last,suffix_,events_,hd,hist,cols,parked,tr,price,num,le,⟨total,bill,priced⟩,pay⟩ :=
    Visit.loop data ready .start size exit log head
  have total_eq : charges.sum = total := by simpa using bill
  rw [←total_eq] at priced
  simp only [List.sum_nil,Nat.add_zero] at pay
  exact ⟨_,_,_,_,_,_,_,go,sweep_audit go,halt,last,last.clean (by simp),suffix_,events_,hd,hist,
    cols,cols.bound,priced.bill tr price num pay,parked.realized,tr,price,num,le,priced,pay⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
