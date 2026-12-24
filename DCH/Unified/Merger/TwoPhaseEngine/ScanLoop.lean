module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanVisit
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

/-- Reachability records the actual input and output stores of every round. -/
inductive Visit (x : Data) (sd : Bool) (τ : Params) (h : Heap) (loc : Point → Loc)
    (limit : ℕ) (W : EdgeWindows S (discretize T H)) (initial : Triple)
    (jobs : List (Job S T H)) (closed : List SiteData) (prior : List Event) :
    Triple → List (Job S T H) → List SiteData → List Event → List ℕ → Prop
  | start : Visit x sd τ h loc limit W initial jobs closed prior initial jobs closed prior []
  | next {s js done events fees t more pending later k cost}
      (seen : Visit x sd τ h loc limit W initial jobs closed prior s js done events fees)
      (turn : Turn x sd τ h loc limit W s js done events t more pending later k cost) :
      Visit x sd τ h loc limit W initial jobs closed prior t more pending later (cost::fees)

variable {initial input : Triple} {jobs : List (Job S T H)} {closed : List SiteData}
  {prior : List Event} {fees : List ℕ}

def Available (x : Data) (sd : Bool) (τ : Params) (h : Heap) (loc : Point → Loc)
    (limit : ℕ) (W : EdgeWindows S (discretize T H)) (initial : Triple)
    (jobs : List (Job S T H)) (closed : List SiteData) (prior : List Event) :=
  ∀ {s j js done events fees},
    Visit x sd τ h loc limit W initial jobs closed prior s (j::js) done events fees →
    Nonempty (Enabled x sd τ h loc limit s j js done events)

theorem Visit.loop (data : ScanData x sd τ h S T H loc)
    (ready : Available x sd τ h loc limit W initial jobs closed prior)
    (seen : Visit x sd τ h loc limit W initial jobs closed prior input js done events fees)
    (size : input.size ≤ limit) (exit : js = [] → Halt input)
    (log : Contact.Log input.heap events) (head : input.reg (primary (slot (Emit.source 3))) = headE events) :
    ∃ out ys later charges results ops work,
      scanLoop.Runs input out work limit ∧ Halt out ∧
      Visit x sd τ h loc limit W initial jobs closed prior out [] ys later charges ∧
      List.IsSuffix events later ∧ Contact.Log out.heap later ∧
      out.reg (primary (slot (Emit.source 3))) = headE later ∧ Reports W js results ∧
      Emissions τ events later results ∧ FrontRows τ done ys results ∧
      TreeBill.Trace (reserve js done) (archiveReserve ys) ops ∧
      (∀ op ∈ ops, op.2 = opFee) ∧ ops.length = js.length + 2*decisions results ∧
      ops.length ≤ probes js ∧ (∃ total, charges.sum = fees.sum + total ∧ Priced ops.length results total) ∧
      work + fees.sum = (ops.map Prod.fst).sum + charges.sum + 2*ops.length + 1 := by
  generalize eq : probes js = n
  induction n using Nat.strong_induction_on generalizing js input done events fees with
  | h n ih =>
  cases js with
  | nil =>
    have halt := exit rfl
    refine ⟨input,done,events,fees,[],[],1,(whileNeq_done halt).mono le_rfl size,halt,seen,
      List.suffix_refl _,log,head,List.Forall₂.nil,.empty,.empty,?_,by simp,rfl,by simp,⟨0,by simp,.empty⟩,by simp [Nat.add_comm]⟩
    simpa [reserve,archiveReserve] using (TreeBill.Trace.nil (archiveReserve done))
  | cons j js =>
    obtain ⟨enabled⟩ := ready seen
    obtain ⟨mid,more,pending,nextEvents,k,cost,step⟩ := enabled.turn data head W
    have prog := step.progress
    obtain ⟨out,ys,later,charges,rs,ops,work,go,halt,last,suffix_,lg,hd,hist,emitted,parked,tr,price,num,le,⟨total,eqFee,billed⟩,pay⟩ :=
      ih _ (prog.decrease.trans_eq eq) (seen.next step) step.run.output_size prog.done prog.log prog.head rfl
    obtain ⟨results,valid,cols,rows,count,charge⟩ := prog.trace [] rs later hist emitted
    have run := whileNeq_step (show input.reg (primary (port 0)) ≠
      input.reg (primary (slot (arg 9))) from step.ne) step.run go
    refine ⟨_,_,_,_,results,(k,opFee)::ops,_,run.mono le_rfl ?_,halt,last,
      prog.eventsKept.trans suffix_,lg,hd,valid,cols,?_,.cons step.bill tr,?_,?_,?_,⟨cost+total,?_,charge _ _ billed⟩,?_⟩
    · have := step.run.output_size
      omega
    · simp only [List.append_nil] at rows
      exact rows _ parked
    · rintro op m
      rcases List.mem_cons.mp m with rfl|m
      · rfl
      exact price op m
    · rw [List.length_cons,num,count,Nat.add_comm]
    · have := prog.decrease
      rw [List.length_cons];omega
    · rw [eqFee,List.sum_cons];omega
    simp only [List.map_cons,List.length_cons,List.sum_cons] at pay ⊢
    omega

end DCH.Unified.Merger.TwoPhaseEngine.Refine
