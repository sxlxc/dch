module
public import DCH.Unified.Merger.TwoPhaseEngine.CellTurn
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Refine
open Archive
open SplitterFast (fastSplitter)
variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
  {x : Data} {sd : Bool} {τ : Params} {s t u : State} {g : Heap} {w : Word}
  {n k limit : ℕ}

open MergerCharges
variable {P : Context S T H} {base : Heap} {j : Job S T H}
  {js : List (Job S T H)} {done : List SiteData} {fuel : ℕ}

/-- Consume the entire pending stack. The recursive invocation starts at
the actual store reached by the previous turn, including the ray registers. -/
theorem Stable.loop (ok : Stable W x sd τ base limit P)
    (pre : P s js done fuel) (a : Scratch) :
    ∃ t b ys es k ops rest, LoopRunsTo refineCellRoutine (packed s a) (packed t b) k limit ∧
      Fixed s t ∧ P t [] (ys ++ done) rest ∧ Forest W τ js ys es ∧
      TreeBill.Trace (reserve js done) (archiveReserve (ys ++ done)) ops ∧
      (∀ op ∈ ops, op.2 = opFee) ∧ ops.length = js.length + 2*es.length ∧
      k ≤ (ops.map Prod.fst).sum + fixedCost*ops.length + C_slice*fuel := by
  generalize eq : probes js = n
  induction n using Nat.strong_induction_on generalizing js s a done fuel with
  | h n ih =>
  cases js with
  | nil =>
    refine ⟨s,a,[],[],0,[],fuel,(LoopRunsTo.refl _ _).mono le_rfl (ok.layout pre).2,
      (fun _ _ => rfl),pre,.nil,?_,by simp,rfl,by simp⟩
    simpa [reserve,archiveReserve] using (TreeBill.Trace.nil (archiveReserve done))
  | cons j js =>
    obtain ⟨u,b,more,acc,left,cost,w,mid,lt,step,fixed,bill,fee,build⟩ := ok.advance pre a
    obtain ⟨t,d,ys,es,k,ops,rest,loop,still,last,forest,trace,fees,len,pay⟩ :=
      ih _ (lt.trans_eq eq) mid b rfl
    obtain ⟨zs,log,history,same,count⟩ := build ys es forest
    rw [←same] at last trace
    refine ⟨t,d,zs,log,_,_,rest,(step.trans loop).mono le_rfl (max_le le_rfl le_rfl),
      (fun i hi => (still i hi).trans (fixed i hi)),last,history,.cons bill trace,?_,?_,?_⟩
    · rintro op h
      rcases List.mem_cons.mp h with rfl|m
      · rfl
      exact fees op m
    · rw [List.length_cons,len,count,Nat.add_comm]
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

end Refine

end DCH.Unified.Merger.TwoPhaseEngine
