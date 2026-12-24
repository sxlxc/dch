module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Marked.Engine
import Mathlib.Tactic

/-! The representative sweep preserves the per-visit bound on adjacent covered runs. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine
open DCH.Unified.JoinDelete Cleanup

open Refine MergerCharges
open FingerTree24Mut (Step)

variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
  {x : Data} {sd : Bool} {τ : Params} {s t u : State} {g f base : Heap} {w : Word}
  {n k limit m fuel : ℕ} {j : Refine.Job S T H} {js : List (Refine.Job S T H)}
  {done : List SiteData}


open Index (Stored shotFee)
/-- Consume the entire pending stack. The recursive invocation starts at
the actual store reached by the previous turn, including the ray registers. -/
theorem Engine.loop (ok : Engine x sd τ S T H f base m limit) (W : EdgeWindows S (discretize T H))
    (pre : Good x sd τ f base m s js done fuel) (a : Scratch) :
    ∃ t b ys es k ops rest, LoopRunsTo indexed (packed s a) (packed t b) k limit ∧
      Fixed s t ∧ Good (S:=S) (T:=T) (H:=H) x sd τ f base m t [] (ys ++ done) rest ∧ Forest W τ js ys es ∧
      TreeBill.Trace (reserve js done) (archiveReserve (ys ++ done)) ops ∧
      (∀ op ∈ ops, op.2 = opFee) ∧ ops.length = js.length + 2*es.length ∧
      k + 3 * js.length ≤ (ops.map Prod.fst).sum + Index.stepFee*ops.length + Wing.C_clip_step*fuel ∧
      (ReadyNames x sd js → References x sd done → References x sd (ys ++ done)) := by
  generalize eq : probes js = n
  induction n using Nat.strong_induction_on generalizing js s a done fuel with
  | h n ih =>
  cases js with
  | nil =>
    refine ⟨s,a,[],[],0,[],fuel,(LoopRunsTo.refl _ _).mono le_rfl (ok.layout pre).2,
      (fun _ _ => rfl),pre,.nil,?_,by simp,rfl,by simp,fun _ h => h⟩
    simpa [Refine.reserve,archiveReserve] using (TreeBill.Trace.nil (archiveReserve done))
  | cons j js =>
    obtain ⟨u,b,more,acc,left,cost,w,mid,lt,step,fixed,bill,fee,build,move⟩ := ok.advance W pre a
    obtain ⟨t,d,ys,es,k,ops,rest,loop,still,last,forest,trace,fees,len,pay,carry⟩ :=
      ih _ (lt.trans_eq eq) mid b rfl
    obtain ⟨zs,log,history,same,count⟩ := build ys es forest
    rw [←same] at last trace
    refine ⟨t,d,zs,log,_,_,rest,(step.trans loop).mono le_rfl (max_le le_rfl le_rfl),
      (fun i hi => (still i hi).trans (fixed i hi)),last,history,.cons bill trace,?_,?_,?_,?_⟩
    · rintro op h
      rcases List.mem_cons.mp h with rfl|m
      · rfl
      exact fees op m
    · rw [List.length_cons,len,count,Nat.add_comm]
    · simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at fee ⊢
      omega
    intro seed refs
    obtain ⟨next,closed⟩ := move seed refs
    rw [same]
    exact carry next closed

/-- Drain an arbitrary list of strictly ordered normal jobs. The stack is
stored in header field nine. The ray bank is shared by every iteration. -/
theorem Engine.runs (ok : Engine x sd τ S T H f base m limit) (W : EdgeWindows S (discretize T H))
    (pre : Good x sd τ f base m s js [] fuel) (a : Scratch) :
    ∃ t b ys es k ops, indexed.Runs (packed s a) (packed t b) k limit ∧
      SweepAudit indexed (packed s a) (packed t b) k limit ∧
      Fixed s t ∧ ClosedFeed base t ys ∧ Forest W τ js ys es ∧
      TreeBill.Trace (archiveReserve (js.map Refine.Job.z)) (archiveReserve ys) ops ∧
      (∀ op ∈ ops, op.2 = opFee) ∧ ops.length = js.length + 2*es.length ∧
      k + 3 * js.length ≤ (ops.map Prod.fst).sum + Index.stepFee*ops.length + Wing.C_clip_step*fuel + 1 ∧ Carries x sd js ys := by
  obtain ⟨t,b,ys,es,k,ops,rest,loop,fixed,last,forest,trace,fees,len,pay,carry⟩ := ok.loop W pre a
  rw [List.append_nil] at last trace
  obtain ⟨layout,size⟩ := ok.layout last
  have closed := layout.close
  have eq : (packed t b).reg (main (port 0)) = (packed t b).reg (main (slot (arg 9))) := by
    have z : t.reg (slot (arg 9)) = .nil := closed.empty
    simp [packed,main,closed.cursor,z]
  have run : indexed.Runs (packed s a) (packed t b) (k+1) limit :=
    (whileNeq_finish loop eq).mono le_rfl (max_le le_rfl size)
  refine ⟨t,b,ys,es,_,ops,run,sweep_audit run,fixed,closed,forest,?_,fees,len,by omega,?_⟩
  · simpa [Refine.reserve,archiveReserve] using trace
  intro seed
  simpa using carry seed (by simp [References])


end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
