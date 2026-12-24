module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Prepared
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.FrameHit
import Mathlib.Tactic

/-! A single indexed refresh accepts a previously recorded scan. All
invariants mention the current queue, including the changed suffix. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)
open Launch (oldInner oldOuter edited family End Scanned)
open CutList
open CertRefine.Seed (Contains)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z y : SiteData}
  {back : Bool} {s v : State} {τ : Params} {i : Fin 24} {n k : ℕ}
  {pre post : List SiteData}


variable {a : Enclosed w t}

theorem RepairFrame.working (step : RepairFrame a pre z y post back s v k)
    (old : Working w s.heap (pre ++ z::post)) : Working w v.heap (pre ++ y::post) := by
  refine ⟨step.queue.1,step.queue.2.1,step.live,step.frame,?_⟩
  intro i m hit
  rw [List.flatMap_append,List.flatMap_cons] at m
  refine old.off i ?_ hit
  rw [List.flatMap_append,List.flatMap_cons]
  simp only [List.mem_append] at m ⊢
  exact m.imp_right (fun q => .inr (q.resolve_left (step.off _ hit)))

theorem RepairFrame.bank (step : RepairFrame a pre z y post back s v k)
    (j : Fin 32) (l : j ≠ 16) (r : j ≠ 17) : bankRegs v j = bankRegs s j :=
  step.keep _ (fun e => l (Fin.ext (congrArg (@Fin.val R_core) e)))
    (fun e => r (Fin.ext (congrArg (@Fin.val R_core) e)))

inductive Passed (a : Enclosed w t) (pre : List SiteData) (z : SiteData) (post : List SiteData)
    (back : Bool) (s v : State) (n : ℕ) : ℕ → Prop
  | retire (nil : bankRegs s 6 = .nil) (lost : Retire.Lost w z back n)
      (deleted : Retire.Indexed s v pre z post) :
      Passed a pre z post back s v n (Retire.rate*(1+z.inner.length)+48+1)
  | hit {y : SiteData} {k : ℕ} (found : bankRegs s 6 ≠ .nil)
      (fixed : RepairedIn a pre z y post back s v n k) : Passed a pre z post back s v n (k+1)

theorem pass_runs (scan : Scanned w z back s n) (a : Enclosed w t)
    (mem : z ∈ stream false w.hist) (frame : Active a s pre z post)
    (cur : bankRegs s 0 = .ptr z.addr) (nil : bankRegs s 15 = .nil)
    (head : bankRegs s 16 = front ((pre ++ z::post).map SiteData.addr))
    (_at : w.sites[i.val]? = some z) (index : pre.length = i.val) :
    ∃ v k, (anyBranch b back i).Runs s v k (s.size + 2*z.inner.length + 9) ∧
      Passed a pre z post back s v n k := by
  by_cases lost : bankRegs s 6 = .nil
  · have eq : s.reg (high 6) = s.reg (high 15) := lost.trans nil.symm
    obtain ⟨v,call,_,ok⟩ := Retire.atIndex_runs cur head frame.src frame.work frame.nd index
    exact ⟨v,_,(ifEq_true (Q:=onHitAny (!b) back) eq call).mono le_rfl (by omega),
      .retire lost (Retire.lost mem scan lost) ok⟩
  have ne : s.reg (high 6) ≠ s.reg (high 15) := fun e => lost (e.trans nil)
  obtain ⟨v,k,y,call,res⟩ :=
    hitAnyFrame_runs scan a mem cur lost frame.src frame.work frame.nd frame.live frame.inc
  exact ⟨v,k+1,(ifEq_false (P:=Retire.atIndex (!b) i) ne call).mono le_rfl (by omega),
    .hit lost res⟩

theorem Active.move (frame : Active a s pre z post) (hp : v.heap = s.heap) :
    Active a v pre z post := by
  constructor
  · rw [hp];exact frame.toWorking
  rw [hp];exact frame.src

theorem Preserved.same (rows : List SiteData) (z : SiteData) (h : Heap) :
    Preserved h h rows z :=
  ⟨fun _ _ _ rd => rd,fun _ _ _ _ _ _ rd => rd,fun _ _ _ _ _ _ _ w rd => ⟨w,rd⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
