module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.AnyHit
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Effect
import Mathlib.Tactic

/-! Test the contact register on the actual machine and refresh an arbitrary
queue slot. Both the hit and exhaustion paths preserve all other payloads. -/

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


def anyBranch (side back : Bool) (i : Fin 24) : Machine :=
  ifEq (high 6) (high 15) (Retire.atIndex (!side) i) (onHitAny (!side) back)

inductive ChangeAt (a : Enclosed w t) (z : SiteData) (back : Bool) (i : Fin 24) (s v : State)
    (n : ℕ) : ℕ → Prop
  | retire {pre post : List SiteData} (mem : z ∈ stream false w.hist)
      (queue : w.sites = pre ++ z::post) (index : pre.length = i.val)
      (lost : Retire.Lost w z back n) (deleted : Retire.Indexed s v pre z post) :
      ChangeAt a z back i s v n (Retire.rate*(1+z.inner.length)+48+1)
  | hit {y : SiteData} {k : ℕ} (at_ : w.sites[i.val]? = some z)
      (fixed : RepairedAny a z y back s v n k) : ChangeAt a z back i s v n (k+1)

theorem anyBranch_runs (scan : Scanned w z back s n) (a : Enclosed w t)
    (mem : z ∈ stream false w.hist) (hp : s.heap = t.heap)
    (cur : bankRegs s 0 = .ptr z.addr) (nil : bankRegs s 15 = .nil)
    (head : bankRegs s 16 = front w.addresses) (at_ : w.sites[i.val]? = some z) :
    ∃ v k, (anyBranch b back i).Runs s v k (s.size + 2*z.inner.length + 9) ∧
      ChangeAt a z back i s v n k := by
  by_cases lost : bankRegs s 6 = .nil
  · have eq : s.reg (high 6) = s.reg (high 15) := lost.trans nil.symm
    obtain ⟨v,pre,post,call,queue,idx,ok⟩ := remove_runs a mem hp cur head at_
    exact ⟨v,_,(ifEq_true (Q:=onHitAny (!b) back) eq call).mono le_rfl (by omega),
      .retire mem queue idx (Retire.lost mem scan lost) ok⟩
  have ne : s.reg (high 6) ≠ s.reg (high 15) := fun e => lost (e.trans nil)
  obtain ⟨v,k,y,call,out⟩ := hitAny_runs scan a mem hp cur lost
  exact ⟨v,k+1,(ifEq_false (P:=Retire.atIndex (!b) i) ne call).mono le_rfl (by omega),
    .hit at_ out⟩

def allowance := retireLimit + (hitFee+1)

namespace ChangeAt

variable {a : Enclosed w t} (step : ChangeAt a z back i s v n k)
include step

theorem others : Preserved s.heap v.heap w.sites z := by
  have nd : (w.sites.flatMap SiteData.ids).Nodup := w.unique
  cases step with
  | retire _ eq _ _ deleted =>
    rw [eq] at nd ⊢
    exact Preserved.retired deleted nd
  | hit _ fixed =>
    obtain ⟨_,_,eq,_⟩ := fixed.queue
    rw [eq] at nd ⊢
    exact Preserved.replaced nd fixed.away

theorem settle :
    ∃ next, Worklist v.heap next ∧ (next.flatMap SiteData.ids).Nodup ∧ Debited w k allowance next := by
  cases step with
  | retire mem eq _ lost deleted =>
    exact ⟨_,deleted.work,deleted.unique,(debit_retire mem eq lost).mono (Nat.le_add_right ..)⟩
  | hit _ fixed =>
    obtain ⟨pre,post,_,work,nd,bill⟩ := fixed.queue
    refine ⟨_,work,nd,Debited.mono (a:=hitFee+1) (debited_const ?_) (Nat.le_add_left ..)⟩
    omega

end ChangeAt

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
