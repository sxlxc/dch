module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Working
import Mathlib.Tactic

/-! Restore the four saved contact registers. The restored scan can run
against a heap in which later worklist cells have already been updated. -/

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


structure Prepared (w : Work root I J K G u b flip p xs h f src out) (z : SiteData)
    (s : State) : Prop where
  cur : bankRegs s 0 = .ptr z.addr
  nil : bankRegs s 15 = .nil
  low : w.Decides z false (bankRegs s 18)
  highFlag : w.Decides z true (bankRegs s 19)
  west : bankRegs s 18 = .nil → ∃ u n, Scanned w z false u n ∧
    bankRegs s 6 = bankRegs u 6 ∧ bankRegs s 7 = bankRegs u 7 ∧
    bankRegs s 8 = bankRegs u 8 ∧ bankRegs s 9 = bankRegs u 9
  east : bankRegs s 19 = .nil → ∃ u n, Scanned w z true u n ∧
    bankRegs s 20 = bankRegs u 6 ∧ bankRegs s 21 = bankRegs u 7 ∧
    bankRegs s 22 = bankRegs u 8 ∧ bankRegs s 23 = bankRegs u 9

theorem restored (scan : Scanned w z back s n) (nil : bankRegs v 15 = .nil)
    (q : bankRegs v 6 = bankRegs s 6) (r : bankRegs v 7 = bankRegs s 7)
    (l : bankRegs v 8 = bankRegs s 8) (d : bankRegs v 9 = bankRegs s 9) :
    Scanned w z back v n := by
  filter_upwards [scan] with τ check
  intro i j lo hi
  obtain ⟨x,out,bill,cost⟩ := check i j lo hi
  refine ⟨x,⟨out.range,out.above,?_⟩,bill,cost⟩
  rcases out.result with ⟨none,last,all⟩|⟨e,u,eq,res⟩
  · exact .inl ⟨q.trans none,last,all⟩
  obtain ⟨a,b,c,n⟩ := res.bank.1
  exact .inr ⟨e,u,eq,{res with bank :=
    ⟨⟨q.trans a,r.trans b,l.trans c,d.trans n⟩,nil⟩}⟩

theorem Prepared.first (a : Prepared w z s) (low : bankRegs s 18 = .nil) :
    ∃ n, Scanned w z false s n := by
  obtain ⟨u,n,go,A,B,C,D⟩ := a.west low
  exact ⟨n,restored go a.nil A B C D⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
