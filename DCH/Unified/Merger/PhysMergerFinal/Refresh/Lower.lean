module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Account
import Mathlib.Tactic

/-! The first pass starts at the low endpoint. The second scan was
recorded before the first physical trim and supplies the other contact. -/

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


variable {a : Enclosed w t} {r : State} {m j : ℕ}

private theorem again_runs (first : RepairedIn a pre z y post false s v n k)
    (mem : z ∈ stream false w.hist) (args : Prepared w z s)
    (low : w.Decides z false .nil) (lost : bankRegs s 19 = .nil) :
    ∃ r m j x, (again b).Runs v (restoredHead r) (7+1+(j+1+1)) (v.size+2*y.inner.length+9) ∧
      RepairedSecond a pre z y x post v (switched v) r n m j := by
  obtain ⟨m,scan⟩ := args.second lost first.keep
  have ptr := (switch_more v).1.trans first.cur
  obtain ⟨r,j,x,call,out⟩ := hitSecond_runs first scan mem low rfl ptr
  refine ⟨r,m,j,x,(Routine.seq_runs (port 27) (switch_runs v)
    (Routine.seq_runs (port 27) call (restore_runs r))).mono le_rfl ?_,out⟩
  exact max_le (by omega) (max_le le_rfl call.output_size)

theorem fromLow_runs (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (frame : Active a s pre z post) (args : Prepared w z s)
    (head : bankRegs s 16 = front ((pre ++ z::post).map SiteData.addr))
    (backup : bankRegs s 24 = front ((pre ++ z::post).map SiteData.addr))
    (at_ : w.sites[i.val]? = some z) (idx : pre.length = i.val)
    (low : bankRegs s 18 = .nil) :
    ∃ v k next, (fromLow b i).Runs s v k (s.size+4*z.inner.length+18) ∧
      Processed a pre z post s v (k+4) next := by
  obtain ⟨n,scan⟩ := args.first low
  obtain ⟨v,k,go,out⟩ := pass_runs scan a mem frame args.cur args.nil head at_ idx
  have near : w.Decides z false .nil := low ▸ args.low
  have small := go.output_size
  have continue_ {r : State} {j p}
      (call : (afterLow b).Runs v r j p) (bound : p ≤ s.size+4*z.inner.length+18) :
      (fromLow b i).Runs s r (k+1+j) (s.size+4*z.inner.length+18) :=
    (Routine.seq_runs (port 27) go call).mono le_rfl (max_le (by omega) bound)
  cases out with
  | retire nil lost gone =>
    have eq : v.reg (high 6) = v.reg (high 15) :=
      ((gone.keep 6 (by decide) (by decide)).trans nil).trans
        ((gone.keep 15 (by decide) (by decide)).trans args.nil).symm
    have last : (afterLow b).Runs v v (0+1) (max v.size v.size) :=
      ifEq_true eq (Routine.skip_runs v)
    exact ⟨v,_,none,continue_ last (by omega),
      (Processed.removed frame mem lost gone).mono (by omega)⟩
  | @hit y k found first =>
    have safe : bankRegs v 15 = .nil := (first.bank 15 (by decide) (by decide)).trans args.nil
    have ne : v.reg (high 6) ≠ v.reg (high 15) := fun eq =>
      found ((first.bank 6 (by decide) (by decide)).symm.trans (eq.trans safe))
    have tag := first.bank 19 (by decide) (by decide)
    by_cases high_ : bankRegs s 19 = .nil
    · have ok : v.reg (high 19) = v.reg (high 15) := (tag.trans high_).trans safe.symm
      obtain ⟨r,m,j,x,run,second⟩ := again_runs first mem args near high_
      have call := ifEq_false (P:=.skip _ _) ne (ifEq_true (Q:=restore) ok run)
      have len := first.sublist.length_le
      have far : w.Decides z true .nil := high_ ▸ args.highFlag
      exact ⟨_,_,some x,continue_ call (by omega),
        (Processed.two frame backup near far first second).mono (by omega)⟩
    have diff : v.reg (high 19) ≠ v.reg (high 15) :=
      fun eq => high_ (tag.symm.trans (eq.trans safe))
    have call := ifEq_false (P:=.skip _ _) ne (ifEq_false (P:=again b) diff (restore_runs v))
    exact ⟨_,_,some y,continue_ call (by omega),
      (Processed.one frame backup near ⟨_,high_,args.highFlag⟩ first).mono (by omega)⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
