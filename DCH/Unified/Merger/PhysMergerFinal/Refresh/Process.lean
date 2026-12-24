module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Lower
import Mathlib.Tactic

/-! One branch for the two flags of the current slot. The queue can shrink,
so later slots are handled before earlier slots. Only existing cells are read. -/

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


theorem fromHigh_runs (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (frame : Active a s pre z post) (args : Prepared w z s)
    (head : bankRegs s 16 = front ((pre ++ z::post).map SiteData.addr))
    (backup : bankRegs s 24 = front ((pre ++ z::post).map SiteData.addr))
    (at_ : w.sites[i.val]? = some z) (idx : pre.length = i.val)
    (low : bankRegs s 18 ≠ .nil) (upper : bankRegs s 19 = .nil) :
    ∃ v k next, (fromHigh b i).Runs s v k (s.size+4*z.inner.length+18) ∧
      Processed a pre z post s v (k+4) next := by
  obtain ⟨n,scan⟩ := args.second (v:=s) upper (fun _ _ _ => rfl)
  obtain ⟨cur,nil,ptr,prev,_⟩ := switch_more s
  have frame' : Active a (switched s) pre z post := frame.move rfl
  obtain ⟨v,k,go,out⟩ := pass_runs scan a mem frame' (cur.trans args.cur)
    (nil.trans args.nil) (ptr.trans head) at_ idx
  have near : w.Decides z true .nil := upper ▸ args.highFlag
  have small : v.size ≤ s.size + 2*z.inner.length+9 := go.output_size
  have continue_ {r : State} {j p}
      (call : (ifEq (high 6) (high 15) (.skip _ _) restore).Runs v r j p)
      (bound : p ≤ s.size+4*z.inner.length+18) :
      (fromHigh b i).Runs s r (7+1+(k+1+j)) (s.size+4*z.inner.length+18) :=
    (Routine.seq_runs (port 27) (switch_runs s) (Routine.seq_runs (port 27) go call)).mono
      le_rfl (max_le (by omega) (max_le (show s.size+2*z.inner.length+9 ≤ _ by omega) bound))
  cases out with
  | retire none_ lost gone =>
    have eq : v.reg (high 6) = v.reg (high 15) :=
      ((gone.keep 6 (by decide) (by decide)).trans none_).trans
        ((gone.keep 15 (by decide) (by decide)).trans (nil.trans args.nil)).symm
    have last := ifEq_true (Q:=restore) eq (Routine.skip_runs v)
    exact ⟨v,_,none,continue_ last (by omega),
      ((Processed.removed frame' mem lost gone).move (r:=s) rfl).mono (by omega)⟩
  | @hit y k found first =>
    have safe : bankRegs v 15 = .nil :=
      (first.bank 15 (by decide) (by decide)).trans (nil.trans args.nil)
    have ne : v.reg (high 6) ≠ v.reg (high 15) := fun eq =>
      found ((first.bank 6 (by decide) (by decide)).symm.trans (eq.trans safe))
    have last := ifEq_false (P:=.skip _ _) ne (restore_runs v)
    have far : Clear w z false := ⟨_,low,args.low⟩
    exact ⟨_,_,some y,continue_ last (by omega),
      ((Processed.one frame' (prev.trans backup) near far first).move (r:=s) rfl).mono (by omega)⟩

theorem process_runs (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    (frame : Active a s pre z post) (args : Prepared w z s)
    (head : bankRegs s 16 = front ((pre ++ z::post).map SiteData.addr))
    (at_ : w.sites[i.val]? = some z) (idx : pre.length = i.val) :
    ∃ v k next, (process b i).Runs s v k (s.size + 4*z.inner.length + 18) ∧
      Processed a pre z post s v k next := by
  let u := withHead s
  have save_ : save.Runs s u 1 s.size := save_runs s
  have prep : Prepared w z u := args.saved
  have old : Active a u pre z post := frame.move rfl
  have ptr := (save_other s (by decide : (16 : Fin 32) ≠ 24)).trans head
  have backup := (save_head s).trans head
  let highCase := ifEq (high 19) (high 15) (fromHigh b i) (.skip _ _)
  have continue_ {r : State} {k p}
      (go : (ifEq (high 18) (high 15) (fromLow b i) highCase).Runs u r k p)
      (bound : p ≤ s.size + 4*z.inner.length + 18) :
      (process b i).Runs s r (1+1+k) (s.size+4*z.inner.length+18) :=
    (Routine.seq_runs (port 27) save_ go).mono le_rfl (max_le (by omega) bound)
  have size : u.size = s.size := rfl
  by_cases low : bankRegs u 18 = .nil
  · have eq : u.reg (high 18) = u.reg (high 15) := low.trans prep.nil.symm
    obtain ⟨v,k,next,go,out⟩ := fromLow_runs a mem old prep ptr backup at_ idx low
    exact ⟨_,_,next,continue_ (ifEq_true eq go) (by omega),(out.move (r:=s) rfl).mono (by omega)⟩
  have ne : u.reg (high 18) ≠ u.reg (high 15) := fun e => low (e.trans prep.nil)
  by_cases upper : bankRegs u 19 = .nil
  · have eq : u.reg (high 19) = u.reg (high 15) := upper.trans prep.nil.symm
    obtain ⟨v,k,next,go,out⟩ := fromHigh_runs a mem old prep ptr backup at_ idx low upper
    exact ⟨_,_,next,continue_ (ifEq_false ne (ifEq_true eq go)) (by omega),
      (out.move (r:=s) rfl).mono (by omega)⟩
  have diff : u.reg (high 19) ≠ u.reg (high 15) := fun e => upper (e.trans prep.nil)
  have ok := Processed.kept old ptr ⟨_,low,prep.low⟩ ⟨_,upper,prep.highFlag⟩
  exact ⟨u,_,some z,continue_ (ifEq_false ne (ifEq_false diff (Routine.skip_runs u))) (by omega),
    (ok.move (r:=s) rfl).mono (by omega)⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
