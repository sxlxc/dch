module

public import DCH.JoinDelete.JoinStacks
public import DCH.JoinDelete.LocatorBatchFlags
import Mathlib.Tactic

/-! The list walk at creation preserves visibility bits on the original base rows. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.JoinFork
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice LocatorStack
open ExtractorMove (Mem Code)
open ExtractorInstall (PointsAt)
open scoped Classical

theorem attach_flags (src : Fin 16) (m : Mem) (d : Directory) (S : Finset Point) (xs : List Cell)
    (node : ℕ) (slots : Point→List ℕ) (th : Thread m.heap node xs) (hull : JoinVisibility.HullList d m.heap S xs)
    (valid : ∀ c∈xs,Stack m.heap c.base (slots c.point)) (fresh : ∀ c∈xs,c.addr∉c.base::slots c.point)
    (at_ : m.reg src=.ptr node) {t : Mem} {fee peak : ℕ}
    (call : (attach src).Runs m t fee peak) : FlagsKept m.heap t.heap := by
  have head_ : nextAt (xs.map Cell.addr) .nil=head xs := by cases xs <;> rfl
  have hd := th.forward.1
  rw [head_] at hd
  obtain ⟨row,lk,start⟩ := fetch hd
  let w := ((m.put 9 (.ptr node)).put 0 (head xs)).put 3 .nil
  have setup : (stackArgs src).exec m=some w := by
    simp [stackArgs,ops,Script.exec,Atom.exec,Assignment.eval,at_,w,Store.put,Function.update,lk,start]
  obtain ⟨v,run,arg,_,_,_,frame,done_⟩ := LocatorStack.batch_runs (Store.base (K:=6) w) xs slots .nil node
    (independent_stacks hull valid) (fun c hc => ⟨valid c hc,fresh c hc,(Chain.hasPayload th.cells hc).1⟩)
    th.forward.2 (by simp) (by change w.reg 0=_;simp [w,Store.put,Function.update,head_]) rfl rfl
  let n := v.extend (Store.extra (R:=10) (K:=6) w)
  have bank := LocatorStack.batch.bank_runs (Store.extra (R:=10) (K:=6) w) run
  rw [Store.extend_base] at bank
  have unique := same_end call (Routine.seq_runs 0 ((stackArgs src).sound 0 setup).1 bank)
  rw [unique]
  have bits := LocatorStack.batch_flags (Store.base (K:=6) w) xs slots .nil node
    (independent_stacks hull valid) (fun c hc => ⟨valid c hc,fresh c hc,(Chain.hasPayload th.cells hc).1⟩)
    th.forward.2 (by simp) (by change w.reg 0=_;simp [w,Store.put,Function.update,head_]) rfl rfl run
  exact bits

end DCH.JoinDelete.Physical.JoinFork
