module
public import DCH.Unified.Merger.SiteWorklistFast.CloseWalk
public import DCH.Unified.Merger.SiteWorklistFast.ReopenStep
public import DCH.Unified.Merger.SiteWorklistFast.Finish
public import DCH.Unified.Merger.SiteWorklistFast.Step
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklistFast
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open CertRefine hiding Row
open SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (firstPtr lastPtr values)
open SplitterFast (fastSplitter)
open SiteWorklist (Site SiteRow Kind Row State Code Micro Loaded pop push Regs Memory Machine bank
  view embed low seq branch embed_runs port_eq saved call_runs oracle cost load load_runs Ready
  weight mass reserve Context Projection Projected project projectCost project_runs Wires write
  putRow write_exec wiresR wiresL wiresOut forkStep paused fork_exec publish_exec eligible init
  archived archiveWires finish Atlas units mass_append reserve_append vertical)
open scoped Classical

namespace Active

inductive Action
  | ray (back : Bool)
  | terminal
  | reopen
  | walk (back : Bool)
  | probe

def Action.code : Action → Machine
  | .ray b => rayStepRoutine b
  | .terminal => embed finish
  | .reopen => Inversion.reopenStepRoutine
  | .walk b => Inversion.walkAndEmit b
  | .probe => protectedStepRoutine

inductive Test
  | leaf (a : Action)
  | eq (i j : Fin 48) (yes no : Test)

def Test.code : Test → Machine
  | .leaf a => a.code
  | .eq i j a b => branch i j a.code b.code

def Test.pick (s : State) : Test → Action
  | .leaf a => a
  | .eq i j a b => if s.reg i = s.reg j then a.pick s else b.pick s

def Test.depth : Test → ℕ
  | .leaf _ => 0
  | .eq _ _ a b => max a.depth b.depth+1

theorem Test.run {s t : Memory} {k n : ℕ} (a : Test)
    (go : (a.pick (view s)).code.Runs s t k (s.size+n)) :
    a.code.Runs s t (k+a.depth) (s.size+n) := by
  induction a with
  | leaf => exact go
  | eq i j u v hu hv =>
    rw [Test.pick] at go
    simp only [Test.depth]
    split at go
    · rename_i e
      exact (ifEq_true (show s.reg (bank i) = s.reg (bank j) from e) (hu go)).mono
        (by omega) (by omega)
    rename_i e
    exact (ifEq_false (show s.reg (bank i) ≠ s.reg (bank j) from e) (hv go)).mono
      (by omega) (by omega)

/-- Both boundary tags, the two facing edge identities, splitter mode,
polarity and root are read before the site record can be released. -/
def inspect : Micro := .seqList [
  .read 32 1 1,.read 32 2 2,.read 1 0 3,.read 2 0 4,.const 2 5,.const 4 6,
  .read 32 5 7,.read 32 6 8,.read 32 7 9,.read 1 6 10,.read 2 7 11]

def invert (back : Bool) : Test := .eq 8 33 (.leaf (.walk back)) (.leaf .reopen)
def normal : Test := .eq 7 33 (.eq 3 6 (invert false) (.eq 4 6 (invert true)
  (.leaf .probe))) (.leaf .probe)
def decideStep : Test := .eq 3 5 (.leaf (.ray false)) (.eq 4 5 (.leaf (.ray true))
  (.eq 9 33 (.leaf .terminal) (.eq 10 33 normal (.eq 10 11 (.leaf .terminal) normal))))

def routine : Machine := seq (embed (inspect.toRoutine 33)) decideStep.code

structure Descriptors (f : Rows 10) (x : Site) (a b : Row) : Prop where
  left : ∃ i, x.cell.leftBound = .ptr i ∧ f.lookup i = some a
  right : ∃ i, x.cell.rightBound = .ptr i ∧ f.lookup i = some b

def fields (x : Site) (a b : Row) (s : State) :=
  ((((((((((s.put 1 x.cell.leftBound).put 2 x.cell.rightBound).put 3 (a 0)).put 4 (b 0)).put
    5 (.scalar 2)).put 6 (.scalar 4)).put 7 (Splitter.bitWord x.cell.polarity)).put
    8 (Splitter.bitWord x.cell.closed)).put 9 x.cell.splitterHandle).put 10 (a 6)).put 11 (b 7)

theorem inspect_runs {s : State} {base : Rows 10} {x : Site} {xs ys} {a b : Row}
    (st : Stacks base s (x::xs) ys) (ds : Descriptors base x a b) :
    (inspect.toRoutine 33).Runs s (fields x a b s) 21 s.size ∧
    Stacks base (fields x a b s) (x::xs) ys := by
  have step : inspect.exec s = some (fields x a b s) := by
    obtain ⟨_,_,out,pending⟩ := st
    obtain ⟨⟨i,l,r⟩,⟨j,m,n⟩⟩ := ds
    have u := pending.includes i a (out.includes _ _ r)
    have v := pending.includes j b (out.includes _ _ n)
    generalize p : s.reg 32 = w at pending
    generalize h : s.heap = g at pending
    cases pending with
    | @cons addr _ _ _ _ _ _ _ _ =>
      have lk : s.heap.lookup addr = some x.cell.row := by rw [h];exact Finmap.lookup_insert ..
      simp +decide [inspect,Step.seqList,Step.exec,fields,Store.put,p,lk,SiteRow.row,l,m,u,v]
  exact ⟨(Step.sound _ _ step).1,st⟩

end Active

end DCH.Unified.Merger.SiteWorklistFast
