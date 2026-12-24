module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowStep
import Mathlib.Tactic

/-! Scan one chunk backward, stopping before the first point of a different marker. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

open Merger.Physical.SourceSplice (nextAt)
variable {m : Rows 6} {current wanted front stop outside : Word} {amount : ℕ}
  {is : List ℕ} {i : ℕ} {u : Desk}


def headTag (is : List ℕ) (wanted outside : Word) :=
  if is=[] then outside else wanted

theorem Trail.start (path : Trail m wanted is stop) (last : Peek m stop outside) :
    Peek m (nextAt is stop) (headTag is wanted outside) := by
  cases is with
  | nil => exact last
  | cons i is => exact .inr ⟨i,rfl,path.1⟩

theorem scan_runs (path : Trail s.heap wanted is stop) (last : Peek s.heap stop outside)
    (off : outside≠wanted) (state : State s (nextAt is stop) wanted front amount)
    (word : s.reg 1=headTag is wanted outside) :
    ∃t,scan.Runs s t (22*is.length+1) s.size ∧ fixed s t ∧
      State t stop wanted (tailWord is front) (amount+is.length) ∧ t.reg 1=outside := by
  induction is generalizing s amount front with
  | nil =>
    have done_ : same.target s=some false := by
      simp [same,Comparison.target,state.2.1,word,headTag,off]
    exact ⟨s,Routine.while_done done_,⟨rfl,fun _ _ => rfl⟩,state,word⟩
  | cons i is ih =>
    have test : same.target s=some true := by
      simp [same,Comparison.target,state.2.1,word,headTag]
    obtain ⟨_,back,rest⟩ := path
    obtain ⟨u,go,held,next,data⟩ := one_runs state back (Trail.start rest last)
    obtain ⟨t,loop,kept,done_,read⟩ := ih (s:=u) (by rw [held.1];exact rest)
      (by rw [held.1];exact last) next data
    have full := Routine.while_step (reg:=0) test go loop
    have := go.output_size
    have tail : tailWord (i::is) front=tailWord is (.ptr i) := by
      cases is <;> simp [tailWord,List.getLast?_cons]
    rw [tail,List.length_cons,show amount+(is.length+1)=amount+1+is.length from by omega]
    exact ⟨t,full.mono (by omega) (by omega),held.trans kept,done_,read⟩

def choose : Note := assign (.copy 1 2)
def chunk : Code37 := .seq 0 (choose.code 0) scan

theorem chunk_runs (path : Trail s.heap wanted (i::is) stop) (last : Peek s.heap stop outside)
    (off : outside≠wanted) (state : State s (.ptr i) tag front amount)
    (word : s.reg 1=wanted) :
    ∃t,chunk.Runs s t (22*(i::is).length+4) s.size ∧ fixed s t ∧
      State t stop wanted (tailWord (i::is) front) (amount+(i::is).length) ∧ t.reg 1=outside := by
  let u := s.put 2 wanted
  have ev : choose.exec s=some u := by
    simp [choose,assign,Script.exec,Atom.exec,Assignment.eval,u,word]
  have fixed_ : fixed s u := by
    refine ⟨rfl,?_⟩
    intro i lo
    simp [u,Store.put,Function.update_of_ne (by intro e;subst i;revert lo;decide : i≠2)]
  obtain ⟨cursor,_,zero,first,n,unit⟩ := state
  have active : State u (nextAt (i::is) stop) wanted front amount := ⟨cursor,rfl,zero,first,n,unit⟩
  obtain ⟨t,go,kept,after_,data⟩ := scan_runs (s:=u) path last off active word
  exact ⟨t,(Routine.seq_runs 0 (choose.sound 0 ev).1 go).mono
    (by rw [show choose.cost=1 from rfl];omega) (max_le le_rfl le_rfl),
    fixed_.trans kept,after_,data⟩

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
