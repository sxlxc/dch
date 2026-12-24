module

public import DCH.Unified.Merger.PosState.Pin
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Trees
open SiteWorklistFast (FastSite)
open Splitter (firstPtr lastPtr)

def begin (b : Bool) : Step regs 10 := .seqList [.read 9 (if b then 2 else 1) 10,
  .read 10 6 14,.copy 14 13,.clear 12,.copy 14 16,.clear 8]

def discover (b : Bool) : Code := .seq 8 ((begin b).toRoutine 8) (.seq 8 climb findLast)

def Saved (s t : State) := t.reg 0 = s.reg 0 ∧ t.reg 9 = s.reg 9 ∧ t.reg 30 = s.reg 30

structure Fingers (s : State) (x : FastSite) : Prop where
  root : s.reg 13 = x.cell.splitterHandle
  first : s.reg 14 = x.cell.first
  last : s.reg 15 = x.cell.last

theorem discover_runs {s : State} {h : Rows 10} {dir n : ℕ} {b : Bool} {x : FastSite}
    (pin : Pin h dir b n x) (inc : Seed.Contains h s.heap) (top : s.reg 9 = .ptr dir) :
    ∃ t, (discover b).Runs s t (15*n+15) s.size ∧ t.heap = s.heap ∧ Saved s t ∧ Fingers t x := by
  obtain ⟨a,row,r,w,is,q,tree,l,e,k,first,rfl,ne,sub,_,sh,rfl⟩ := pin
  let u := (((((s.put 10 (.ptr a)).put 14 (firstPtr is)).put 13
    (firstPtr is)).put 12 .nil).put 16 (firstPtr is)).put 8 .nil
  have go : ((begin b).toRoutine 8).Runs s u 11 s.size :=
    (Step.sound _ _ (by simp +decide [begin,Step.exec,Step.seqList,u,Store.put,top,
      inc _ _ l,e,inc _ _ k,first])).1
  have actual : Seed.Contains tree u.heap := fun _ _ lk => inc _ _ (sub _ _ lk)
  obtain ⟨v,one,keep,root⟩ := root_runs sh actual ne
    (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put])
  have sub' : Seed.Contains tree v.heap := by rw [keep.1];exact actual
  obtain ⟨t,two,ht,last,save⟩ := last_runs (DirectLinks.Start.run_of_tree sh sub').1
    (by rw [keep.2 16 (by decide) (by decide)];simp +decide [u,Store.put])
    (by rw [keep.2 8 (by decide) (by decide)];rfl) (fun e => (ne e).elim)
  have su := go.output_size
  have sv := one.output_size
  refine ⟨t,(Routine.seq_runs 8 go (Routine.seq_runs 8 one two)).mono (by omega) (by omega),
    ht.trans keep.1,⟨?_,?_,?_⟩,⟨(save 13 (by decide) (by decide)).trans root,?_,last⟩⟩
  all_goals rw [save _ (by decide) (by decide),keep.2 _ (by decide) (by decide)];rfl

end Trees

end DCH.Unified.Merger.PosState
