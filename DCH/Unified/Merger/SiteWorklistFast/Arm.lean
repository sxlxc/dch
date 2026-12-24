module
public import DCH.Unified.Merger.SiteWorklistFast.Stack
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

def arm : Code := ifEq 40 33 (fastSplitter.close.bank 16) (.skip _ _)
def opening (x : Site) := if x.cell.closed then 0 else 42
def Compatible (x : Site) (a : Rows 10) (c : ProtectedColoring x.inner.length) :=
  if x.cell.closed then
    ∃ old, fastSplitter.closed x.cell.splitterHandle x.inner old x.phi a ∧ old.Shrinks c
  else Owns x a

variable {s : State} {a f : Rows 10} {x : Site} {c : ProtectedColoring x.inner.length}

theorem arm_runs (ld : Loaded s x.cell) (nil : s.reg 33 = .nil)
    (ok : Compatible x a c) (heap : s.heap = a ∪ f) (sep : a.Disjoint f) :
    ∃ t h old p k, arm.Runs s t k (f.keys.card + fastSplitter.C*(1+x.inner.length)) ∧
      t.heap = h ∪ f ∧ h.Disjoint f ∧ fastSplitter.closed (t.reg 0) x.inner old p h ∧
      old.Shrinks c ∧ saved s t ∧ k+p ≤ x.phi+opening x+1 := by
  cases mode : x.cell.closed with
  | true =>
    simp only [Compatible,mode,ite_true] at ok
    obtain ⟨old,r,hist⟩ := ok
    have ne : s.reg 40 ≠ s.reg 33 := by simp [ld.mode,mode,Splitter.bitWord,nil]
    have sz : s.size ≤ f.keys.card + fastSplitter.C*(1+x.inner.length) := by
      rw [Store.size,heap,FingerTree24Mut.rows_union_card sep]
      have := fastSplitter.space r
      omega
    rw [←ld.root] at r
    exact ⟨s,a,old,x.phi,1,(ifEq_false ne (Routine.skip_runs s)).mono le_rfl
      (by omega),heap,sep,r,hist,fun _ _ => rfl,by omega⟩
  | false =>
    simp only [Compatible,Owns,mode,Bool.false_eq_true,ite_false] at ok
    obtain ⟨p,r,phi⟩ := ok
    have rep : Rep ((low s).reg 0) ((low s).reg 24) ((low s).reg 25) x.inner p a := by
      rw [show (low s).reg 0 = _ from ld.root,show (low s).reg 24 = _ from ld.first,
        show (low s).reg 25 = _ from ld.last]
      exact r
    obtain ⟨v,q,h,run,hv,d,closed,price,_⟩ := fastSplitter.close_constant rep heap sep
    have e : s.reg 40 = s.reg 33 := by simp [ld.mode,mode,nil,Splitter.bitWord]
    have sz : s.size+1 ≤ f.keys.card + fastSplitter.C*(1+x.inner.length) := by
      obtain ⟨is,m,eq,_⟩ := rep.unpack
      have b := Nat.mul_le_mul_right (1+x.inner.length)
        (show 1000 ≤ fastSplitter.C from SplitterFast.cap_min)
      have len := Splitter.ClosedTree.size_eq eq
      have := m.card_le
      rw [Store.size,heap,FingerTree24Mut.rows_union_card sep];omega
    have br := Routine.bank_runs _ (s.extra (R:=32) (K:=16)) run
    unfold low at br
    rw [Store.extend_base] at br
    have sz' : (s.base (R:=32) (K:=16)).size = s.size := rfl
    refine ⟨_,h,_,q,_,(ifEq_true e br).mono le_rfl (by omega),hv,d,closed,
      ⟨Nat.le_of_lt_succ c.redEnd.isLt,Nat.zero_le _⟩,?_,?_⟩
    · intro i hi
      let j : Fin 16 := ⟨i.val-32,by omega⟩
      have e : i = Fin.natAdd 32 j := Fin.ext (by simp [j];omega)
      rw [e]
      simp [Store.extend,Store.extra]
    simp only [opening,mode,Bool.false_eq_true,ite_false,phi]
    omega

end DCH.Unified.Merger.SiteWorklistFast
