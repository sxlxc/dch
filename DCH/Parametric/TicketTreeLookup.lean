module

public import DCH.Parametric.TicketTreeSeek
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! The read-only search follows exactly the branches of the functional
red-black map and returns the payload address at equality. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


variable {ids : Finset ℕ} {read : Word → Data} {k : Key}

def query (read : Word → Data) (k : Key) (t : Tree) :=
  (contents read t).find? (fun y => compare k y.1)

def fee (d : ℕ) := (hop.cost+2)*(d+1)+1

theorem proceed {s a : Mem} {d m : ℕ} {out} (step : hop.exec s=some a) (keep : held s a)
    (st : s.reg 12=.nil) (zero : s.reg 15=.nil) (small : m+1≤d)
    (go : ∃ z,seek.Runs a z (fee m) a.size ∧ held a z ∧ result ids read (z.reg 5) out) :
    ∃ z,seek.Runs s z (fee d) s.size ∧ held s z ∧ result ids read (z.reg 5) out := by
  obtain ⟨z,run,ok,res⟩ := go
  have yes : descentTest.target s=some true := by simp [descentTest,Comparison.target,st,zero]
  have full := Routine.while_step yes (hop.sound 0 step).1 run
  refine ⟨z,full.mono ?_ (by simp [Store.size,keep.1]),keep.trans ok,res⟩
  have mul := Nat.mul_le_mul_left (hop.cost+2) small
  unfold fee
  rw [Nat.mul_succ (hop.cost+2) d]
  omega

theorem seek_runs (t : Tree) (s : Mem)
    (tab : pointProbe.Table s.heap ids (Prod.fst ∘ read)) (refs : References ids t)
    (tree : Stored s.heap t) (input : args (s.reg 6) (s.reg 13) k)
    (ptr : s.reg 0=root t) (st : s.reg 12=.nil) (zero : s.reg 15=.nil) :
    ∃ z,seek.Runs s z (fee t.depth) s.size ∧ held s z ∧ result ids read (z.reg 5) (query read k t) := by
  induction t generalizing s with
  | nil =>
    let z := (s.put 5 .nil).put 12 (.scalar 1)
    have keep : held s z := ((show held s s from ⟨rfl,fun _ _ _ => rfl⟩).put _ (by decide)).put _ (by decide)
    have ev : hop.exec s=some z := by
      simp [hop,Script.exec,Comparison.target,ptr,root,zero,answer,assign,finishSearch,
        Merger.Physical.BridgeCode.set,Atom.exec,Assignment.eval,z]
    refine ⟨z,(finished s z ev st zero keep rfl).mono ?_ le_rfl,keep,?_⟩
    · simp [fee,RBNode.depth]
    · rfl
  | node c l v r il ir =>
    obtain ⟨⟨a,inside,data⟩,refL,refR⟩ := refs
    obtain ⟨rd,sl,sr⟩ := (stored_node (dir:=false)).mp tree
    obtain ⟨rec,words,first⟩ := tab _ inside
    rw [←data] at first
    let x := (read v.data).1
    let u := fetched s a x
    have keys : fetch.exec s=some u := fetch_exec ptr rd data words first
    have no : (Comparison.equal 0 15).target s=some false := by simp [Comparison.target,ptr,root,zero]
    have body : hop.exec s=(if k=x then answer true else if k<x then load 0 2 0 else load 0 3 0).exec u := by
      rw [hop,Script.exec,no]
      change (Script.seq fetch _).exec s=_
      rw [Script.exec,keys,Option.bind_some]
      exact test_exec s a k x input _ _ _

    have keep : held s u := held.fetch ..
    have log : query read k (.node c l v r) =
        if k=x then some (read v.data) else if k<x then query read k l else query read k r := by
      unfold query contents
      rw [RBNode.map,RBNode.find?]
      cases cmp : compare k (read v.data).1 with
      | eq => rw [ite_eq_left (show k=x from compare_eq_iff_eq.mp cmp)]
      | lt =>
        have lt : k<x := compare_lt_iff_lt.mp cmp
        rw [ite_eq_right lt.ne,ite_eq_left lt]
      | gt =>
        have gt : x<k := compare_gt_iff_gt.mp cmp
        rw [ite_eq_right gt.ne',ite_eq_right gt.not_gt]
    rw [log]
    by_cases hit : k=x
    · rw [ite_eq_left hit] at body ⊢
      let z := (u.put 5 (.ptr a)).put 12 (.scalar 1)
      have ev : hop.exec s=some z := body
      have left : held s z := (keep.put _ (by decide)).put _ (by decide)
      refine ⟨z,(finished s z ev st zero left rfl).mono ?_ le_rfl,left,⟨a,inside,rfl⟩,?_⟩
      · unfold fee;rw [Nat.mul_succ];omega
      · change read (.ptr a)=read v.data
        rw [data]
    rw [ite_eq_right hit] at body ⊢
    by_cases lt : k<x
    · rw [ite_eq_left lt] at body ⊢
      let a' := u.put 0 (root l)
      have ev : hop.exec s=some a' := by
        rw [body]
        simp [load,Script.exec,Atom.exec,u,fetched,Store.put,ptr,root,rd,orientedRow,record,
          IntervalTree.BTree.Addressed.DirectoryMachine.row,a']
      apply proceed (m:=l.depth) ev (keep.put _ (by decide)) st zero (by simp [RBNode.depth])
      exact il a' tab refL sl (keep.args_ input) rfl st zero
    · rw [ite_eq_right lt] at body ⊢
      let a' := u.put 0 (root r)
      have ev : hop.exec s=some a' := by
        rw [body]
        simp [load,Script.exec,Atom.exec,u,fetched,Store.put,ptr,root,rd,orientedRow,record,
          IntervalTree.BTree.Addressed.DirectoryMachine.row,a']
      apply proceed (m:=r.depth) ev (keep.put _ (by decide)) st zero (by simp [RBNode.depth])
      exact ir a' tab refR sr (keep.args_ input) rfl st zero

end DCH.Parametric.Outer.Catalog.TicketTree
