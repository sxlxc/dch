module

public import DCH.Merger.Machine.ScanPivotNativeInterior
import Mathlib.Tactic

/-! Execute the two mixed-edge tests from source and public endpoint snapshots. Work and temporary storage are independent of chain length. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Mark

def swapPair : Small := .seq (assign (.copy 5 1)) (assign (.copy 8 2))
def connect : Routine 10 9 := .seq 0 write (.seq 0 (swapPair.code 0) write)
def connectCost := edge.cost+1+(swapPair.cost+1+edge.cost)

theorem connect_runs (st : Staged w J dir l r A B loc L) (cut : J.visible=left++arc++right)
    (heap : s.heap=w.heap) (fixed : ∀j : Fin 10,j∈[0,4,5,9] → s.reg j=w.regs j)
    (before : s.reg 2=Publish.encode loc left.getLast?)
    (after : s.reg 5=Publish.encode loc right.head?)
    (first : s.reg 1=Publish.encode loc arc.head?)
    (last : s.reg 8=Publish.encode loc (left++arc).getLast?)
    (empty : s.reg 0=.nil) :
    ∃t,connect.Runs s ⟨t.regs,t.heap⟩ connectCost s.size ∧ Linked w t J loc left arc right := by
  have low (q) (hq : q∈left.getLast?) : q∈J.visible :=
    cut ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? hq))
  have left_ (q) (hq : q∈arc.head?) : q∈J.visible :=
    cut ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_head? hq))
  have high (q) (hq : q∈right.head?) : q∈J.visible :=
    cut ▸ List.mem_append_right _ (List.mem_of_mem_head? hq)
  have right_ (q) (hq : q∈(left++arc).getLast?) : q∈J.visible :=
    cut ▸ List.mem_append_left _ (List.mem_of_mem_getLast? hq)
  have inc : Membership s.heap J loc := heap ▸ members st
  obtain ⟨a,entry,wrote⟩ := write_runs inc low left_ empty first before
  let b := (a.put 1 (a.reg 5)).put 2 (a.reg 8)
  have setup := (swapPair.sound 0 (s:=a) (t:=b) rfl).1
  obtain ⟨t,exit,bound⟩ := write_runs (s:=b) (narrow_invariant (t:=a) wrote inc) right_ high
    ((wrote.regs 0 (by decide)).trans empty) ((wrote.regs 5 (by decide)).trans after)
    ((wrote.regs 8 (by decide)).trans last)
  have keys : b.heap.keys=s.heap.keys := wrote.size
  have sizeA : a.size=s.size := congrArg Finset.card wrote.size
  have sizeB : b.size=s.size := sizeA
  refine ⟨⟨t.reg,t.heap⟩,(Routine.seq_runs 0 entry (Routine.seq_runs 0 setup exit)).mono le_rfl
    (by rw [sizeA,sizeB];simp),bound.size.trans (keys.trans (congrArg _ heap)),?_,?_,?_,bound.hit⟩
  · intro j hj
    specialize fixed j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;>
      exact (bound.regs _ (by decide)).trans ((wrote.regs _ (by decide)).trans fixed)
  · intro i f safe
    have leftFrame := wrote.frame i f (safe.imp_right And.left)
    rw [heap] at leftFrame
    exact (bound.frame _ _ (safe.imp_right And.right)).trans leftFrame
  · intro q hq
    have off : loc q∉right.head?.map loc := by
      intro hit
      obtain ⟨x,hx,id⟩ := Option.mem_map.mp hit
      have eq := st.unique _ (st.mem_visible (high _ hx)) _ (st.mem_visible (left_ _ hq)) id
      have nd : J.visible.Nodup := (upperChain_increasing J.points).imp (fun h e => h.ne (congrArg Prod.fst e))
      rw [cut] at nd
      exact (List.nodup_append'.mp nd).2.2 (List.mem_append_right _ (List.mem_of_mem_head? hq))
        (eq ▸ List.mem_of_mem_head? hx)
    exact (bound.frame _ _ (.inr off)).trans (wrote.hit _ hq)

def bond (d : Bool) : Routine 10 9 := .seq 0 ((ends d).code 0) connect
def bondCost (d : Bool) := (ends d).cost+1+connectCost

theorem bond_runs (update : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (snap : Snapshot D h w dir l r first_ second_ I d p L left right loc)
    (nonempty : L≠[]) (all_ : fresh_=L) :
    ∃t,(bond d).Runs ⟨w.regs,w.heap⟩ ⟨t.regs,t.heap⟩ (bondCost d) w.heap.keys.card ∧
      Linked w t target_ loc left fresh_ right := by
  have a : (fresh_).head?=xs.head?.map Cell.point := by rw [all_,←update.inserts,List.head?_map]
  have b : (left++fresh_).getLast?=xs.getLast?.map Cell.point := by
    rw [all_,List.getLast?_append_of_ne_nil _ nonempty,←update.inserts,List.getLast?_map]
  have ne : xs≠[] := fun eq => nonempty (by rw [←update.inserts,eq];rfl)
  have first := List.head?_eq_some_head ne
  have last := List.getLast?_eq_some_getLast ne
  obtain ⟨s,ev,heap,lo,hi,before,fixed⟩ := ends_exec update first last
  have start : s.reg 1=Publish.encode loc (fresh_).head? := by rw [a,first]; exact lo
  have stop : s.reg 8=Publish.encode loc (left++fresh_).getLast? := by rw [b,last]; exact hi
  obtain ⟨t,run,actual⟩ := connect_runs snap.staged snap.now heap fixed (before.trans snap.lo)
    ((fixed 5 (by decide)).trans snap.hi) start stop ((fixed 0 (by decide)).trans snap.nil_)
  have early := ((ends d).sound 0 ev).1
  exact ⟨t,(Routine.seq_runs 0 early run).mono le_rfl (max_le le_rfl early.output_size),actual⟩

end Mark

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
