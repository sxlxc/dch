module

public import DCH.Incremental.ChainCatalog
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Publish a new upper-chain payload. The new record carries the point's
coordinates and the two supplied adjacency pointers. Its returned
handle can be used when publishing the other end of an updated link. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.NeighborPayload
open PointerMachine Merger.Physical.BridgeCode RBTree RBNode Columns.TreeMachine
open IntervalTree.BTree.Addressed.DirectoryMachine (row)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical

abbrev PubMem := Store (16+1) 4
abbrev PubCode := Script (16+1) 4

def fields (i : Fin 4) : Fin 16 := ![12,13,14,3] i
def savePayload : PubCode := ops [.assignment (.copy 5 16),.assignment (.copy 12 6)]
def putRecord : Routine (16+1) 4 := .seq 0 ((MakeRecord.make 5 fields).bank 1)
  (.seq 0 (savePayload.code 0) (insertion.bank 1))

structure Publication (h : Heap 4) (ids : Finset ℕ) (read : Word → Nbr) (t : Columns.TreeMachine.Tree)
    (v : Nbr) (u : PubMem) (w : Columns.TreeMachine.Tree) (a : ℕ) : Prop where
  addr : u.reg 16=.ptr a
  fresh : a∉h.keys
  root : u.reg 0=Columns.TreeMachine.root w
  chain : Chain u.heap (insert a ids) (extendRead read a v) w
  value : contents (extendRead read a v) w=(write (contents read t) v).1
  preserved : ∀ i∉names t, i∈h.keys → u.heap.lookup i=h.lookup i ∧ i∉names w

theorem putRecord_runs {ids read t} (s : PubMem) (v : Nbr) (chain : Chain s.heap ids read t)
    (root_ : s.reg 0=root t) (x : s.reg 12=.scalar v.point.1) (y : s.reg 13=.scalar v.point.2)
    (left : Links ids read (s.reg 14) v.prev) (right : Links ids read (s.reg 3) v.next) :
    ∃ u w a,putRecord.Runs s u (insertionRate*(t.depth+1)+20) (s.size+2) ∧ Publication s.heap ids read t v u w a := by
  let a := MakeRecord.fresh s.heap
  let ids' := insert a ids
  let g := extendRead read a v
  let loc := s.base (K:=1)
  let b := MakeRecord.made loc 5 fields
  let m := b.extend (s.extra (K:=1))
  let z := (m.put 16 (m.reg 5)).put 6 (m.reg 12)
  have fresh : a∉s.heap.keys := fresh_free s.heap
  have free : a∉ids := fun hi => fresh (chain.catalog.live hi)
  have mem : m.heap=s.heap.insert a (row (.scalar v.point.1) (.scalar v.point.2) (s.reg 14) (s.reg 3)) := by
    change s.heap.insert a (loc.reg ∘ fields)=_
    congr 1
    funext j;fin_cases j <;> first | exact x | exact y | rfl
  have newChain : Chain z.heap ids' g t := mem ▸ chain.addRow fresh v left right
  have model : contents g t=contents read t := contents_eq (extend_agrees read v free) chain.index.references
  have ptr : z.reg 5=.ptr a := rfl
  have value : g (z.reg 5)=v := Function.update_self ..
  have alloc := (MakeRecord.make 5 fields).bank_runs (s.extra (K:=1))
    (MakeRecord.make_runs loc 5 fields (by intro j;fin_cases j <;> decide))
  change (MakeRecord.make 5 fields).bank 1 |>.Runs (s.base.extend s.extra) m 10 (s.size+1) at alloc
  rw [Store.extend_base] at alloc
  have mark_ := (savePayload.sound 0 (show savePayload.exec m=some z from rfl)).1
  obtain ⟨d,w,call,rt,idx,effect,frame,apart⟩ := WriteMachine.write_runs (z.base (K:=1)) g t ids' newChain.index v
    root_ ⟨a,Finset.mem_insert_self ..,ptr⟩ value x
  let u := d.extend (z.extra (K:=1))
  have inserted := insertion.bank_runs (z.extra (K:=1)) call
  rw [Store.extend_base,WriteMachine.contents_depth] at inserted
  have cat : Catalog u.heap ids' g := newChain.catalog.mono (fun i hi => frame i
    (Finset.disjoint_left.mp newChain.index.disjoint hi) (newChain.catalog.live hi))
  have whole := Routine.seq_runs 0 alloc (Routine.seq_runs 0 mark_ inserted)
  have mcap : m.size≤s.size+1 := alloc.output_size
  refine ⟨u,w,a,whole.mono (by change 10+1+(4+1+_)≤_;omega) ?_,⟨rfl,fresh,rt,⟨idx,cat⟩,effect.trans (congrArg (fun T => (write T v).1) model),?_⟩⟩
  · change max (s.size+1) (max m.size (m.size+1))≤s.size+2;omega
  · intro i out live
    have same : z.heap.lookup i=s.heap.lookup i := mem ▸ Finmap.lookup_insert_of_ne _ (fun e => fresh (e ▸ live))
    have here : i∈z.heap.keys := by
      obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp live)
      exact Finmap.mem_of_lookup_eq_some (same.trans rd)
    exact ⟨(frame i out here).trans same,apart i out here⟩

end DCH.Incremental.NeighborPayload
