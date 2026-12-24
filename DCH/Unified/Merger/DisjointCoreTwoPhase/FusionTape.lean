module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Fuse
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EventPorts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Item Step)
open FingerTree24SplitJoin (Rep)
open SplitterIO (Entries)
open Splitter (Packet values firstPtr)
open DCH.Unified.JoinDelete
open Candidate
namespace Fusion

structure Fragment where
  root : Word
  first : Word
  last : Word
  items : Entries
  phi : ℕ
  heap : Heap

def Fragment.ok (x : Fragment) := Rep x.root x.first x.last x.items x.phi x.heap

structure Job where
  left : Fragment
  right : Fragment
  mid : List Item
  lo : BoundRec
  hi : BoundRec
  revLo : BoundRec
  revHi : BoundRec
  first : Word
  stop : Word
  startL : Word
  startR : Word
  vs : List Loc
  inner : List Loc
  keys : List ℝ

def Job.items (j : Job) := j.left.items ++ values j.mid ++ j.right.items
def Job.credit (j : Job) := walkReserve j.left.items j.left.phi + walkReserve j.right.items j.right.phi
def Job.charge (j : Job) :=
  joinRate*(1+j.mid.length) + (treeRate+17)*(1+j.vs.length) + 120
def Job.room (j : Job) := 46+2*j.vs.length
def Job.ready (j : Job) (f : Heap) := Segment f j.stop j.first j.vs.reverse

structure Job.Valid (j : Job) : Prop where
  left : j.left.ok
  right : j.right.ok
  sep : j.left.heap.Disjoint j.right.heap
  sorted : (j.items.map Prod.fst).Pairwise (· < ·)
  rev : (Candidate.keys j.vs).Pairwise (· < ·)
  zip : j.keys.zip (j.inner.map fun v => Word.ptr v.cache) = j.items
  len : j.keys.length = j.inner.length

def Job.a (j : Job) (k : ℕ) : TieBookWrapper.Row :=
  ![j.left.first,j.left.last,.ptr j.lo.addr,.ptr j.hi.addr,j.left.root,firstPtr j.mid,
    .nil,.nil,.nil,.ptr k]

def Job.b (j : Job) (w : Word) : TieBookWrapper.Row :=
  ![j.right.first,j.right.last,.ptr j.revLo.addr,.ptr j.revHi.addr,j.right.root,j.first,
    j.stop,j.startL,j.startR,w]

def Job.parts (j : Job) := j.left.heap ∪ j.right.heap

/-- Each pair owns two temporary headers, both trees and its middle
packet. The frame holds the borrowed reverse segments and endpoints. -/
inductive Tape : Heap → Word → List Job → Prop
  | nil : Tape ∅ .nil []
  | cons {h g k : Heap} {w : Word} {js : List Job} {i n : ℕ} {j : Job}
      (tail : Tape h w js) (ok : j.Valid) (pkt : Packet h j.mid g)
      (sp : Split k j.parts g) (fi : i ∉ k) (fn : n ∉ k.insert i (j.a n)) :
      Tape ((k.insert i (j.a n)).insert n (j.b w)) (.ptr i) (j::js)

variable {f h g k : Heap} {j : Job} {n i : ℕ} {w : Word}

theorem unpack_frame (fi : i ∉ k) (fn : n ∉ k.insert i (j.a n))
    {u : Heap} (p : Split u ((k.insert i (j.a n)).insert n (j.b w)) f)
    (sp : Split k j.parts g) (pkt : Packet h j.mid g) :
    ∃ v, u = (v.insert i (j.a n)).insert n (j.b w) ∧ i ∉ v ∧ n ∉ v.insert i (j.a n) ∧
      Split v j.parts (f ∪ g) ∧ Packet (f ∪ h) j.mid (f ∪ g) ∧ f.Disjoint h := by
  have sep : k.Disjoint f := fun a m => p.sep a
    (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inr m))))
  have a : i ∉ f := p.sep _ (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl))))
  have b : n ∉ f := p.sep _ (Finmap.mem_insert.mpr (.inl rfl))
  have d := rows_disjoint_comm sep
  rw [sp.eq] at d
  obtain ⟨da,dg⟩ := rows_disjoint_union_right.mp d
  refine ⟨k ∪ f,by rw [p.eq,Finmap.insert_union,Finmap.insert_union],
    fun m => (Finmap.mem_union.mp m).elim fi a,?_,?_,Splitter.ClosedTree.framePacket pkt dg,?_⟩
  · rw [Finmap.insert_union]
    exact fun m => (Finmap.mem_union.mp m).elim fn b
  · exact ⟨by rw [rows_union_comm sep,sp.eq,← Finmap.union_assoc,rows_union_comm da,
      Finmap.union_assoc],rows_disjoint_union_right.mpr ⟨rows_disjoint_comm da,sp.sep⟩⟩
  intro a m u
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp u
  exact dg a m (Finmap.mem_of_lookup_eq_some (Candidate.packet_frame pkt _ _ lk))

end Fusion

end DCH.Unified.Merger.DisjointCoreTwoPhase
