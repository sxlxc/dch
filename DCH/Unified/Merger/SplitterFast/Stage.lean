module
public import DCH.Unified.Merger.SplitterFast.Prepend
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical

open Splitter.Full (Side pivot protect overlay protect_runs Flipped flipHeap flip_runs flipStep preserve
  insertFee weighted scaled Output cutPorts cutEnd shape)

variable {s right : Mem} {xs ys zs : List Item} {h g b f : Rows} {p q : ℕ}
structure Stage (s right : Mem) (xs ys zs : List Item) (p q : ℕ) (h g b f : Rows) : Prop where
  left : Ready s xs p h g
  rightTree : Ready right zs q b f
  packet : Packet (b ∪ f) ys g
  cursor : s.reg 31 = firstPtr ys
  last : s.reg 30 = firstPtr zs

theorem Stage.access (a : Stage s right xs ys zs p q h g b f) :
    Scan.Extends f s.heap ∧ ∀ x ∈ xs ++ ys ++ zs, Stored s.heap x := by
  have eg : Scan.Extends g s.heap := by rw [a.left.heap];exact frameExt a.left.disj
  obtain ⟨ex,all⟩ := packetItems a.packet
  refine ⟨(frameExt a.rightTree.disj).trans (ex.trans eg),fun x m => ?_⟩
  simp only [List.mem_append] at m
  rcases m with (m|m)|m
  · exact a.left.lookup m
  · exact (all x m).lift eg
  · have st : Stored right.heap x := a.rightTree.lookup m
    rw [a.rightTree.heap] at st
    exact st.lift (ex.trans eg)

theorem Stage.fingers (a : Stage s right xs ys zs p q h g b f) :
    s.reg 25 = ptr (xs ++ ys ++ zs) xs.length ∧
    other s = ptr (xs ++ ys ++ zs) (xs.length+1) := by
  rw [a.left.right,←ptr_last,List.append_assoc,ptr_succ,List.getElem?_append_right le_rfl,
    Nat.sub_self]
  constructor
  · by_cases z : xs.length = 0
    · rw [z];rfl
    simp only [ptr,List.getElem?_append_left (by omega : xs.length-1 < xs.length)]
  · rw [other,a.cursor,a.last]
    cases ys with
    | nil => cases zs <;> rfl
    | cons => rfl


theorem keepReady {t : Mem} (k : Preserved s t) (o : Ready s xs p h f) :
    Ready t xs p h f :=
  ⟨by rw [k.reg 0 (by decide)];exact o.shape,k.heap.trans o.heap,o.disj,
    (k.reg 24 (by decide)).trans o.left,(k.reg 25 (by decide)).trans o.right,
    (k.reg 27 (by decide)).trans o.null,(k.reg 28 (by decide)).trans o.unit⟩
