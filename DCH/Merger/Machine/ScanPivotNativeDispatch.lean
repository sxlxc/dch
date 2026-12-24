module

public import DCH.Merger.Machine.ScanPivotNativeSlot
import Mathlib.Tactic

/-! Account for resolving the merger directory and selecting an edited side. Old caller-owned rows, including every published slot, remain available after replacement. -/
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

namespace Init

theorem dispatch_runs {code : Bool → Routine 10 9} {cost : ℕ}
    (initial : Stored D dir l r A B I start s.heap)
    (ready : Ready m I dir l r A B es) (eq : s.heap=m.heap)
    (slot : s.reg 0=.ptr i)
    (entry : FingerTree.Code.read s.heap i 3=some (.ptr (locate es p)))
    (align_ : locate es p=start p)
    (packet : Packet D s.heap L (s.reg 1))
    (legal : LegalReplace I d p L) (away : p∉I.side (!d))
    (run : ∀u : Local,Stored D dir l r A B I start u.heap →
      u.reg 0=.ptr (start p) → u.reg 9=.ptr dir → Packet D u.heap L (u.reg 1) →
      ∃t es' loc,(code d).Runs u t cost (u.size+2*L.length+(fresh_).length) ∧
        (∃reg,Ready ⟨reg,u.heap⟩ I dir l r A B es') ∧
        Result D u t dir l r A B es' I d p L start loc) :
    ∃t loc,(dispatch code).Runs s t (cost+9)
      (s.size+2*L.length+(fresh_).length) ∧
      Result D s t dir l r A B es I d p L start loc := by
  obtain ⟨u,open_,heap,handle,pkt,root,test⟩ := openSlot_exec ready eq slot entry legal away
  obtain ⟨t,es',loc,body,⟨reg,b⟩,out⟩ :=
    run u (heap ▸ initial) (align_ ▸ handle) root (by rw [pkt,heap];exact packet)
  have act := Routine.branch_runs (P:=code true) (Q:=code false) test
    (show (if d then code true else code false).Runs u t cost (u.size+2*L.length+(fresh_).length) by
      rw [show (if d then code true else code false)=code d by cases d <;> rfl]
      exact body)
  have size : u.size=s.size := by simp [Store.size,heap]
  rw [size] at act
  refine ⟨t,loc,(Routine.seq_runs 0 (openSlot.sound 0 open_).1 act).mono ?_ (by omega),
    Result_transport b ready (heap.trans eq) heap out⟩
  rw [show openSlot.cost=7 by decide]
  omega

variable (house : Primed h s.heap D I dir xs)

theorem Primed.rows_live {k} (c : Primed h k D I dir xs) (hi : i∈owned dir c.l c.r c.a c.b c.entries) :
    i∈c.retained.heap.keys := by
  simp only [owned,List.mem_append] at hi
  rcases hi with (hdr|src)|handles
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr
    rcases hdr with rfl|rfl|rfl
    · exact Retained.read_live c.ready.roots.leftHeader
    · exact Retained.read_live c.ready.roots.leftSource.forward.1
    · exact Retained.read_live c.ready.roots.rightSource.forward.1
  · simp only [addresses,List.map_append,List.mem_append] at src
    exact src.elim (c.ready.roots.leftSource.cells.live i) (c.ready.roots.rightSource.cells.live i)
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp handles
    exact Retained.read_live (c.ready.refs e he).2.2.1

structure Answer (house : Primed h s.heap D I dir xs) (t : Local) (d : Bool)
    (p : Point) (L : List Point) (loc : Point → ℕ) : Prop where
  result : Result D s t dir house.l house.r house.a house.b house.entries I d p L (locate house.entries) loc
  caller : Extends h t.heap
  slots : ∀i∈xs.map Cell.addr,t.heap.lookup i=s.heap.lookup i
  stable : ∀c∈xs,c.point∈I.points → FingerTree.Code.read t.heap c.addr 3=some (.ptr (loc c.point))

theorem Primed.answer {t : Local} (out : Result D s t dir house.l house.r house.a house.b
    house.entries I d p L (locate house.entries) loc) :
    Answer house t d p L loc := by
  have slots (i) (hi : i∈xs.map Cell.addr) : t.heap.lookup i=s.heap.lookup i := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact out.frame _ (Retained.read_live (house.locators x hx))
      (fun member => house.output _ hi (house.rows_live member))
  refine ⟨out,?_,slots,?_⟩
  · intro i row lk
    have inOld := Finmap.mem_of_lookup_eq_some lk
    exact (out.frame _ (house.after_.keys (house.before.keys inOld))
      (fun member => house.fresh i member inOld)).trans (house.after_ i row (house.before i row lk))
  · intro x hx hit
    rw [out.stable _ hit,FingerTree.Code.read,slots _ (List.mem_map_of_mem hx)]
    exact house.locators x hx

end Init

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
