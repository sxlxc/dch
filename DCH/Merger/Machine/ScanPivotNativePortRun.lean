module

public import DCH.Merger.Machine.ScanPivotNativePortIdle
import Mathlib.Tactic

/-! One execution combines the native splice and publication routines with the two-book merger and its charged pointer channels. The primary branch consumes the actual translated list and admits unbounded source alternation. -/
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

namespace Zig.Port
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

open PaperReplace PaperReplace.Direct
open Cslib.Algorithms.Lean
open Junction.Gaps
open Junction.Gaps.Books (ResidentState)
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {name : Point → ℕ} {book : LocatorTable}
  {ans : CallResult ResidentState}

  {bank : Store}


def clock (n : ℕ) (ans : CallResult ResidentState) :=
  ans.time+240+126*n+94*ans.output.length

def peak (s : Local) (bank : Store) (n : ℕ) (ans : CallResult ResidentState) :=
  s.size+ans.peak+3*Books.ops.space bank.paper+3*Books.ops.space ans.state+
    240+126*n+94*ans.output.length

/-- The live link fields are counted at both the old and the new endpoint.
All packet and delivery channel allocations are covered by the local work. -/
inductive Body (bank : Store) (s : Local) (d : Bool) (id : ℕ) (L : List Point)
    (ans : CallResult ResidentState) (links : Table ans.state) : Local → Prop
  | idle (query : Look bank (s.reg 0) L id true) (fields : Idle bank ans links)
      (clear : ((assign (.clear 0) : Small).code 0).Runs s (s.put 0 .nil) 1 s.size) :
      Body bank s d id L ans links (s.put 0 .nil)
  | edit {w m : Memory} {t : Local} {ids : List ℕ}
      (query : Look bank (s.reg 0) L id false)
      (insert : (Borrowed.program d).Runs s ⟨w.regs,w.heap⟩
        (37*L.length+76) (s.size+2*L.length))
      (pass : Relay bank w d L ans links ids)
      (repair : Feed (begins ⟨w.regs,w.heap⟩) ids ⟨m.regs,m.heap⟩ ((ans.output.length+1)*fee))
      (publish : deliver.Runs ⟨m.regs,m.heap⟩ t (deliveryCost ans.output.length)
        (w.heap.keys.card+ans.output.length)) : Body bank s d id L ans links t

structure Run (bank : Store) (s : Local) (d : Bool) (id : ℕ) (L : List Point)
    (ans : CallResult ResidentState) (links : Table ans.state) (t : Local) : Prop where
  packet : ReadPacket s.heap (s.reg 1) L (18*L.length+2)
  manager : Books.ops.replace bank.paper d id L ans
  stages : Body bank s d id L ans links t

theorem clock_covers (n : ℕ) (ans : CallResult ResidentState) :
    let m := ans.output.length
    9+(18*n+2)+12+ans.time+(37*n+76)+(71*n+26*m+23)+1+(m+1)*fee+deliveryCost m
      ≤clock n ans := by
  have eq : fee=17 := by decide
  have cost := clock_closed 0 0 ans.output.length
  unfold Compact.clock at cost
  simp only [clock,eq]
  omega

local notation "afterBook_" => (Symbolic.successor bank.paper.base book I target_ ans.state.base)

theorem run (prior : Good bank I start book)
    (initial : Stored D dir l r A B I start s.heap)
    (ready : Ready a I dir l r A B es) (same : s.heap=a.heap)
    (align_ : ∀p∈(A++B).map Cell.point,locate es p=start p)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r])
    (manager : Books.ops.replace bank.paper d (book.locate p) L ans) :
    ∃links t loc,Run bank s d (book.locate p) L ans links t ∧
      Good ⟨ans.state,links⟩ target_ loc afterBook_ ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧
      OutputOwned s t dir l r A B es := by
  have check := lookup prior legal arg
  by_cases gone : p∈L
  · rw [decide_eq_true gone] at check
    obtain ⟨links,fields,good⟩ := silent prior legal gone manager check
    have clear : ((assign (.clear 0) : Small).code 0).Runs s (s.put 0 .nil) 1 s.size :=
      ((assign (.clear 0)).sound 0 (s:=s) (t:=s.put 0 .nil) rfl).1
    refine ⟨links,_,start,⟨read_packet packet,manager,.idle check fields clear⟩,
      good,Init.unchanged initial legal gone,?_⟩
    intro xs hd
    cases xs with
    | nil => simp
    | cons c cs => exact False.elim (Word.noConfusion (show Word.nil=.ptr c.addr from hd))
  rw [decide_eq_false gone] at check
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  have arg_ : s.reg 0=.ptr (locate es p) := by
    rw [align_ _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp legal.exposed)))]
    exact arg
  obtain ⟨w,pre,old,post,xs,loc,first,size,up⟩ :=
    call ready same arg_ root packet legal gone away dis initial.1.bases private_
  obtain ⟨snap,stable⟩ :=
    snapshot ready align_ (same ▸ initial.1) (same ▸ initial.2) legal gone away up cut
  obtain ⟨links,fields,good⟩ := changed prior legal gone dis manager up stable
  obtain ⟨m,body,fixed⟩ := repair snap legal (absent ready legal gone away) dis
  obtain ⟨t,last,done_,reserved,_⟩ := Compact.finish_reserve snap legal (absent ready legal gone away) fixed
  have order := (Books.replace_correct prior.ready legal manager).2.1
  have count : ans.output.length=(fresh_).length := by rw [order,List.length_map]
  rw [←count] at body last
  rw [←same] at size
  change w.heap.keys.card+2=s.size+2*L.length at size
  refine ⟨links,t,loc,⟨read_packet packet,manager,.edit check first fields body last⟩,
    good,⟨?_,stable,done_.valid,done_.output,
    ⟨_,_,done_.next,done_.packet,same ▸ private_change up stable⟩,?_⟩,?_⟩
  · rw [done_.size];omega
  · intro i live outside
    rw [same] at live ⊢
    have field := up.frame i live outside
    have present : i∈w.heap.keys := by
      rw [Finmap.mem_keys,←Finmap.lookup_isSome,field]
      exact Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live)
    suffices off : i∉(target_).visible.map loc from (done_.frame i present off).trans field
    intro hit
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hit
    by_cases h : q∈L
    · rw [←up.inserts] at h
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      exact up.registered _ hc live
    · have member := points_of_ready ready (was (upperVertices_subset _ (mem_upperChain.mp hq)) h)
      obtain ⟨e,he,_,at_⟩ := ready.item member
      rw [up.stable _ member,←at_] at outside
      exact outside (List.mem_append_right _ (List.mem_map_of_mem he))

  · intro cells ref chain i hi
    refine or_iff_not_imp_left.mpr ?_
    intro live
    by_contra outside
    have present := not_not.mp live
    rw [same] at present
    apply reserved cells ref chain i hi
    rw [Finmap.mem_keys,←Finmap.lookup_isSome,up.frame i present outside]
    exact Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp present)

end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
