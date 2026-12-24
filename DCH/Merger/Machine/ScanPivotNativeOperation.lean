module

public import DCH.Merger.Machine.ScanPivotNativeImpact
import Mathlib.Tactic

/-! Connect an executed bridge routine to the borrowed-packet editor and public return. All allocations, including transferred rows, are counted on this one trace. -/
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

def replace (bridge : Routine 10 9) (d : Bool) : Routine 10 9 :=
  .seq 0 (program d) (.seq 0 bridge deliver)

def clock (n k m : ℕ) := 37*n+76+1+(k+1+deliveryCost m)

structure Result (D : Physical.Directory) (s t : Local) (dir l r : ℕ)
    (A B : List Cell) (es : List Item) (I : Inputs) (d : Bool) (p : Point)
    (L : List Point) (start loc : Point → ℕ) : Prop where
  size : t.size+2=s.size+2*L.length+(I.report (I.replace d p L)).length
  stable : ∀q∈I.points,loc q=start q
  valid : (publicTable loc t.heap).Valid (I.replace d p L)
  output : ((I.report (I.replace d p L)).map loc).map (peek t.heap)=(I.report (I.replace d p L)).map some
  resident : ∃A' B',Stored D dir l r A' B' (I.replace d p L) loc t.heap ∧
    Transfer D t.heap (I.report (I.replace d p L)) (t.reg 0) (publicTable loc t.heap)
      (Stored D dir l r A' B' (I.replace d p L) loc) ∧
    PrivateChange s.heap A B A' B' I (I.replace d p L) start loc
  frame : ∀i∈s.heap.keys,i∉owned dir l r A B es → t.heap.lookup i=s.heap.lookup i

theorem end_to_end (initial : Stored D dir l r A B I start s.heap)
    (ready : Ready a I dir l r A B es) (same : s.heap=a.heap)
    (align_ : ∀p∈(A++B).map Cell.point,locate es p=start p)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (cut : I.visible=left++p::right)
    (bridge : Routine 10 9) (cost : ℕ)
    (resolve : ∀w pre old post xs loc,
      Updated D d a w I dir l r A B es p L pre old post xs loc →
      Snapshot D a.heap w dir l r (RemovalModel.chain d A B pre xs post false) (RemovalModel.chain d A B pre xs post true) I d p L left right loc →
      ∃m : Memory,bridge.Runs ⟨w.regs,w.heap⟩ ⟨m.regs,m.heap⟩ cost w.heap.keys.card ∧
        Repaired w m target_ loc) :
    ∃t loc,(replace bridge d).Runs s t (clock L.length cost (fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧ Result D s t dir l r A B es I d p L start loc := by
  have arg_ : s.reg 0=.ptr (locate es p) := by
    rw [align_ _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp legal.exposed)))]
    exact arg
  obtain ⟨w,pre,old,post,xs,loc,first,size,updated⟩ :=
    call ready same arg_ root packet legal gone away dis initial.1.bases private_
  obtain ⟨snap,stable⟩ :=
    snapshot ready align_ (same ▸ initial.1) (same ▸ initial.2) legal gone away updated cut
  obtain ⟨m,run,repair⟩ := resolve w pre old post xs loc updated snap
  obtain ⟨t,last,done_⟩ := finish snap legal (absent ready legal gone away) repair
  rw [←same] at size
  change w.heap.keys.card+2=s.size+2*L.length at size
  refine ⟨t,loc,(Routine.seq_runs 0 first (Routine.seq_runs 0 run last)).mono le_rfl (by omega),?_,stable,
    done_.valid,done_.output,⟨_,_,done_.next,done_.packet,same ▸ private_change updated stable⟩,?_⟩
  · rw [done_.size];omega
  · intro i live outside
    rw [same] at live ⊢
    have field := updated.frame i live outside
    have present : i∈w.heap.keys := by
      rw [Finmap.mem_keys,←Finmap.lookup_isSome,field]
      exact Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live)
    suffices off : i∉(target_).visible.map loc from (done_.frame i present off).trans field
    intro hit
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hit
    by_cases h : q∈L
    · rw [←updated.inserts] at h
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      exact updated.registered _ hc live
    · have member := points_of_ready ready (was (upperVertices_subset _ (mem_upperChain.mp hq)) h)
      obtain ⟨e,he,_,at_⟩ := ready.item member
      rw [updated.stable _ member,←at_] at outside
      exact outside (List.mem_append_right _ (List.mem_map_of_mem he))

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
