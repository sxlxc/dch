module

public import DCH.Merger.Machine.ScanPivotNativeRimDeleteRepair
import Mathlib.Tactic

/-! Retain the published locators and table throughout terminal deletion. The branch does no speculative cold lookup. -/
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

namespace Zig.RimDelete
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}
def rebuild (d : Bool) : Routine 10 9 := .seq 0 (Trim.mark.code 0) (repair d)

theorem inner (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start (detach f p))
    (ready : Ready a I dir l r A B es) (same : s.heap=a.heap)
    (align_ : ∀p∈(A++B).map Cell.point,locate es p=start p)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (cut : I.visible=left++p::right)
    (view : Tie.Cut I d p L U V) (survey_ : Trim.Survey target_ d U L V left fresh_ right skipped)
    (empty_ : L=[]) (end_ : right=[]) :
    ∃t loc,(replace (rebuild d) d).Runs s t
      (1780+37*L.length+551*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧ Compact.Result D s t dir l r A B es I d p L start loc ∧
      OutputOwned s t dir l r A B es ∧ Law target_ (spliced f p L) ∧ Table t.heap target_ loc (spliced f p L) := by
  have arg_ : s.reg 0=.ptr (locate es p) := by
    rw [align_ _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp legal.exposed)))]
    exact arg
  obtain ⟨w,pre,old,post,xs,loc,first,size,up⟩ :=
    call ready same arg_ root packet legal gone away dis initial.1.bases private_
  obtain ⟨snap,stable⟩ :=
    snapshot ready align_ (same ▸ initial.1) (same ▸ initial.2) legal gone away up cut
  obtain ⟨before,after⟩ := updated up ready view
  have at_ := marked (U:=U) snap
  have init := Trim.mark.sound 0 (mark_exec up before)
  have stop : right=[] → V=[] := by
    intro empty
    subst right
    exact right_open ready.legal view cut
  have missing := absent ready legal gone away
  have mid := law.after ready.legal legal gone missing dis
  have table := Table.after (U:=U) law legal (same ▸ tab) up align_ ready stable missing
  let k := (withMarker w dir loc U).heap
  have book := table
  have result : ∃m : Memory,(repair d).Runs ⟨(withMarker w dir loc U).regs,k⟩ ⟨m.regs,m.heap⟩
      (1620+500*(fresh_).length) k.keys.card ∧ Repaired (withMarker w dir loc U) m target_ loc := by
    have eq := stop end_
    rw [eq] at after view survey_
    subst right L
    exact repair_runs at_ legal missing dis survey_ (split_after view) (marker snap.staged)
      ((old_link up after).keep snap.staged) (classify ready.legal legal view cut)
  obtain ⟨m,run,fixed⟩ := result
  obtain ⟨t,last,done_,reserved,kept7⟩ := Compact.finish_reserve at_ legal missing fixed
  rw [←same] at size
  change w.heap.keys.card+2=s.size+2*L.length at size
  have body := Routine.seq_runs 0 init.1 run
  have act := Routine.seq_runs 0 first (Routine.seq_runs 0 body last)
  have room : (withMarker w dir loc U).heap.keys=w.heap.keys := marked_size
  have ks : k.keys=w.heap.keys := room
  simp only [k,room] at act
  refine ⟨t,loc,act.mono ?_ ?_,⟨?_,stable,done_.valid,done_.output,
    ⟨_,_,done_.next,done_.packet,same ▸ private_change up stable⟩,?_⟩,?_,mid,book.keys,?_⟩
  · have cap : Trim.mark.cost≤19 := by decide +kernel
    change Compact.clock L.length (Trim.mark.cost+1+(1620+500*(fresh_).length))
      (fresh_).length≤_
    rw [clock_closed]
    omega
  · change max (s.size+2*L.length) (max (max w.heap.keys.card w.heap.keys.card)
      (w.heap.keys.card+(fresh_).length))≤_
    omega
  · rw [done_.size,ks];omega
  · intro i live outside
    rw [same] at live ⊢
    have offDir : i≠dir := fun eq => outside
      (List.mem_append_left _ (List.mem_append_left _ (by simp [eq])))
    have field : k.lookup i=a.heap.lookup i :=
      (preserved i offDir).trans (up.frame i live outside)
    have present : i∈k.keys := by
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
    rw [ks,Finmap.mem_keys,←Finmap.lookup_isSome,up.frame i present outside]
    exact Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp present)

  · exact fun _ h => kept7 _ _ (book.row _ h)


end Zig.RimDelete

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
