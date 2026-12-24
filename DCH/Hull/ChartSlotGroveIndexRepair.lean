module

public import DCH.Hull.ChartSlotGroveIndexCall
import Mathlib.Tactic

/-! The same trim, bridge repair and publication pass preserve all input anchors. -/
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
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index (Anchors)
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire (pair)
variable {W Z Y : List Cell} {end_ : Word}

namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)


theorem through_finish {m : Memory} {t : Local}
    (state : Staged m I dir l r A B loc L) (initial : Anchors m.heap A B W Z)
    (frame : ∀i∈m.heap.keys,i∉I.visible.map loc → t.heap.lookup i=m.heap.lookup i) :
    Anchors t.heap A B W Z := by
  intro e x hx
  obtain ⟨y,hy,pt,ref⟩ := initial e x hx
  have alive := Retained.read_live ref
  have away : x.addr∉I.visible.map loc := by
    intro hit
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp hit
    exact state.separate q (state.mem_visible hq)
      (eq.symm ▸ List.mem_map_of_mem (f:=Cell.addr) (Retained.side_in (d:=e) hx))
  refine ⟨y,hy,pt,?_⟩
  change FingerTree.Code.read t.heap x.addr 7=_
  rw [FingerTree.Code.read,frame _ alive away]
  exact ref

namespace Zig.Trim
open March
variable {x y z q : Point} {edge barrier : Option Point} {P Q seen skipped U V : List Point} {t : Local}

def indexedAlgorithm (d : Bool) : Routine 10 9 :=
  .seq 0 (ArenaEdit.indexed d) (.seq 0 (rebuild d) deliver)

theorem indexed_end (initial : Stored D dir l r A B I start s.heap)
    (ready : Ready a I dir l r A B es) (same : s.heap=a.heap)
    (align_ : ∀p∈(A++B).map Cell.point,locate es p=start p)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (positions : ArenaEdit.Positions s A B W Z p d L)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (cut : I.visible=left++p::right)
    (view : Tie.Cut I d p L U V) (survey_ : Survey target_ d U L V left fresh_ right skipped) :
    ∃t loc,(indexedAlgorithm d).Runs s t
      (1150+368*L.length+371*(fresh_).length+320*(due target_ d skipped).length)
      (s.size+2*L.length+(fresh_).length) ∧ ArenaResult D s t dir l r A B es I d p L start loc ∧
      OutputOwned s t dir l r A B es ∧
      ∃xs ys,Stored D dir l r xs ys target_ loc t.heap ∧ Anchors t.heap xs ys W Z := by
  have arg_ : s.reg 0=.ptr (locate es p) := by
    rw [align_ _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp legal.exposed)))]
    exact arg
  obtain ⟨w,pre,old,post,xs,loc,first,size,coords,headers_,up,anchors⟩ :=
    ArenaEdit.indexed_call ready same arg_ root packet legal gone away dis positions initial.1.bases private_
  obtain ⟨snap,stable⟩ :=
    snapshot ready align_ (same ▸ initial.1) (same ▸ initial.2) legal gone away up cut
  obtain ⟨before,after⟩ := updated up ready view
  have at_ := marked (U:=U) snap
  have init := mark.sound 0 (mark_exec up before)
  have stop : right=[] → V=[] := by
    intro empty
    subst right
    exact right_open ready.legal view cut
  obtain ⟨m,run,fixed⟩ := repair_runs at_ legal (absent ready legal gone away) dis survey_
    (split_after view) (marker snap.staged) ((old_link up after).keep snap.staged) stop
  obtain ⟨t,last,done_,reserved,_⟩ := Compact.finish_reserve at_ legal (absent ready legal gone away) fixed
  rw [←same] at size
  change w.heap.keys.card=s.size+2*L.length at size
  have body := Routine.seq_runs 0 init.1 run
  have act := Routine.seq_runs 0 first (Routine.seq_runs 0 body last)
  have room : (withMarker w dir loc U).heap.keys=w.heap.keys := marked_size
  rw [room] at act
  refine ⟨t,loc,act.mono ?_ ?_,⟨?_,stable,done_.valid,done_.output,
    ⟨_,_,done_.next,done_.packet,same ▸ private_change up stable⟩,?_,finish_headers (same ▸ headers_) at_.staged done_.frame,?_⟩,?_,_,_,done_.next,?_⟩
  · have le := survey_.paid (split_after view)
    have cap : mark.cost≤19 := by decide +kernel
    have eq := clock_closed L.length (mark.cost+1+(340+320*((fresh_).length+skipped.length)))
      (fresh_).length
    unfold Compact.clock at eq
    omega
  · change max (s.size+2*L.length) (max (max w.heap.keys.card w.heap.keys.card)
      (w.heap.keys.card+(fresh_).length))≤_
    omega
  · rw [done_.size,room];omega
  · intro c ok
    have current : Base (withMarker w dir loc U).heap c :=
      base_copy (coords c (same ▸ ok)) fun f hf =>
        read_set_other _ _ _ _ _ _ (.inr (by omega))
    obtain ⟨row,rd,x,y⟩ := current
    have free : c.base∉(target_).visible.map loc := by
      intro hit
      obtain ⟨q,hq,id⟩ := List.mem_map.mp hit
      have member := upperVertices_subset _ (mem_upperChain.mp hq)
      obtain ⟨⟨_,data⟩,_,_,_⟩ := at_.staged.refs q (by
        rw [List.map_append,at_.staged.left,at_.staged.right]
        exact List.mem_append.mpr
          ((Finset.mem_union.mp member).imp List.mem_toFinset.mp List.mem_toFinset.mp))
      have conflict := data.primary
      rw [id] at conflict
      simp [FingerTree.Code.read,rd,x] at conflict
    exact ⟨row,(done_.frame _ (Finmap.mem_of_lookup_eq_some rd) free).trans rd,x,y⟩
  · intro i live outside
    rw [same] at live ⊢
    have offDir : i≠dir := fun eq => outside
      (List.mem_append_left _ (List.mem_append_left _ (by simp [eq])))
    have field : (withMarker w dir loc U).heap.lookup i=a.heap.lookup i :=
      (preserved i offDir).trans (up.frame i live outside)
    have present : i∈(withMarker w dir loc U).heap.keys := by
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
    rw [room,Finmap.mem_keys,←Finmap.lookup_isSome,up.frame i present outside]
    exact Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp present)

  · apply through_finish at_.staged _ done_.frame
    intro e x hx
    obtain ⟨y,hy,pt,anchor⟩ := anchors e x hx
    exact ⟨y,hy,pt,(read_set_other _ _ _ _ _ _ (.inr (by decide))).trans anchor⟩

end Zig.Trim

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
