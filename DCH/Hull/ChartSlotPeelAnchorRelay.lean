module

public import DCH.Hull.ChartSlotGroveIndexRepair
public import DCH.Merger.Machine.ScanPivotNativePortBudget
import Mathlib.Tactic

/-! Use the two resident books for the search. The physical splice retains vertical positions and shares its report with the repaired public chain. -/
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



namespace Zig.Port.Anchor
open March Trim
variable {t : Local}
open PaperReplace PaperReplace.Direct
open Junction.Gaps
open Junction.Gaps.Books (ResidentState)
variable {bank : Port.Store} {book : LocatorTable} {ans : CallResult ResidentState}
  {links : Table ans.state}
local notation "afterBook_" => (Symbolic.successor bank.paper.base book I target_ ans.state.base)
structure Action (bank : Port.Store) (s : Local) (d : Bool) (id : ℕ) (L : List Point)
    (ans : CallResult ResidentState) (links : Table ans.state) (t : Local) : Prop where
  packet : ReadPacket s.heap (s.reg 1) L (18*L.length+2)
  manager : Books.ops.replace bank.paper d id L ans
  query : Look bank (s.reg 0) L id false
  stores : ∃w m : Memory,∃ids : List ℕ,
    (ArenaEdit.indexed d).Runs s ⟨w.regs,w.heap⟩ (48*L.length+86) (s.size+2*L.length) ∧
    Relay bank w d L ans links ids ∧
    (∀i∈ids,i∈w.heap.keys) ∧
    Feed (begins ⟨w.regs,w.heap⟩) ids ⟨m.regs,m.heap⟩ ((ans.output.length+1)*fee) ∧
    deliver.Runs ⟨m.regs,m.heap⟩ t (deliveryCost ans.output.length)
       (w.heap.keys.card+ans.output.length)

theorem headers (prev : HeaderFields h w.heap dir l r)
    (state : Staged w I dir l r A B loc L)
    (frame : ∀i∈w.heap.keys,i∉I.visible.map loc → k.lookup i=w.heap.lookup i) :
    HeaderFields h k dir l r := by
  intro i hi f hf z rd
  have kept := prev i hi f hf z rd
  have away : i∉I.visible.map loc := by
    intro hit
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hit
    obtain ⟨nl,nr,nd⟩ := state.privateHeaders _ (state.mem_visible hq)
    simp [nl,nr,nd] at hi
  rw [FingerTree.Code.read,frame i (Retained.read_live kept) away]
  exact kept

theorem repair_run (prior : Good bank I start book) (initial : Stored D dir l r A B I start s.heap)
    (ready : Ready a I dir l r A B es) (same : s.heap=a.heap)
    (align_ : ∀p∈(A++B).map Cell.point,locate es p=start p)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (positions : ArenaEdit.Positions s A B W Z p d L)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (cut : I.visible=left++p::right)
    (manager : Books.ops.replace bank.paper d (book.locate p) L ans) :
    ∃links t loc,Action bank s d (book.locate p) L ans links t ∧
      Good ⟨ans.state,links⟩ target_ loc afterBook_ ∧
      ArenaResult D s t dir l r A B es I d p L start loc ∧
      OutputOwned s t dir l r A B es ∧
      ∃xs ys,Stored D dir l r xs ys target_ loc t.heap ∧ Anchors t.heap xs ys W Z ∧
      Transfer D t.heap fresh_ (t.reg 0) (publicTable loc t.heap) (Stored D dir l r xs ys target_ loc) ∧
      PrivateChange s.heap A B xs ys I target_ start loc := by
  have arg_ : s.reg 0=.ptr (locate es p) := by
    rw [align_ _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp legal.exposed)))]
    exact arg
  obtain ⟨w,pre,old,post,xs,loc,first,size,coords,headers_,up,anchors⟩ :=
    ArenaEdit.indexed_call ready same arg_ root packet legal gone away dis positions initial.1.bases private_
  obtain ⟨snap,stable⟩ :=
    snapshot ready align_ (same ▸ initial.1) (same ▸ initial.2) legal gone away up cut
  obtain ⟨links,fields,good⟩ := changed prior legal gone dis manager up stable
  obtain ⟨m,body,fixed⟩ := Port.repair snap legal (absent ready legal gone away) dis
  obtain ⟨t,last,done_,reserved,_⟩ := Compact.finish_reserve snap legal (absent ready legal gone away) fixed
  have order := (Books.replace_correct prior.ready legal manager).2.1
  have count : ans.output.length=(fresh_).length := by rw [order,List.length_map]
  have check := Port.lookup prior legal arg
  rw [decide_eq_false gone] at check
  rw [←count] at body last
  rw [←same] at size
  change w.heap.keys.card=s.size+2*L.length at size
  have present : ∀i∈(fresh_).map loc,i∈w.heap.keys := by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    obtain ⟨_,data⟩ := (snap.staged.refs _ (snap.staged.mem_visible (List.mem_filter.mp hq).1)).1
    exact Retained.read_live data.primary
  refine ⟨links,t,loc,⟨read_packet packet,manager,check,w,m,_,first,fields,present,body,last⟩,
    good,⟨?_,stable,done_.valid,done_.output,
    ⟨_,_,done_.next,done_.packet,same ▸ private_change up stable⟩,?_,
      headers (same ▸ headers_) snap.staged done_.frame,?_⟩,?_,_,_,done_.next,
    through_finish snap.staged anchors done_.frame,done_.packet,same ▸ private_change up stable⟩
  · rw [done_.size];omega
  · intro c ok
    obtain ⟨row,rd,x,y⟩ := coords c (same ▸ ok)
    have free : c.base∉(target_).visible.map loc := by
      intro hit
      obtain ⟨q,hq,id⟩ := List.mem_map.mp hit
      have member := upperVertices_subset _ (mem_upperChain.mp hq)
      obtain ⟨⟨_,data⟩,_,_,_⟩ := snap.staged.refs q (by
        rw [List.map_append,snap.staged.left,snap.staged.right]
        exact List.mem_append.mpr
          ((Finset.mem_union.mp member).imp List.mem_toFinset.mp List.mem_toFinset.mp))
      have conflict := data.primary
      rw [id] at conflict
      simp [FingerTree.Code.read,rd,x] at conflict
    exact ⟨row,(done_.frame _ (Finmap.mem_of_lookup_eq_some rd) free).trans rd,x,y⟩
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


end Zig.Port.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
