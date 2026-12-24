module

public import DCH.Hull.ChartSlotGroveIndexSource
import Mathlib.Tactic

/-! Use the ordinary arena splice after initializing the fresh private anchors. -/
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
variable {P Q Y : List Cell} {end_ : Word}

namespace ArenaEdit

def indexed (d : Bool) : Routine 10 9 := .seq 0 Index.Write.copy (edit d)

theorem indexed_call (ready : Ready a I dir l r A B es) (same : s.heap=a.heap)
    (arg : s.reg 0=.ptr (locate es p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d))
    (dis : Disjoint (I.replace d p L).left.toFinset (I.replace d p L).right.toFinset)
    (positions : Positions s A B P Q p d L)
    (bases : BasesFrom D A B) (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃ w pre old post xs loc,(indexed d).Runs s ⟨w.regs,w.heap⟩ (48*L.length+86) (s.size+2*L.length) ∧
      w.heap.keys.card=a.heap.keys.card+2*L.length ∧
      (∀b,Base a.heap b → Base w.heap b) ∧ HeaderFields a.heap w.heap dir l r ∧
      Updated D d a w I dir l r A B es p L pre old post xs loc ∧
      Anchors w.heap (RemovalModel.chain d A B pre xs post false)
        (RemovalModel.chain d A B pre xs post true) P Q := by
  obtain ⟨Y,end_,pts,inside,head_,linked⟩ := positions.inserted
  obtain ⟨t,xs,copy,data,base,blank,size,links⟩ :=
    Index.Write.copy_runs ready same arg root packet head_ linked pts d
  have privacy (c) (hc : c∈xs) : c.base∉[dir,l,r] := by
    rw [base c hc]
    exact private_ _ (data.source ▸ List.mem_map_of_mem (f:=Cell.point) hc)
  obtain ⟨w,n,u,v,ids,old,pre,post,run,st,rfl,ret,count,staged⟩ :=
    patch data legal gone away dis blank privacy
  obtain rfl := data.source.symm
  obtain ⟨srcL,srcR⟩ := ret.neighbors st
  obtain ⟨pubL,pubR⟩ := ret.public st
  have ext := restored ret
  refine ⟨⟨w.regs,v.heap⟩,pre,old,post,xs,st.model.loc,(Routine.seq_runs 0 copy run).mono (by omega) ?_,
    ?_,fun _ => coordinates (v:=v) st dis,edit_headers (v:=v) st,⟨st.model.split,rfl,rfl,staged.extends ext,?_,fun _ h => st.model.loc_old h,?_,data.fresh,
    ret.handle_,ret.zero,srcL,srcR,pubL,pubR,fun q h ne => ?_,?_⟩,?_⟩
  · change max (s.size+_) (t.size+_)≤_
    omega
  · change w.heap.keys.card+2=t.size+xs.length at count
    change v.heap.keys.card=_
    rw [←ret.count st,count,size,Store.size,same,List.length_map]
    omega
  · intro c hc
    rcases st.model.new_or_old hc with h|h
    · exact base _ h
    · exact bases _ h
  · intro c hc
    rw [st.model.loc_new hc]
    exact fun h => st.model.run.fresh c hc (unshared st dis _ hc)
      (Finmap.mem_keys.mpr (Finmap.lookup_isSome.mp (by
        obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp h))
        exact Option.isSome_iff_exists.mpr ⟨row,st.model.input.ext _ _ lk⟩)))


  · have eq := ret.handles st dis (q:=q) (by
      rw [List.map_append,staged.left,staged.right]
      exact List.mem_append.mpr ((Finset.mem_union.mp h).imp List.mem_toFinset.mp List.mem_toFinset.mp)) ne
    intro f hf
    have hit := eq f hf
    obtain ⟨⟨_,hb⟩,_,_,_⟩ := staged.refs q (by
      rw [List.map_append,staged.left,staged.right]
      exact List.mem_append.mpr ((Finset.mem_union.mp h).imp List.mem_toFinset.mp List.mem_toFinset.mp))
    have present := Retained.read_live hb.primary
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp present
    change FingerTree.Code.read v.heap _ _=_
    rw [←hit]
    simp only [FingerTree.Code.read,ext _ _ rd,rd]
  · intro i hi off
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hi
    exact (ext _ _ ((ret.frame st hi off).trans rd)).trans rd.symm

  · have prior : Survivors a.heap A B P Q old.point := same ▸ positions.stable
    exact after_splice run prior data.ext links inside st.model.split
      (Compact.absent ready legal gone away) staged.left staged.right

end ArenaEdit

end DCH.JoinDelete.Physical.ForkPath.Borrowed
