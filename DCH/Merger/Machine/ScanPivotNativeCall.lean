module

public import DCH.Merger.Machine.ScanPivotNativePatch
import Mathlib.Tactic

/-! The actual ten-register primitive copies the borrowed points, updates either source and returns the two guard pairs. Its entire caller frame survives. -/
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


def program (d : Bool) : Routine 10 9 := .seq 0 clone (edit d)

def BasesFrom (D : Physical.Directory) (A B : List Cell) : Prop :=
  ∀q∈A++B,q.base=D.base q.point

structure Updated (D : Physical.Directory) (d : Bool) (a w : Memory) (I : Inputs)
    (dir l r : ℕ) (A B : List Cell) (es : List Item) (p : Point) (L : List Point)
    (pre : List Cell) (old : Cell) (post xs : List Cell) (loc : Point → ℕ) : Prop where
  split : cells d A B=pre++old::post
  point : old.point=p
  inserts : xs.map Cell.point=L
  historical : Staged w (I.replace d p L) dir l r (RemovalModel.chain d A B pre xs post false)
    (RemovalModel.chain d A B pre xs post true) loc I.visible
  bases : BasesFrom D (RemovalModel.chain d A B pre xs post false) (RemovalModel.chain d A B pre xs post true)
  stable : ∀q∈(A++B).map Cell.point,loc q=locate es q
  registered : ∀c∈xs,loc c.point∉a.heap.keys
  fresh : ∀i∈xs.map Cell.addr,i∉a.heap.keys
  empty : w.regs 0=.nil
  zero : w.regs 2=.nil
  before : w.regs 7=ptr (lastAddr pre)
  after_ : w.regs 8=ptr (headAddr post)
  left : FingerTree.Code.read a.heap (locate es p) 1=some (w.regs 4)
  right : FingerTree.Code.read a.heap (locate es p) 6=some (w.regs 5)
  stored : ∀q∈(I.replace d p L).points,q≠p → ∀f : Fin 9,f∈[1,5,6,7] →
    FingerTree.Code.read w.heap (loc q) f=
      if q∈L then some Word.nil else FingerTree.Code.read a.heap (locate es q) f
  frame : ∀i∈a.heap.keys,i∉owned dir l r A B es → w.heap.lookup i=a.heap.lookup i

theorem Updated.saved {loc : Point → ℕ} (e : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (q : Point) (hq : q∈(I.replace d p L).visible) (ne : q≠p) (f : Fin 9) (hf : f∈[1,5,6,7]) :
    FingerTree.Code.read w.heap (loc q) f=
      if q∈L then some Word.nil else FingerTree.Code.read a.heap (locate es q) f :=
  e.stored q (upperVertices_subset _ (mem_upperChain.mp hq)) ne f hf

theorem Saved.handles (st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt)
    (ret : Saved v old (pivot) w)
    (dis : Disjoint st.model.next.left.toFinset st.model.next.right.toFinset)
    {q : Point} (hp : q∈(st.model.A'++st.model.B').map Cell.point) (diff : q≠old.point)
    (f : Fin 9) (hf : f∈[1,5,6,7]) :
    FingerTree.Code.read w.heap (st.model.loc q) f=
      if q∈xs.map Cell.point then some Word.nil else FingerTree.Code.read a.heap (locate es q) f := by
  have after_ : FingerTree.Code.read w.heap (st.model.loc q) f=FingerTree.Code.read v.heap (st.model.loc q) f := by
    simp only [ret.erased,kept,FingerTree.Code.read,Finmap.lookup_erase_ne (st.hand_different hp diff),
      Finmap.lookup_erase_ne (st.hand_safe hp).2]
  rw [after_]
  have free := unshared st dis
  split
  · rename_i fresh
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp fresh
    rw [st.splice_hand hp,st.model.loc_new hc]
    exact (st.model.run.rows c hc).freshFields (by simp [free c hc]) _ hf
  · rename_i prior
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    have was := (st.model.new_or_old hc).resolve_left (fun h => prior (List.mem_map_of_mem h))
    have mem := List.mem_map_of_mem (f:=Cell.point) was
    rw [st.model.loc_old mem]
    exact st.pending_fields free mem f

theorem call (ready : Ready a I dir l r A B es) (same : s.heap=a.heap)
    (arg : s.reg 0=.ptr (locate es p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d))
    (dis : Disjoint (I.replace d p L).left.toFinset (I.replace d p L).right.toFinset)
    (bases : BasesFrom D A B) (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃ w pre old post xs loc,(program d).Runs s ⟨w.regs,w.heap⟩ (37*L.length+76) (s.size+2*L.length) ∧
      w.heap.keys.card+2=a.heap.keys.card+2*L.length ∧
      Updated D d a w I dir l r A B es p L pre old post xs loc := by
  obtain ⟨t,xs,copy,data,base,blank,size⟩ := receive ready same arg root packet d
  have privacy (c) (hc : c∈xs) : c.base∉[dir,l,r] := by
    rw [base c hc]
    exact private_ _ (data.source ▸ List.mem_map_of_mem (f:=Cell.point) hc)
  obtain ⟨w,n,u,v,ids,old,pre,post,run,st,rfl,ret,count,staged⟩ :=
    patch data legal gone away dis blank privacy
  obtain rfl := data.source.symm
  obtain ⟨srcL,srcR⟩ := ret.neighbors st
  obtain ⟨pubL,pubR⟩ := ret.public st
  refine ⟨w,pre,old,post,xs,st.model.loc,(Routine.seq_runs 0 copy run).mono (by omega) ?_,
    ?_,st.model.split,rfl,rfl,staged,?_,fun _ h => st.model.loc_old h,?_,data.fresh,
    ret.handle_,ret.zero,srcL,srcR,pubL,pubR,fun q h ne => ret.handles st dis (q:=q) (by
      rw [List.map_append,staged.left,staged.right]
      exact List.mem_append.mpr ((Finset.mem_union.mp h).imp List.mem_toFinset.mp List.mem_toFinset.mp)) ne,
    fun _ live => ret.frame st live⟩
  · change max (s.size+_) (t.size+_)≤_
    omega
  · change w.heap.keys.card+2=t.size+xs.length at count
    rw [count,size,Store.size,same,List.length_map]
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


end DCH.JoinDelete.Physical.ForkPath.Borrowed
