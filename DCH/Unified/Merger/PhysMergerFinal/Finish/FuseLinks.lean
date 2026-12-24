module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseInsert
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Compressed
public import DCH.Unified.Merger.DisjointCoreWindow.DeckErase
import Mathlib.Tactic

/-! The chain of cut records need not be ordered like the lane. Removal
uses both addresses on the actual header, preserving the two list walks. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}


structure Links (h : Heap) (root : ℕ) (d : Bool) (cs : List Cut) : Prop where
  distinct : (root :: cs.flatMap Cut.ids).Nodup
  header : ∃ row, h.lookup root = some row ∧ row (cutHeadField d) = front (cs.map Cut.addr)
  forward : ArchivePath.Walk h 2 (cs.map Cut.addr)
  backward : ArchivePath.Walk h 7 (cs.map Cut.addr).reverse

theorem Links.unique (a : Links h root d cs) : (root :: cs.map Cut.addr).Nodup :=
  ((Cut.addr_sub _).cons_cons _).nodup a.distinct

theorem Links.transfer (a : Links h root d cs)
    (fixed : ∀ i ∈ root :: cs.map Cut.addr, g.lookup i = h.lookup i) : Links g root d cs := by
  obtain ⟨_,rd,k⟩ := a.header
  exact ⟨a.distinct,⟨_,(fixed _ List.mem_cons_self).trans rd,k⟩,
    a.forward.move (fun _ m _ lk => ⟨_,(fixed _ (.tail _ m)).trans lk,rfl⟩),
    a.backward.move (fun _ m _ lk => ⟨_,(fixed _ (.tail _ (List.mem_reverse.mp m))).trans lk,rfl⟩)⟩

theorem Links.deep (a : Links h root d cs) (off : v.addr ∉ root :: cs.flatMap Cut.ids) :
    Links (Fuse.deep h v) root d cs := by
  apply a.transfer
  intro i mi
  have ne : v.addr ≠ i := fun e => off (e.symm ▸ ((Cut.addr_sub cs).cons_cons root).subset mi)
  exact updField_lookup_ne _ _ (mt Option.some.inj ne)

theorem Links.split (a : Links h root d (left ++ c :: right)) :
    c.ids.Nodup ∧ (root :: (left ++ right).flatMap Cut.ids).Nodup ∧
      ∀ i ∈ root :: (left ++ right).flatMap Cut.ids, i ∉ c.ids := by
  have nd := a.distinct
  rw [List.flatMap_append,List.flatMap_cons] at nd
  rw [List.flatMap_append]
  have perm : List.Perm ((root :: left.flatMap Cut.ids) ++ c.ids ++ right.flatMap Cut.ids)
      (c.ids ++ ((root :: left.flatMap Cut.ids) ++ right.flatMap Cut.ids)) := by
    rw [←List.append_assoc c.ids]
    exact List.Perm.append_right _ List.perm_append_comm
  have eq := List.nodup_append.mp (perm.nodup_iff.mp (by rw [List.append_assoc];exact nd))
  exact ⟨eq.1,eq.2.1,fun _ m n => eq.2.2 _ n _ m rfl⟩

theorem Links.remove (a : Links h root d (left ++ c::right))
    (pins : SpineFront.PinnedRow h c l r) :
    Remove h root c (left.map Cut.addr).getLast? (right.map Cut.addr).head? := by
  obtain ⟨_,hdr,_⟩ := a.header
  obtain ⟨⟨lp,rp⟩,_,rd,k0,k1,_⟩ := pins
  have fwd := a.forward
  have rev := a.backward
  simp only [List.map_append,List.map_cons] at fwd rev
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at rev
  obtain ⟨_,lk,next_⟩ := fwd.head
  obtain ⟨_,bk,prev_⟩ := rev.head
  cases Option.some.inj (rd.symm.trans lk)
  cases Option.some.inj (rd.symm.trans bk)
  rw [front,List.head?_reverse] at prev_
  exact ⟨⟨_,rd,k0,k1,prev_,next_⟩,Finmap.mem_of_lookup_eq_some hdr,
    fun _ e => Finmap.mem_keys.mpr (fwd.member (List.mem_append_left _ (List.mem_of_getLast? e))),
    fun _ e => Finmap.mem_keys.mpr (fwd.member (List.mem_append_right _ (.tail _
      (List.mem_of_head? e)))),⟨Finmap.mem_of_lookup_eq_some lp,Finmap.mem_of_lookup_eq_some rp⟩,
    a.split.1⟩

theorem after_drop (off : i ∉ c.ids) :
    (CutList.drop h root d left c right).lookup i =
      (CutList.relink h root d (left.map Cut.addr).getLast? (right.map Cut.addr).head?).lookup i := by
  simp [Cut.ids] at off
  rw [CutList.drop,unlinkedCut,erasedHead,Finmap.lookup_erase_ne off.2.2,
      Finmap.lookup_erase_ne off.2.1,Finmap.lookup_erase_ne off.1];rfl

theorem Links.erase (a : Links h root d (left ++ c::right)) :
    Links (CutList.drop h root d left c right) root d (left ++ right) := by
  obtain ⟨_,rd,head⟩ := a.header
  have fwd := a.forward
  have rev := a.backward
  have nd := a.unique
  simp only [List.map_append,List.map_cons] at fwd rev nd head
  obtain ⟨fwd',rev'⟩ := CutList.relink_paths fwd rev nd d
  obtain ⟨_,lk,top⟩ := CutList.relink_header rd head (List.nodup_cons.mp nd).1
  let g := CutList.relink h root d (left.map Cut.addr).getLast? (right.map Cut.addr).head?
  obtain ⟨_,nd',sep⟩ := a.split
  have keep : Links g root d (left ++ right) :=
    ⟨nd',⟨_,lk,by rw [List.map_append];exact top⟩,
      by rw [List.map_append];exact fwd',by rw [List.map_append];exact rev'⟩
  exact keep.transfer fun _ m => after_drop
    (sep _ (((Cut.addr_sub (left++right)).cons_cons root).subset m))

theorem away (n : i ∉ root :: (left ++ c::right).flatMap Cut.ids) :
    (CutList.drop h root d left c right).lookup i = h.lookup i := by
  simp only [List.mem_cons,List.flatMap_append,List.flatMap_cons,List.mem_append,not_or] at n
  have p : (left.map Cut.addr).getLast? ≠ some i :=
    fun e => n.2.1 ((Cut.addr_sub _).subset (List.mem_of_getLast? e))
  have q : (right.map Cut.addr).head? ≠ some i :=
    fun e => n.2.2.2 ((Cut.addr_sub _).subset (List.mem_of_head? e))
  rw [after_drop n.2.2.1,CutList.relink,updField_lookup_ne _ _ q]
  unfold bypassCut
  split
  · exact updField_lookup_ne _ _ (mt Option.some.inj (Ne.symm n.1))
  next j e => exact updField_lookup_ne _ _ (fun eq => p (e.trans eq))

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
