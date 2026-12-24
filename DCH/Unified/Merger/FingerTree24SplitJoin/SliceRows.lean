module

public import DCH.Unified.Merger.FingerTree24SplitJoin.CloseItems
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


structure Slice (a b : Rows) (xs : List ℕ) : Prop where
  nd : xs.Nodup
  keys : b.keys = xs.toFinset
  lookup : ∀ i ∈ xs, b.lookup i = a.lookup i

variable {a b c f : Rows} {l r : Wing} {v : NTree 0} {m : Item} {xs ys : List Item}

theorem Slice.split {u w : List ℕ} (s : Slice a b (u ++ w)) :
    ∃ x y, b = x ∪ y ∧ x.Disjoint y ∧ Slice a x u ∧ Slice a y w := by
  obtain ⟨x,y,eq,d,kx,ky⟩ := partition_rows s.nd s.keys
  exact ⟨x,y,eq,d,⟨(List.nodup_append.mp s.nd).1,kx,fun i h => (restrict_rows eq kx h).trans
    (s.lookup i (List.mem_append_left _ h))⟩,⟨(List.nodup_append.mp s.nd).2.1,ky,
    fun i h => (restrict_rows (eq.trans (Finmap.union_comm_of_disjoint d)) ky h).trans
      (s.lookup i (List.mem_append_right _ h))⟩⟩

theorem Wing.toModel {w : Wing} {side : Bool}
    (hs : (w.band 0 side).stored a) (base : DLLAt a (w.level 0))
    (sort : List.Pairwise (· < ·) (w.body.map Item.key))
    (ag : ∀ i, AgreeStruct a b i) (same : ∀ j i, i ∈ w.level j → b.lookup i = a.lookup i)
    (di : DLLAt b (w.body.map Item.addr)) (s : Slice b c w.addresses) :
    Model w.root w.body w.credit c := by
  cases w with
  | empty => exact .inl ⟨rfl,rfl,rfl,noRows (by simpa [addresses] using s.keys)⟩
  | @full h t n =>
    have st : (Band.tree 0 t).stored a := by cases side; exact hs.1; exact hs.2
    refine .inr ⟨_,rfl,h,t,rfl,rfl,s.nd,sort,s.keys,
      st.1.congr (fun i hi => agreeStruct_trans (ag _) (agreeStruct_of_lookup_eq (s.lookup i hi))),
      dllAt_of_lookup_eq_on di (fun _ hi => s.lookup _ (List.mem_append_left _ hi)),?_,rfl⟩
    intro j _
    have dl : DLLAt a (t.levelAt j) := by cases j; exact base; exact st.2 _ (by omega)
    exact dllAt_of_lookup_eq_on dl (fun i hi => (s.lookup i (List.mem_append_right _ (node_mem hi))).trans
      (same _ _ hi))

theorem leftSupply (s : Slice b c (xs.map Item.addr))
    (nd : ((xs ++ m :: ys).map Item.addr).Nodup)
    (dl : DLLAt b ((xs ++ m :: ys).map Item.addr))
    (st : ∀ x ∈ xs ++ m :: ys, ∃ host, ItemStored b host x) : Supply false m xs c := by
  have n : ((xs ++ [m]).map Item.addr ++ ys.map Item.addr).Nodup := by
    rw [← List.map_append]; simpa using nd
  refine ⟨s.keys,(List.nodup_append.mp n).1,?_⟩
  rintro u x v rfl
  obtain ⟨host,h⟩ := st x (by simp)
  have e := s.lookup x.addr (List.mem_map_of_mem (by simp : x ∈ u ++ x :: v))
  have full : DLLAt b ((u ++ [x]).map Item.addr ++ (v ++ m :: ys).map Item.addr) := by
    rw [← List.map_append]; simpa using dl
  obtain ⟨row,hl,hn⟩ := nextOfLast full (by simp : ((u ++ [x]).map Item.addr).getLast? = some x.addr)
  refine ⟨host,row,h.congr (agreeStruct_of_lookup_eq e),e.trans hl,?_⟩
  cases v <;> simpa [endWord,inward] using hn

theorem rightSupply (s : Slice b c (ys.reverse.map Item.addr))
    (nd : ((xs ++ m :: ys).map Item.addr).Nodup)
    (dl : DLLAt b ((xs ++ m :: ys).map Item.addr))
    (st : ∀ x ∈ xs ++ m :: ys, ∃ host, ItemStored b host x) : Supply true m ys.reverse c := by
  rw [List.map_append] at nd
  have n : ((m :: ys).map Item.addr).reverse.Nodup := by rw [List.nodup_reverse]; exact (List.nodup_append.mp nd).2.1
  refine ⟨s.keys,by simpa using n,?_⟩
  intro u x v eq
  have ord : ys = v.reverse ++ x :: u.reverse := by
    simpa using congrArg List.reverse eq
  obtain ⟨host,h⟩ := st x (by simp [ord])
  have e := s.lookup x.addr (List.mem_map_of_mem (by simp [eq] : x ∈ ys.reverse))
  have full : DLLAt b ((xs ++ m :: v.reverse).map Item.addr ++ (x :: u.reverse).map Item.addr) := by
    rw [← List.map_append]; simpa [ord] using dl
  have ne : (xs ++ m :: v.reverse).map Item.addr ≠ [] := by simp
  have last := List.getLast?_eq_getLast_of_ne_nil ne
  obtain ⟨row,hl,hp⟩ := (flank_links full last rfl).2
  refine ⟨host,row,h.congr (agreeStruct_of_lookup_eq e),e.trans hl,?_⟩
  have hx : ((xs ++ m :: v.reverse).map Item.addr).getLast? = ((v ++ [m]).map Item.addr).head? := by
    cases v <;> simp
    rw [← List.cons_append]; rw [List.getLast?_append]; rfl
  change row prevField = optPtr _
  rw [← hx,last]; exact hp
