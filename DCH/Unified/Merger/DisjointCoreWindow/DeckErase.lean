module
public import DCH.Unified.Merger.DisjointCoreWindow.CutBypass
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

variable {h g f : Heap} {r : ℕ} {d : Bool} {l u cs : List Cut} {c : Cut}

def drop (h : Heap) (r : ℕ) (d : Bool) (l : List Cut) (c : Cut) (u : List Cut) :=
  unlinkedCut h r d c (l.map Cut.addr).getLast? (u.map Cut.addr).head?

theorem Deck.split_ids (a : Deck h r d (l ++ c::u)) :
    c.ids.Nodup ∧ (r :: (l ++ u).flatMap Cut.ids).Nodup ∧
      ∀ i ∈ r :: (l ++ u).flatMap Cut.ids, i ∉ c.ids := by
  have nd := a.distinct
  rw [List.flatMap_append,List.flatMap_cons] at nd
  rw [List.flatMap_append]
  have perm : List.Perm ((r :: l.flatMap Cut.ids) ++ c.ids ++ u.flatMap Cut.ids)
      (c.ids ++ ((r :: l.flatMap Cut.ids) ++ u.flatMap Cut.ids)) := by
    rw [← List.append_assoc c.ids]
    exact List.Perm.append_right _ List.perm_append_comm
  have eq := List.nodup_append.mp (perm.nodup_iff.mp (by rw [List.append_assoc];exact nd))
  exact ⟨eq.1,eq.2.1,fun _ m n => eq.2.2 _ n _ m rfl⟩

theorem Deck.erase (a : Deck h r d (l ++ c::u)) : Deck (drop h r d l c u) r d (l ++ u) := by
  obtain ⟨row,rd,head⟩ := a.header
  have fwd := a.forward
  have rev := a.backward
  have nd := a.unique
  simp only [List.map_append,List.map_cons] at fwd rev nd head
  obtain ⟨fwd',rev'⟩ := relink_paths fwd rev nd d
  obtain ⟨off,_⟩ := List.nodup_cons.mp nd
  obtain ⟨q,lk,top⟩ := relink_header rd head off
  let g := relink h r d (l.map Cut.addr).getLast? (u.map Cut.addr).head?
  obtain ⟨_,nd',sep⟩ := a.split_ids
  have saved {i} (m : i ∈ r :: (l ++ u).flatMap Cut.ids) :
      (drop h r d l c u).lookup i = g.lookup i := by
    have n := sep _ m
    simp [Cut.ids] at n
    rw [drop,unlinkedCut,erasedHead,Finmap.lookup_erase_ne n.2.2,
      Finmap.lookup_erase_ne n.2.1,Finmap.lookup_erase_ne n.1]
    rfl
  have keep : Deck g r d (l ++ u) := by
    refine ⟨nd',?_,⟨_,lk,by rw [List.map_append];exact top⟩,
      by rw [List.map_append];exact fwd',by rw [List.map_append];exact rev',?_⟩
    · intro z m
      have old : z ∈ l ++ c::u := by simp at m ⊢;tauto
      have point {v : Loc} (eq : v = z.left ∨ v = z.right)
          (read : h.lookup v.cache = some (cutPointRow v.point)) :
          g.lookup v.cache = some (cutPointRow v.point) := by
        have n : v.cache ≠ r := fun e => (List.nodup_cons.mp a.distinct).1
          (e ▸ List.mem_flatMap.mpr ⟨_,old,by rcases eq with rfl|rfl <;> simp [Cut.ids]⟩)
        have miss : v.cache ∉ (l ++ c::u).map Cut.addr := by
          intro hit
          obtain ⟨q,mq,e⟩ := List.mem_map.mp hit
          obtain ⟨_,_,rd⟩ := a.payload q mq
          rw [e] at rd
          exact Cut.no_ptr (j:=0) (a:=q.left.cache) (congrFun (Option.some.inj (read.symm.trans rd)) 0)
        simp only [List.map_append,List.map_cons,List.mem_append,List.mem_cons,not_or] at miss
        unfold g relink
        rw [updField_lookup_ne _ _ (fun e => miss.2.2 (List.mem_of_head? e))]
        unfold bypassCut
        split
        · exact (updField_lookup_ne _ _ (mt Option.some.inj n.symm)).trans read
        next j e => exact (updField_lookup_ne _ _ (mt Option.some.inj
            (fun eq : j = v.cache => miss.1 (eq ▸ List.mem_of_getLast? e)))).trans read
      exact ⟨point (.inl rfl) (a.points _ old).1,point (.inr rfl) (a.points _ old).2⟩
    intro z m
    have old : z ∈ l ++ c::u := by simp at m ⊢;tauto
    obtain ⟨_,_,hit⟩ := a.payload z old
    have ne : z.addr ≠ r := fun eq => (List.nodup_cons.mp a.unique).1
      (eq ▸ List.mem_map_of_mem old)
    exact relink_row hit ne _ _ _
  exact keep.move (fun _ m => saved (.tail _ m))
    ⟨_,(saved List.mem_cons_self).trans lk,by rw [List.map_append];exact top⟩

theorem Deck.frame (a : Deck h r d (l ++ c::u)) (sp : Split g h f) :
    Split (drop g r d l c u) (drop h r d l c u) f := by
  obtain ⟨_,hd,_⟩ := a.header
  have w := a.forward
  rw [List.map_append,List.map_cons] at w
  let p := (l.map Cut.addr).getLast?
  let q := (u.map Cut.addr).head?
  have one : Split (bypassCut g r d p q) (bypassCut h r d p q) f := by
    cases e : p with
    | none =>
      exact sp.poke (n:=some r) (by rintro _ ⟨⟩;exact Finmap.mem_of_lookup_eq_some hd) _ _
    | some i =>
      exact sp.poke (n:=some i) (by rintro _ ⟨⟩;exact w.member (List.mem_append_left _
        (List.mem_of_getLast? e))) _ _
  have keys : (bypassCut h r d p q).keys = h.keys := by cases p <;> simp [bypassCut]
  have two := one.poke (n:=q) (by
    intro i e
    rw [← Finmap.mem_keys,keys,Finmap.mem_keys]
    exact w.member (List.mem_append_right _ (.tail _ (List.mem_of_head? e)))) 7 (optPtr p)
  have three := two.erase (i:=c.addr) (by
    rw [← Finmap.mem_keys,updField_keys,keys,Finmap.mem_keys]
    exact w.member (by simp))
  obtain ⟨left,right⟩ := a.points c (by simp)
  have nd := a.split_ids.1
  simp [Cut.ids] at nd
  have four := three.erase (i:=c.left.cache) (by
    rw [← Finmap.mem_keys,Finmap.keys_erase,updField_keys,keys]
    exact Finset.mem_erase.mpr ⟨Ne.symm nd.1.1,Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some left)⟩)
  exact four.erase (by
    rw [← Finmap.mem_keys,Finmap.keys_erase,Finmap.keys_erase,updField_keys,keys]
    exact Finset.mem_erase.mpr ⟨Ne.symm nd.2,Finset.mem_erase.mpr
      ⟨Ne.symm nd.1.2,Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some right)⟩⟩)

theorem away {i : ℕ} (hr : i ≠ r) (no : i ∉ (l ++ c::u).flatMap Cut.ids) (d : Bool) :
    (drop h r d l c u).lookup i = h.lookup i := by
  have m : i ∉ (l ++ c::u).map Cut.addr := fun m => no ((Cut.addr_sub _).subset m)
  have n : i ∉ c.ids := fun hit => no (List.mem_flatMap.mpr ⟨c,by simp,hit⟩)
  simp [Cut.ids] at n
  simp only [List.map_append,List.map_cons,List.mem_append,List.mem_cons,not_or] at m
  rw [drop,unlinkedCut,Finmap.lookup_erase_ne n.2.2,Finmap.lookup_erase_ne n.2.1,erasedHead,Finmap.lookup_erase_ne m.2.1,updField_lookup_ne _ _
    (fun e => m.2.2 (List.mem_of_head? e))]
  unfold bypassCut
  split
  · exact updField_lookup_ne _ _ (mt Option.some.inj hr.symm)
  next j e =>
    exact updField_lookup_ne _ _ (mt Option.some.inj (fun eq : j = i => m.1 (eq ▸ List.mem_of_getLast? e)))

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
