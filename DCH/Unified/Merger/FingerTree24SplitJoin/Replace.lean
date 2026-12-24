module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Band
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

namespace Band
variable {d : ℕ} {x y z v : Band d} {a b c f u : Rows}

structure Owned (x : Band d) (a : Rows) : Prop where
  keys : a.keys = x.keys.toFinset
  nd : x.keys.Nodup
  sorted : List.Pairwise (· < ·) (x.items.map Item.key)
  stored : x.stored a

structure Replaces (x v : Band d) (a b : Rows) : Prop where
  keys : b.keys = v.keys.toFinset
  nd : v.keys.Nodup
  stored : v.stored b
  items : v.items = x.items
  levels : ∀ i ≤ d, v.level i = x.level i
  itemLinks : ∀ j ∈ x.items.map Item.addr, SameLinks a b j
  levelLinks : ∀ i ≤ d, ∀ j ∈ x.level i, SameLinks a b j

theorem perm (x y z : Band d) : (x ++ y ++ z).keys.Perm (y.keys ++ (x ++ z).keys) := by
  simp only [keys_append,← List.append_assoc]
  exact (List.perm_append_comm ..).append_right _

theorem Live.focus (h : (x ++ y ++ z).Live a) (df : a.Disjoint f) :
    ∃ b u : Rows, a = b ∪ u ∧ b.Disjoint (u ∪ f) ∧ u.Disjoint f ∧
      y.Owned b ∧ u.keys = (x ++ z).keys.toFinset := by
  have p := perm x y z
  obtain ⟨b,u,eq,dis,kb,ku⟩ := partition_rows (p.nodup_iff.mp h.nd)
    (h.keys.trans (by ext i; simp only [List.mem_toFinset]; exact p.mem_iff))
  rw [eq] at df
  obtain ⟨db,du⟩ := (Finmap.disjoint_union_left ..).mp df
  have ord := h.sorted
  simp only [items_append,List.map_append,List.pairwise_append] at ord
  exact ⟨b,u,eq,(Finmap.disjoint_union_right ..).mpr ⟨dis,db⟩,du,
    ⟨kb,(List.nodup_append.mp (p.nodup_iff.mp h.nd)).1,ord.1.2.1,
      y.localize h.stored.1.2 (fun _ hi => restrict_rows eq kb hi)⟩,ku⟩

theorem Live.replace (h : (x ++ y ++ z).Live a) (eq : a = b ∪ u)
    (db : b.Disjoint u) (kb : b.keys = y.keys.toFinset) (ku : u.keys = (x ++ z).keys.toFinset)
    (r : Replaces y v b c) (dc : c.Disjoint u) : (x ++ v ++ z).Live (c ∪ u) := by
  have outside {j} (hj : j ∈ (x ++ z).keys) : (c ∪ u).lookup j = a.lookup j := by
    rw [Finmap.union_comm_of_disjoint dc]
    exact (Finmap.lookup_union_left (Finmap.mem_keys.mp (by rw [ku]; exact List.mem_toFinset.mpr hj))).trans
      (restrict_rows (eq.trans (Finmap.union_comm_of_disjoint db)) ku hj)
  have keep {j} (hj : j ∈ v.keys) : (c ∪ u).lookup j = c.lookup j :=
    Finmap.lookup_union_left (Finmap.mem_keys.mp (by rw [r.keys]; exact List.mem_toFinset.mpr hj))
  have transfer {j} (ho : j ∈ (x ++ z).keys ∨ (j ∈ y.keys ∧ j ∈ v.keys ∧ SameLinks b c j)) :
      SameLinks a (c ∪ u) j := by
    intro row hl
    rcases ho with hj | ⟨hy,hv,sl⟩
    · exact ⟨row,(outside hj).trans hl,rfl,rfl⟩
    · obtain ⟨s,hs,hp,hn⟩ := sl _ ((restrict_rows eq kb hy).trans hl)
      exact ⟨s,(keep hv).trans hs,hp,hn⟩
  have p := perm x v z
  refine ⟨?_,p.nodup_iff.mpr (List.nodup_append.mpr ⟨r.nd,
    (List.nodup_append.mp ((perm x y z).nodup_iff.mp h.nd)).2.1,?_⟩),?_,
    ⟨⟨x.localize h.stored.1.1 (fun _ hx => outside (List.mem_append_left _ hx)),
      v.localize r.stored (fun _ hv => keep hv)⟩,
      z.localize h.stored.2 (fun _ hz => outside (List.mem_append_right _ hz))⟩,?_,?_⟩
  · rw [Finmap.keys_union,r.keys,ku,← List.toFinset_append]
    ext i; simp only [List.mem_toFinset]; exact p.mem_iff.symm
  · intro i hi j hj he; subst j
    exact dc i (Finmap.mem_keys.mp (by rw [r.keys]; exact List.mem_toFinset.mpr hi))
      (Finmap.mem_keys.mp (by rw [ku]; exact List.mem_toFinset.mpr hj))
  · simpa only [items_append,r.items] using h.sorted
  · simp only [items_append,r.items]
    refine h.items.congr fun j hj => transfer ?_
    simp only [items_append,List.map_append,List.mem_append] at hj
    rcases hj with (hx|hy)|hz
    · exact .inl (List.mem_append_left _ (x.items_mem _ hx))
    · exact .inr ⟨y.items_mem _ hy,v.items_mem _ (by rwa [r.items]),r.itemLinks _ hy⟩
    · exact .inl (List.mem_append_right _ (z.items_mem _ hz))
  · intro i hi
    simp only [level_append,r.levels i hi]
    refine (h.levels i hi).congr fun j hj => transfer ?_
    simp only [level_append,List.mem_append] at hj
    rcases hj with (hx|hy)|hz
    · exact .inl (List.mem_append_left _ (x.level_mem i _ hx))
    · exact .inr ⟨y.level_mem i _ hy,v.level_mem i _ (by rwa [r.levels i hi]),r.levelLinks i hi _ hy⟩
    · exact .inl (List.mem_append_right _ (z.level_mem i _ hz))

end Band
