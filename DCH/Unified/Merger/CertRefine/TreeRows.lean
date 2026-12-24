module

public import DCH.Unified.Merger.CertRefine.Side
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine.Seed
open PointerMachine HeapFrame
open FingerTree24Mut (NTree Item interleave_mem_iff optPtr item2Field)
open FingerTree24 (payloadField)
open scoped Classical

private theorem itemSlot {xs : List Item} {i j : ℕ}
    (h : optPtr (xs[i]?.map Item.addr) = .ptr j) : j ∈ xs.map Item.addr := by
  cases e : xs[i]? with
  | none => simp [e,optPtr] at h
  | some x =>
    have m := List.mem_of_getElem? e
    simp [e,optPtr] at h
    exact List.mem_map.mpr ⟨x,m,h⟩

/-- Field nine on an internal node is its third item reference. Only
field nine of an actual item may point out of the tree. -/
private theorem node_slot {h : Rows 10} {i j : ℕ} {r : Row}
    (rd : h.lookup i = some r) (ptr : r payloadField = .ptr j) :
    ∀ {n par : ℕ} (t : NTree n), t.NodesStored h par →
      i ∈ t.allNodeAddrs → j ∈ t.allItemAddrs := by
  intro n
  induction n with
  | zero =>
    intro par t stored m
    obtain ⟨⟨v,l,_,_,_,_,_,_,_,slot⟩,_⟩ := stored
    have eq : i = t.addr := by simpa [NTree.allNodeAddrs,NTree.nodeLevels,NTree.levelAt] using m
    subst i
    obtain rfl := Option.some.inj (rd.symm.trans l)
    exact itemSlot (slot.symm.trans ptr)
  | succ n ih =>
    intro par t stored m
    obtain ⟨⟨v,l,_,_,_,_,_,_,_,slot⟩,_,children⟩ := stored
    rcases (t.mem_allNodeAddrs_branch i).mp m with rfl | ⟨c,mc,mi⟩
    · obtain rfl := Option.some.inj (rd.symm.trans l)
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp (itemSlot (slot.symm.trans ptr))
      exact List.mem_map.mpr ⟨x,(interleave_mem_iff _ _ (by simp [t.hlen]) x).mpr (.inl mx),rfl⟩
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp (ih c (children _ mc) mi)
    exact List.mem_map.mpr ⟨x,(interleave_mem_iff _ _ (by simp [t.hlen]) x).mpr
      (.inr ⟨c.inOrder,List.mem_map.mpr ⟨c,mc,rfl⟩,mx⟩),rfl⟩

variable {owned h : Rows 10} {xs : List Item} {side : Bool} {ps : List Point}

theorem Payloads.mem (a : Payloads owned side ps xs) {x : Item} (m : x ∈ xs)
    {j : ℕ} (eq : x.payload = .ptr j) : j ∈ owned.keys := by
  unfold Payloads at a
  induction a with
  | nil => cases m
  | cons rel _ ih =>
    rcases List.mem_cons.mp m with rfl | hm
    · obtain ⟨_,b,p,_,l,_⟩ := rel
      obtain rfl := Word.ptr.inj (eq.symm.trans p)
      exact Finmap.mem_of_lookup_eq_some l
    exact ih hm

theorem tree_closed {root : Word} {p : ℕ} (shape : Splitter.OpenShape root xs p h)
    (points : Payloads owned side ps xs) {i : ℕ} {r : Row} (rd : h.lookup i = some r)
    (f : Fin 10) (j : ℕ) (ptr : r f = .ptr j) : j ∈ h.keys ∨ j ∈ owned.keys := by
  cases shape with
  | empty => simp at rd
  | live model =>
    by_cases eq : f = payloadField
    · subst f
      obtain ⟨_,t,_,rfl,_,_,keys,stored,_⟩ := model
      have m : i ∈ h.keys := Finmap.mem_of_lookup_eq_some rd
      rw [keys,List.mem_toFinset,NTree.allAddrs,List.mem_append] at m
      rcases m with mi | mn
      · obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mi
        obtain ⟨_,v,l,_,_,_,_,_,_,_,pay⟩ := t.item_stored_of_mem_inOrder stored x mx
        obtain rfl := Option.some.inj (rd.symm.trans l)
        exact .inr (points.mem mx (pay.symm.trans ptr))
      left
      rw [keys,List.mem_toFinset]
      exact List.mem_append_left _ (node_slot rd ptr t stored mn)
    exact .inl (model.closed_ptrs i r rd f eq j ptr)

end DCH.Unified.Merger.CertRefine.Seed
