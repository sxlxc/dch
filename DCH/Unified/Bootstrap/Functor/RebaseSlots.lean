module

public import DCH.Unified.Bootstrap.Functor.PrimaryStep
import Mathlib.Tactic

/-! Extending a ticket book leaves the physical addresses used by all
old point lists, chunk headers, and merger blocks unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog
open PrimaryCatalog PrimaryTicket PrimaryChunkDLL
open scoped Classical

variable {tk tk' : ℕ → ℕ} {tag tag' : Point → ℕ} {m pts : Rows 12} {left right h t : Word}

theorem retag_points {ids ps} (ok : PtListOwned12 tk tag pts ids h t ps)
    (eq : ∀ p ∈ ps, tk' (tag' p) = tk (tag p)) :
    PtListOwned12 tk' tag' pts ids h t ps := by
  induction ids generalizing ps pts h with
  | nil => cases ps <;> exact ok
  | cons a ids ih =>
    cases ps with
    | nil => cases ids <;> exact ok
    | cons p ps =>
      cases ids with
      | nil =>
        cases ps with
        | nil =>
          obtain ⟨x, y, r, rd, ptr, rest⟩ := ok
          exact ⟨x, y, r, rd, by rw [eq _ List.mem_cons_self, ptr], rest⟩
        | cons => exact ok
      | cons i ids =>
        cases ps with
        | nil => exact ok
        | cons q qs =>
          obtain ⟨x, y, r, rest, rd, miss, ptr, next, nils, tail⟩ := ok
          exact ⟨x, y, r, rest, rd, miss, by rw [eq _ List.mem_cons_self, ptr], next, nils,
            ih tail (fun z hz => eq z (.tail _ hz))⟩

theorem retag_chunk {r e} (ok : ChunkNode12 tk tag pts r left right e)
    (eq : ∀ p ∈ e.pts, tk' (tag' p) = tk (tag p)) :
    ChunkNode12 tk' tag' pts r left right e := by
  obtain ⟨key, ⟨a, b, ids, head, list⟩, first, last, rest⟩ := ok
  exact ⟨key, ⟨a, b, ids, head, retag_points list eq⟩,
    by rw [eq e.first (List.head_mem e.ne), first], by rw [eq e.last (List.getLast_mem e.ne), last], rest⟩

theorem retag_list {es} (ok : ChunkDLL12 tk tag m pts left right h t es)
    (eq : ∀ e ∈ es, ∀ p ∈ e.pts, tk' (tag' p) = tk (tag p)) :
    ChunkDLL12 tk' tag' m pts left right h t es := by
  induction es generalizing m pts left h with
  | nil => exact ok
  | cons e es ih =>
    cases es with
    | nil =>
      obtain ⟨a, b, r, key, node⟩ := ok
      exact ⟨a, b, r, key, retag_chunk node (eq e List.mem_cons_self)⟩
    | cons f fs =>
      obtain ⟨a, b, r, ch, p, ps, key, miss, split, dis, node, tail⟩ := ok
      exact ⟨a, b, r, ch, p, ps, key, miss, split, dis, retag_chunk node (eq e List.mem_cons_self),
        ih tail (fun x hx => eq x (.tail _ hx))⟩

variable {keys keys' : Finset ℕ} {j : ℕ} {M : PhysMerger} {J : PhysJoinDelete M}
  {b b' : TicketBook}

theorem retag_tree {rb cs} (ok : ChunkTreeRep12 tk tag keys rb h t cs m)
    (inc : keys ⊆ keys') (eq : ∀ p ∈ cs.flatten, tk' (tag' p) = tk (tag p)) :
    ChunkTreeRep12 tk' tag' keys' rb h t cs m := by
  obtain ⟨rows, ch, pt, tree, es, own, dc, dp, sep, rfl, mem, sorted, list, rest⟩ := ok
  have same (e) (he : e ∈ es) (p) (hp : p ∈ e.pts) :=
    eq p (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, hp⟩)
  refine ⟨rows, ch, pt, tree, es, own, dc, dp, sep, rfl, ?_, sorted, retag_list list same, rest⟩
  intro e he p hp
  rw [same _ he _ hp]
  exact inc (mem _ he _ hp)

theorem rebase_slot {v : Slot j} (ok : Slot.Stored J b tk keys v)
    (ext : b.Extends b') (inc : keys ⊆ keys')
    (eq : ∀ p ∈ b.domain, tk' (b'.tag p) = tk (b.tag p)) :
    Slot.Stored J b' tk' keys' v := by
  obtain ⟨block, tree, chain, pos, dom⟩ := ok
  refine ⟨J.rep_congr_dir block (fun p hp => eq p (dom p hp).1),
    retag_tree tree inc ?_, chain, pos, ?_⟩
  · rw [chain]
    intro p hp
    have old := (dom p (J.live_sub_hist block (upperVertices_subset _ (mem_upperChain.mp hp)))).1
    simpa [issuedTag, old, ext.old old] using eq p old
  · intro p hp
    rw [eq p (dom p hp).1]
    exact ⟨ext.old (dom p hp).1, inc (dom p hp).2⟩

theorem rebase_slots {vs : List (Slot j)} {rows} (ok : Slots12 J b tk keys m vs rows)
    (ext : b.Extends b') (inc : keys ⊆ keys')
    (eq : ∀ p ∈ b.domain, tk' (b'.tag p) = tk (b.tag p)) :
    Slots12 J b' tk' keys' m vs rows := by
  induction ok with
  | nil => exact .nil
  | cons stored links dc db _ ih => exact .cons (rebase_slot stored ext inc eq) links dc db ih

end DCH.Unified.Bootstrap.Functor
