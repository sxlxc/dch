module

public import DCH.Geometry.Chain
import Mathlib.Tactic

/-! §3.2. Leaf ownership, visible vertices, and space in the two-level
extractor tree. Geometric statements also cover collinear inputs. -/

@[expose] public section

noncomputable section

namespace DCH.JoinDelete

open Finset

/-- Every point visible in a union is visible along its path of ownership. -/
theorem visible_in_child {A B : Finset Point} (hAB : A ⊆ B) {p : Point}
    (hp : p ∈ A) (hv : p ∈ vertexFinset B) : p ∈ vertexFinset A := by
  rw [mem_vertexFinset, upperVertex_iff_slopes] at hv ⊢
  exact ⟨hp, fun q hq => hv.2.1 q (hAB hq),
    fun l hl r hr => hv.2.2 l (hAB hl) r (hAB hr)⟩

theorem vertices_union_subset (A B : Finset Point) :
    vertexFinset (A ∪ B) ⊆ vertexFinset A ∪ vertexFinset B := by
  intro p hp
  have hz := upperVertices_subset _ (mem_vertexFinset.mp hp)
  rcases Finset.mem_union.mp hz with ha | hb
  · exact mem_union_left _ (visible_in_child subset_union_left ha hp)
  · exact mem_union_right _ (visible_in_child subset_union_right hb hp)

theorem closure_eq_of_vertices_live {S live : Finset Point} (h : live ⊆ S)
    (hv : vertexFinset S ⊆ live) : upperClosure live = upperClosure S := by
  apply (upperClosure_mono h).antisymm
  rw [← upperClosure_upperVertices S]
  exact upperClosure_mono fun _ hp => hv (mem_vertexFinset.mpr hp)

/-- A hidden deletion can be marked without changing the represented hull. -/
theorem mark_hidden {S live : Finset Point} (h : live ⊆ S)
    (hv : vertexFinset S ⊆ live) {p : Point} (hp : p ∉ vertexFinset S) :
    upperClosure (live.erase p) = upperClosure S :=
  closure_eq_of_vertices_live ((erase_subset ..).trans h) fun _ ha =>
    mem_erase.mpr ⟨fun he => hp (he ▸ ha), hv ha⟩

/-- A visible dead record can be physically removed. Iteration terminates since
every further purge reduces the finite physical set. The final hull equals the
hull of the live records, independently of the order of these purges. -/
def purge (S live : Finset Point) : Finset Point :=
  if h : ∃ p ∈ vertexFinset S, p ∉ live then purge (S.erase h.choose) live else S
termination_by S.card
decreasing_by
  apply card_erase_lt_of_mem
  exact upperVertices_subset _ (mem_vertexFinset.mp h.choose_spec.1)

theorem purge_spec (S live : Finset Point) (hl : live ⊆ S) :
    live ⊆ purge S live ∧ purge S live ⊆ S ∧ vertexFinset (purge S live) ⊆ live := by
  rw [purge]
  split
  next h =>
    have hsub : live ⊆ S.erase h.choose := fun q hq =>
      mem_erase.mpr ⟨fun he => h.choose_spec.2 (he ▸ hq), hl hq⟩
    have ih := purge_spec (S.erase h.choose) live hsub
    exact ⟨ih.1, ih.2.1.trans (erase_subset ..), ih.2.2⟩
  next h => exact ⟨hl, Subset.rfl, fun p hp => by_contra fun hn => h ⟨p, hp, hn⟩⟩
termination_by S.card
decreasing_by
  apply card_erase_lt_of_mem
  apply upperVertices_subset _
  apply mem_vertexFinset.mp
  rename_i hex
  exact hex.choose_spec.1

theorem purge_live_hull (S live : Finset Point) (h : live ⊆ S) :
    upperClosure (purge S live) = upperClosure live := by
  have spec := purge_spec S live h
  exact (closure_eq_of_vertices_live spec.1 spec.2.2).symm

/-- Physical representation at even levels. The implicit left child of each
join is the odd-level merger between the two subtrees. The other child is
the extractor leaf holding X. -/
inductive Tree
  | leaf (p : Option Point)
  | join (left right : Tree) (X : Finset Point)

def Tree.stored : Tree → Finset Point
  | .leaf p => p.toList.toFinset
  | .join l r X => (l.stored ∪ r.stored) ∪ X

def Tree.Valid : Tree → Prop
  | .leaf _ => True
  | .join l r X =>
    let children := l.stored ∪ r.stored
    let outer := vertexFinset (children ∪ X)
    l.Valid ∧ r.Valid ∧ Disjoint l.stored r.stored ∧ Disjoint children X ∧
      X ⊆ outer ∧ 2 * outer.card ≤ (vertexFinset children).card + 3 * X.card

/-- Number of stored list entries, counting leaves, both merger outputs, and
the extractor list. Each input locator belongs to a leaf or a child output. -/
def Tree.entries : Tree → ℕ
  | .leaf p => p.toList.length
  | .join l r X =>
    let children := l.stored ∪ r.stored
    l.entries + r.entries + X.card + (vertexFinset children).card +
      (vertexFinset (children ∪ X)).card

/-- A telescoping version of the linear-space proof. It does not assume that
every vertex of the odd-level child propagates to its parent. -/
theorem extractor_space (t : Tree) (ht : t.Valid) :
    t.entries + 3 * (vertexFinset t.stored).card ≤ 7 * t.stored.card := by
  induction t with
  | leaf p =>
    have hv : (vertexFinset (Tree.leaf p).stored).card ≤ (Tree.leaf p).stored.card :=
      card_le_card (fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h))
    obtain _ | p := p <;> simp [Tree.entries, Tree.stored] at * <;> omega
  | join l r X il ir =>
    obtain ⟨hl,hr,hd,hdx,_,hcap⟩ := ht
    specialize il hl
    specialize ir hr
    have hu := (card_le_card (vertices_union_subset l.stored r.stored)).trans (card_union_le _ _)
    simp only [Tree.entries, Tree.stored, card_union_of_disjoint hdx, card_union_of_disjoint hd]
    omega

/-- Pure extractor relocation. All root vertices outside the old extractor are
moved out of the left child. The represented points and their root hull survive. -/
theorem extract_relocate (C X : Finset Point) (hd : Disjoint C X)
    (hx : X ⊆ vertexFinset (C ∪ X)) :
    let V := vertexFinset (C ∪ X)
    let P := vertexFinset C ∩ V
    (C \ P) ∪ (X ∪ P) = C ∪ X ∧ X ∪ P = V ∧ Disjoint (C \ P) (X ∪ P) := by
  dsimp only
  have hp : vertexFinset C ∩ vertexFinset (C ∪ X) ⊆ C :=
    fun p h => upperVertices_subset _ (mem_vertexFinset.mp (mem_inter.mp h).1)
  refine ⟨?_, ?_, ?_⟩
  · ext p
    grind
  · ext p
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · exact hx h
      · exact (mem_inter.mp h).2
    · intro h
      have hs := upperVertices_subset _ (mem_vertexFinset.mp h)
      rcases mem_union.mp hs with hC | hX
      · exact mem_union_right _ (mem_inter.mpr ⟨visible_in_child subset_union_left hC h, h⟩)
      · exact mem_union_left _ hX
  · apply disjoint_left.mpr
    intro p hp₁ hp₂
    rcases mem_union.mp hp₂ with hX | hP
    · exact disjoint_left.mp hd (mem_sdiff.mp hp₁).1 hX
    · exact (mem_sdiff.mp hp₁).2 hP

end DCH.JoinDelete
