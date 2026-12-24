module

public import DCH.Parametric.StageQuery
public import DCH.IntervalTree.PhysicalPlacement
public import DCH.IntervalTree.ForcedCount

/-! Connect the physical resident table to the full set of blocks
represented by a list of occupied primary catalog slots. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance IntervalTree.Ledger Finset
open scoped Classical

theorem mem_family {h} {vs : List (View h)} {B : Finset Point} :
    B ∈ family vs ↔ B.Nonempty ∧ ∃ v ∈ vs, v.lines=B := by
  simp [family,Finset.nonempty_iff_ne_empty]

theorem view_disjoint {h} {vs : List (View h)} (sep : separate vs) :
    (↑(family vs) : Set (Finset Point)).Pairwise Disjoint := by
  intro B hb C hc ne
  obtain ⟨_,v,m,eq⟩ := mem_family.mp hb
  obtain ⟨_,w,n,eq'⟩ := mem_family.mp hc
  rw [←eq,←eq']
  have hn := (mem_family.mp hb).1
  have hn' := (mem_family.mp hc).1
  have x : v≠w := by rintro rfl; exact ne (eq.symm.trans eq')
  induction vs with
  | nil => contradiction
  | cons a vs ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp m with rfl|mv <;> rcases List.mem_cons.mp n with rfl|nw
    · exact (x rfl).elim
    · exact head _ nw
    · exact (head _ mv).symm
    · exact ih rest (mem_family.mpr ⟨hn,_,mv,eq⟩)
        (mem_family.mpr ⟨hn',_,nw,eq'⟩) mv nw

def viewParts {h} (pos : 0<h) (vs : List (View h)) (sep : separate vs) := (view_catalog_pos pos vs sep).choose

theorem activity_published {h V} {tag : Point→ℕ} {s : Mutable V} {A : ℕ→Set ℝ} {vs : List (View h)}
    (pos : 0<h) (sep : separate vs) (pub : Maintenance.Published s A tag (payloads vs)) :
    Maintenance.Published s A tag (catalogs (catalogsOf (family vs) (viewParts pos vs sep))) := pub.congr (view_catalog_pos pos vs sep).choose_spec

def snapshot {h V} (vs : List (View h)) (tag : Point→ℕ) (s : Mutable V) (A : ℕ→Set ℝ) :=
  population (family vs) tag s A

/-- Historical empty slots may repeat, and a deletion may leave an empty
block in the ledger. Only the nonempty block sets affect witnesses. -/
structure Agrees {h V} (w : Population) (vs : List (View h)) (tag : Point→ℕ) (s : Mutable V) (A : ℕ→Set ℝ) : Prop where
  blocks : w.blocks.erase ∅=family vs
  kept : w.retained=(snapshot vs tag s A).retained
  spans : w.span=(snapshot vs tag s A).span

theorem Agrees.live {h V} {w : Population} {vs : List (View h)} {tag : Point→ℕ} {s : Mutable V} {A}
    (ok : Agrees w vs tag s A) : w.blocks.biUnion id=covered vs := by
  rw [←family_cover,←ok.blocks]; ext p
  simp only [mem_biUnion,mem_erase,id_eq]
  constructor
  · rintro ⟨B,hB,mp⟩; exact ⟨B,⟨nonempty_iff_ne_empty.mp ⟨_,mp⟩,hB⟩,mp⟩
  · rintro ⟨B,⟨_,hB⟩,mp⟩; exact ⟨B,hB,mp⟩

theorem Agrees.join {h V} {w : Population} {vs : List (View h)} {tag : Point→ℕ} {s : Mutable V}
    {A} (ok : Agrees w vs tag s A) (pos : 0<h) (sep : separate vs) (pub : Maintenance.Published s A tag (payloads vs))
    (chosen : Finset (Finset Point)) (inside : chosen⊆family vs) (rank : ℕ) :
    PopulationGeometry w (.join chosen rank) := by
  have g := population_join (activity_published pos sep pub) chosen inside rank
  intro B hb p hp m
  rw [ok.spans]; exact g B hb p hp (ok.kept ▸ m)

end DCH.Parametric.Outer.Catalog
