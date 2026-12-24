module

public import DCH.Parametric.OuterTrace

/-! Relating the witness ledger's population to the physical primary
root slots. Empty live contents may occur at several historical ranks;
they have no vertices and are omitted from a join selection. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer

open Kinetic BlockState IntervalTree.Ledger Finset
open scoped Classical

def Covers {σ rep} (w : Population) (ks : List (Block (σ := σ) rep)) :=
  ∀ B : Finset Point, B.Nonempty → (B ∈ w.blocks ↔ ∃ k ∈ ks, k.lines=B)

theorem Covers.disjoint {σ ops rep φ C} {w : Population} {ks : List (Block rep)}
    (hs : Merger.Spec (σ := σ) ops rep φ C) (cover : Covers w ks) (apart : Apart (primary hs) ks) :
    (↑w.blocks : Set (Finset Point)).Pairwise Disjoint := by
  intro B hB T hT ne
  by_cases b : B.Nonempty
  · by_cases t : T.Nonempty
    · obtain ⟨k,inside,rfl⟩ := (cover B b).1 hB
      obtain ⟨l,mem,rfl⟩ := (cover T t).1 hT
      exact apartSets (primary hs) ks apart (List.mem_toFinset.mpr (List.mem_map_of_mem inside))
        (List.mem_toFinset.mpr (List.mem_map_of_mem mem)) ne
    · simp [Finset.not_nonempty_iff_eq_empty.mp t]
  · simp [Finset.not_nonempty_iff_eq_empty.mp b]

theorem Covers.live {σ ops rep φ C} {w : Population} {ks : List (Block rep)}
    (hs : Merger.Spec (σ := σ) ops rep φ C) (cover : Covers w ks) :
    w.blocks.biUnion id = blockUnion (primary hs) ks := by
  ext p; rw [mem_biUnion,mem_blockUnion]; constructor
  · rintro ⟨b,hb,mem⟩; have ⟨k,hk,e⟩ := (cover b ⟨p,mem⟩).mp hb; exact ⟨k,hk,show p ∈ k.lines from e ▸ mem⟩
  · rintro ⟨k,hk,m⟩; exact ⟨k.lines,(cover _ ⟨p,m⟩).mpr ⟨k,hk,rfl⟩,m⟩

def PopulationGeometry (w : Population) : Mutation → Prop
  | .join sel _ => ∀ B ∈ sel, ∀ p ∈ vertexFinset B, p ∈ w.retained → Envelope.activity B p ⊆ w.span p
  | .place held spans => ∀ B ∈ w.blocks, ∀ p ∈ Hidden B held, p ∈ w.retained ∧ w.span p ⊆ spans p
  | _ => True

def SpanLegal (w : Population) : List Mutation → Prop
  | [] => True
  | c::cs => PopulationGeometry w c ∧ SpanLegal (w.after c) cs

theorem span_append (w : Population) (xs ys : List Mutation) :
    SpanLegal w (xs++ys) ↔ SpanLegal w xs ∧ SpanLegal (endPop w xs) ys := by
  induction xs generalizing w with
  | nil => simp [SpanLegal,endPop]
  | cons x xs ih => simp [SpanLegal,endPop,ih,and_assoc]

theorem legal_append (w : Population) (xs ys : List Mutation) :
    w.Legal (xs++ys) ↔ w.Legal xs ∧ (endPop w xs).Legal ys := by
  induction xs generalizing w with
  | nil => simp [Population.Legal,endPop]
  | cons x xs ih => simp [Population.Legal,endPop,ih,and_assoc]

theorem birth_cover {σ ops rep φ C} (hs : Merger.Spec (σ := σ) ops rep φ C) (w : Population) (z : Birth rep)
    (ks : List (Block rep)) (cover : Covers w (z.inputs++ks)) (apart : Apart (primary hs) (z.inputs++ks))
    (output : z.output.lines=z.selected.biUnion id) (within : PopulationGeometry w z.change) :
    w.Allows z.change ∧ Covers (w.after z.change) (z.output::ks) := by
  have selected (B : Finset Point) : B ∈ z.moving ↔ B.Nonempty ∧ ∃ k ∈ z.inputs, k.lines=B := by
    simp [Birth.moving,Birth.selected,nonempty_iff_ne_empty]
  have moving (B : Finset Point) (hb : B ∈ z.moving) : B ∈ w.blocks := by
    obtain ⟨nz,k,hk,rfl⟩ := (selected _).mp hb
    exact (cover _ nz).2 ⟨k,List.mem_append_left _ hk,rfl⟩
  have separated {B : Finset Point} (nz : B.Nonempty) (inR : ∃ k ∈ ks, k.lines=B) : B ∉ z.moving := by
    rintro inL
    obtain ⟨l,hl,e⟩ := (selected _).mp inL |>.2
    obtain ⟨k,hk,f⟩ := inR
    have cross := (List.pairwise_append.mp apart).2.2 l hl k hk
    obtain ⟨p,m⟩ := nz
    change Disjoint l.lines k.lines at cross
    exact disjoint_left.mp cross (e ▸ m) (f ▸ m)
  refine ⟨⟨moving,cover.disjoint hs apart,within⟩,?_⟩
  intro B nz
  change B ∈ insert (z.moving.biUnion id) (w.blocks \ z.moving) ↔ _
  rw [z.movingUnion,←output]
  constructor
  · intro mem
    rcases mem_insert.mp mem with rfl|old
    · exact ⟨_,List.mem_cons_self,rfl⟩
    · obtain ⟨hw,no⟩ := mem_sdiff.mp old
      obtain ⟨k,hk,e⟩ := (cover _ nz).mp hw
      rcases List.mem_append.mp hk with lhs|rhs
      · exact (no ((selected _).2 ⟨nz,k,lhs,e⟩)).elim
      · exact ⟨k,List.mem_cons_of_mem _ rhs,e⟩
  · rintro ⟨k,hk,e⟩; rcases List.mem_cons.mp hk with rfl|old
    · exact mem_insert.mpr (.inl e.symm)
    · exact mem_insert.mpr (.inr (mem_sdiff.mpr ⟨(cover _ nz).2 ⟨k,List.mem_append_right _ old,e⟩,
        separated nz ⟨k,old,e⟩⟩))

theorem place_cover {σ rep} {w : Population} (ks : List (Block (σ := σ) rep)) (cover : Covers w ks)
    (new_ : Finset Point) (span : Point → Set ℝ) : Covers (w.after (.place new_ span)) ks := cover

theorem singleton_cover {σ ops rep φ C} (hs : Merger.Spec (σ := σ) ops rep φ C) (w : Population) (p : Point)
    (ks : List (Block rep)) (cover : Covers w ks) (fresh : p ∉ blockUnion (primary hs) ks) :
    w.Allows (.singleton p) ∧ Covers (w.after (.singleton p)) (((primary hs).singleton p).ret::ks) := by
  refine ⟨show p ∉ w.blocks.biUnion id from (cover.live hs) ▸ fresh,?_⟩
  intro B nz
  have leaf := (primary hs).leaf_set p
  change ((primary hs).singleton p).ret.lines={p} at leaf
  simp only [Population.after,mem_insert,List.mem_cons]
  constructor
  · rintro (rfl|old)
    · exact ⟨_,.inl rfl,leaf⟩
    · obtain ⟨k,m,e⟩ := (cover _ nz).mp old; exact ⟨k,.inr m,e⟩
  · rintro ⟨k,rfl|m,e⟩
    · exact .inl (e.symm.trans leaf)
    · exact .inr ((cover _ nz).2 ⟨k,m,e⟩)

end DCH.Parametric.Outer
