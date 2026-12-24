module

public import DCH.Parametric.SlotStage
public import DCH.IntervalTree.MaintainedQuery

/-! The slot-by-slot mutable catalog is the cover used by the
arbitrary-time vertical query. Empty historical blocks contribute no
reports, even when several occupied slots have become empty. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical

def family {h} (vs : List (View h)) := (vs.map View.lines).toFinset.erase ∅

theorem family_cover {h} (vs : List (View h)) : (family vs).biUnion id=covered vs := by
  ext p; rw [mem_covered]; simp only [family,Finset.mem_biUnion,Finset.mem_erase,List.mem_toFinset,List.mem_map,id_eq]
  constructor
  · rintro ⟨B,⟨_,v,m,rfl⟩,pv⟩; exact ⟨v,m,pv⟩
  · rintro ⟨v,m,pv⟩; exact ⟨v.lines,⟨Finset.nonempty_iff_ne_empty.mp ⟨_,pv⟩,v,m,rfl⟩,pv⟩

theorem choice_unique {h} {vs : List (View h)} {a b : View h} (sep : separate vs) (x : a ∈ vs) (y : b ∈ vs)
    (eq : a.lines=b.lines) (nz : a.lines.Nonempty) : a=b := by
  induction vs with
  | nil => contradiction
  | cons v vs ih =>
    obtain ⟨disj,tail⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp x with rfl|ma <;> rcases List.mem_cons.mp y with rfl|mb
    · rfl
    · obtain ⟨p,pv⟩ := nz; exact False.elim (Finset.disjoint_left.mp (disj _ mb) pv (eq ▸ pv))
    · obtain ⟨p,pv⟩ := nz; exact False.elim (Finset.disjoint_left.mp (disj _ ma) (eq ▸ pv) pv)
    · exact ih tail ma mb

theorem empty_payloads {h} (v : View h) (eq : v.lines=∅) : v.payloads=[] := by
  let part := v.part
  have chain : UpperChain v.lines=[] := eq ▸ (empty_rep h).1.symm
  have nil : part.chunks=[] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro c mc
    obtain ⟨p,mem⟩ := List.exists_mem_of_ne_nil c (List.ne_nil_of_length_pos (part.packed c mc).1)
    have bad := List.mem_flatten.mpr ⟨c,mc,mem⟩
    rw [part.sequence,chain] at bad; contradiction)
  change (describe none none part.chunks).ret=[]; rw [nil]; rfl

theorem chunks_cast {a b : Finset Point} {h} (eq : a=b) (s : Maintained.Partition a h) :
    (eq ▸ s : Maintained.Partition b h).chunks=s.chunks := by cases eq; rfl

theorem view_catalog_pos {h} (pos : 0<h) (vs : List (View h)) (sep : separate vs) :
    ∃ part : ∀ B, Maintained.Partition B h,
      ∀ r, r ∈ payloads vs ↔ r ∈ catalogs (catalogsOf (family vs) part) := by
  let bs := family vs
  let part (B : Finset Point) : Maintained.Partition B h :=
    if m : ∃ v ∈ vs, v.lines=B then ((m.choose_spec.2) ▸ m.choose.part)
    else Maintained.Partition.seed B h pos
  have belongs (v : View h) (m : v ∈ vs) (nz : v.lines.Nonempty) : (part v.lines).chunks=v.part.chunks := by
    have ok : ∃ r ∈ vs, r.lines=v.lines := ⟨v,m,rfl⟩
    have eq := choice_unique sep ok.choose_spec.1 m ok.choose_spec.2 (ok.choose_spec.2.symm ▸ nz)
    unfold part; rw [dite_eq_left ok,chunks_cast,eq]
  have same (r : Payload) : r ∈ payloads vs ↔ r ∈ catalogs (catalogsOf bs part) := by
    change r ∈ vs.flatMap View.payloads ↔ r ∈ catalogs (catalogsOf (family vs) part)
    simp only [catalogs,catalogsOf,family,List.mem_flatMap,List.mem_map,Finset.mem_toList,Finset.mem_erase,List.mem_toFinset]
    constructor
    · rintro ⟨v,m,hr⟩; have nz : v.lines.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun e => List.not_mem_nil (empty_payloads v e ▸ hr))
      exact ⟨v.part.chunks,⟨v.lines,⟨nz.ne_empty,v,m,rfl⟩,belongs v m nz⟩,hr⟩
    · rintro ⟨cs,⟨B,⟨nz,v,m,rfl⟩,rfl⟩,hit⟩
      rw [belongs v m (Finset.nonempty_iff_ne_empty.mpr nz)] at hit
      exact ⟨v,m,hit⟩
  exact ⟨part,same⟩

theorem view_catalog {j} (vs : List (View (rankBudget j))) (sep : separate vs) :
    ∃ part : ∀ B, Maintained.Partition B (rankBudget j),
      ∀ r, r ∈ payloads vs ↔ r ∈ catalogs (catalogsOf (family vs) part) := view_catalog_pos (Nat.add_pos_left (by decide) _) vs sep

theorem stage_queries {j V E} (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Mutable V)
    (vs : List (View (rankBudget j))) (sep : separate vs) (tickets : ∀ p ∈ covered vs, point (tag p)=p)
    (w : Stage (degree j) hp point tag s ((covered vs).image tag) (payloads vs)) :
    ∃ A, Maintenance.Rep j hp point (family vs) A s.toState := by
  let bs := family vs
  obtain ⟨part,same⟩ := view_catalog vs sep
  have pool : bs.biUnion id=covered vs := family_cover vs
  apply Stage.queries (parts := part) (bs := bs)
  · rw [pool]; exact w.congr same
  · rwa [pool]

end DCH.Parametric.Outer.Catalog
