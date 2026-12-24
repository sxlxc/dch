module

public import DCH.Geometry.Vertices
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! # Finite upper-chain representation -/

@[expose] public section

namespace DCH

open Set

/-- Containment of all generators in another upper closure suffices for containment
of their entire downward-closed hull. -/
theorem upperClosure_min {S T : Set Point} (hst : S ⊆ upperClosure T) :
    upperClosure S ⊆ upperClosure T := by
  rintro p ⟨z, hp, hz⟩
  obtain ⟨w, hw, hxw⟩ := convexHull_min hst (convex_upperClosure T) hz
  exact ⟨w, hp.trans hw, hxw⟩

/-- The upper closure is the intersection of all its finite-slope supporting
halfplanes. This remains exact at vertical boundaries for finite input. -/
theorem mem_upperClosure_iff_dual {S : Finset Point} (hS : S.Nonempty) (p : Point) :
    p ∈ upperClosure S ↔ ∀ t, envelope S hS t ≤ dual p t := by
  constructor
  · exact fun hp t => dual_le_on_upperClosure (fun q hq => envelope_le hq t) p hp
  · intro hall
    by_contra! hn
    obtain ⟨s,t,hst,h⟩ := support_interval_of_above hn
    obtain ⟨u,hsu,hut⟩ := exists_between hst
    obtain ⟨q,hq,he⟩ := envelope_attained S hS u
    exact (h u ⟨hsu,hut⟩ q hq).not_ge (he.trans_le (hall u))

/-- A finite input is an upper vertex precisely when deleting it removes it
from the upper closure. -/
theorem upperVertex_iff_erase {S : Finset Point} {p : Point} (hp : p ∈ S) :
    p ∈ upperVertices S ↔ p ∉ upperClosure (S.erase p) := by
  classical
  constructor
  · intro hv hcl
    obtain ⟨s,t,hst,h⟩ := upperVertex_exposed_interval hv
    obtain ⟨u,hsu,hut⟩ := exists_between hst
    rcases (S.erase p).eq_empty_or_nonempty with he | hn
    · simp [he] at hcl
    obtain ⟨q,hq,he⟩ := envelope_attained _ hn u
    have hqp := Finset.mem_erase.mp hq
    exact (h u ⟨hsu,hut⟩ q hqp.2 hqp.1).not_ge
      (he.trans_le ((mem_upperClosure_iff_dual hn p).mp hcl u))
  · intro hr
    obtain ⟨s,t,hst,h⟩ := support_interval_of_above hr
    apply (upperVertices_dual hp).mpr
    refine ⟨s,t,hst, fun u hu => le_antisymm (le_envelope_iff.mpr ?_) (envelope_le hp u)⟩
    intro q hq
    rcases eq_or_ne q p with rfl | hn
    · rfl
    · exact (h u hu q (Finset.mem_erase.mpr ⟨hn,hq⟩)).le

/-- Erasing a redundant input preserves the whole upper closure. -/
theorem upperClosure_erase_of_not_vertex {S : Finset Point} {p : Point} (hp : p ∈ S)
    (hn : p ∉ upperVertices S) : upperClosure (S.erase p) = upperClosure S := by
  classical
  refine (upperClosure_mono (Finset.erase_subset p S)).antisymm (upperClosure_min ?_)
  intro q hq
  rcases eq_or_ne q p with rfl | hne
  · exact not_not.mp (hn ∘ (upperVertex_iff_erase hp).mpr)
  · exact subset_upperClosure _ (Finset.mem_erase.mpr ⟨hne, hq⟩)

/-- The strict upper vertices generate the entire upper closure, including all end rays. -/
theorem upperClosure_upperVertices (S : Finset Point) :
    upperClosure (upperVertices S) = upperClosure S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : (↑S : Set Point) ⊆ upperVertices S
    · rw [Subset.antisymm (upperVertices_subset _) h]
    · obtain ⟨p,hp,hn⟩ := Set.not_subset.mp h
      have hcl := upperClosure_erase_of_not_vertex hp hn
      have hv : upperVertices ↑(S.erase p) = upperVertices ↑S := congrArg (Set.extremePoints ℝ) hcl
      exact (congrArg upperClosure hv.symm).trans ((ih _ (Finset.erase_ssubset hp)).trans hcl)

/-- Vertex identities in a finite set. -/
noncomputable def vertexFinset (S : Finset Point) : Finset Point :=
  (S.finite_toSet.subset (upperVertices_subset _)).toFinset

@[simp] theorem mem_vertexFinset {S : Finset Point} {p : Point} :
    p ∈ vertexFinset S ↔ p ∈ upperVertices S := Set.Finite.mem_toFinset _

/-- The vertex chain in the paper's increasing horizontal order. -/
noncomputable def UpperChain (S : Finset Point) : List Point :=
  (vertexFinset S).toList.mergeSort (fun p q => decide (p.1 ≤ q.1))

@[simp] theorem mem_upperChain {S : Finset Point} {p : Point} :
    p ∈ UpperChain S ↔ p ∈ upperVertices S := by
  simp [UpperChain]

theorem upperVertex_x_injective {S : Set Point} :
    InjOn Prod.fst (upperVertices S) := by
  intro p hp q hq he
  by_contra hn
  have h₁ := upperVertex_column hq (upperVertices_subset _ hp) he hn
  have h₂ := upperVertex_column hp (upperVertices_subset _ hq) he.symm (Ne.symm hn)
  exact h₁.asymm h₂

theorem upperChain_increasing (S : Finset Point) :
    (UpperChain S).Pairwise (fun p q => p.1 < q.1) := by
  classical
  let L := (vertexFinset S).toList
  let cmp := fun (p q : Point) => decide (p.1 ≤ q.1)
  have hle : (UpperChain S).Pairwise (fun p q => p.1 ≤ q.1) := by
    simpa [UpperChain, cmp, L] using List.pairwise_mergeSort (le := cmp)
      (by simp [cmp]; exact fun _ _ _ => le_trans)
      (by simpa [cmp] using fun (p q : Point) => le_total p.1 q.1) L
  have hnd : (UpperChain S).Nodup :=
    (List.mergeSort_perm L cmp).nodup_iff.mpr (Finset.nodup_toList _)
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  apply lt_of_le_of_ne ((List.pairwise_iff_getElem.mp hle) i j hi hj hij)
  intro he
  have hij' := upperVertex_x_injective (mem_upperChain.mp (List.getElem_mem hi))
    (mem_upperChain.mp (List.getElem_mem hj)) he
  exact (List.pairwise_iff_getElem.mp hnd i j hi hj hij) hij'

/-- Consecutive upper-chain edges make a strict clockwise turn. -/
theorem upperChain_turn {S : Finset Point} {L R : List Point} {l p r : Point}
    (h : UpperChain S = L ++ l :: p :: r :: R) : edgeSlope p r < edgeSlope l p := by
  have hsorted := upperChain_increasing S
  rw [h] at hsorted
  have htail : (l :: p :: r :: R).Pairwise (fun a b => a.1 < b.1) :=
    (List.pairwise_append.mp hsorted).2.1
  have hprTail : (p :: r :: R).Pairwise (fun a b => a.1 < b.1) :=
    (List.pairwise_cons.mp htail).2
  have hlp : l.1 < p.1 := List.rel_of_pairwise_cons htail (by simp)
  have hpr : p.1 < r.1 := List.rel_of_pairwise_cons hprTail (by simp)
  have hlmem : l ∈ UpperChain S := by rw [h]; simp
  have hpmem : p ∈ UpperChain S := by rw [h]; simp
  have hrmem : r ∈ UpperChain S := by rw [h]; simp
  have hlS : l ∈ (S : Set Point) := upperVertices_subset _ (mem_upperChain.mp hlmem)
  have hrS : r ∈ (S : Set Point) := upperVertices_subset _ (mem_upperChain.mp hrmem)
  exact upperVertex_slopes (S := (S : Set Point))
    (mem_upperChain.mp hpmem) hlS hrS hlp hpr

/-- Every input has an upper-chain vertex weakly to its left. -/
theorem upperChain_xcover {S : Finset Point} {a : Point} (ha : a ∈ S) :
    ∃ v ∈ UpperChain S, v.1 ≤ a.1 := by
  classical
  let left := S.filter fun q => q.1 ≤ a.1
  obtain ⟨u, hu, hmin⟩ := left.exists_min_image Prod.fst
    ⟨a, Finset.mem_filter.mpr ⟨ha, le_rfl⟩⟩
  obtain ⟨huS, hua⟩ := Finset.mem_filter.mp hu
  let column := S.filter fun q => q.1 = u.1
  obtain ⟨v, hv, hmax⟩ := column.exists_max_image Prod.snd
    ⟨u, Finset.mem_filter.mpr ⟨huS, rfl⟩⟩
  obtain ⟨hvS, hvu⟩ := Finset.mem_filter.mp hv
  have hxmin : ∀ q ∈ S, v.1 ≤ q.1 := by
    intro q hq
    by_cases hleft : q.1 ≤ a.1
    · rw [hvu]
      exact hmin q (Finset.mem_filter.mpr ⟨hq, hleft⟩)
    · have hright : a.1 < q.1 := lt_of_not_ge hleft
      rw [hvu]
      exact hua.trans hright.le
  have hvle : v.1 ≤ a.1 := by rw [hvu]; exact hua
  have hcolumn : ∀ q ∈ S, q.1 = v.1 → q ≠ v → q.2 < v.2 := by
    intro q hq hx hne
    have hqcol : q ∈ column := Finset.mem_filter.mpr ⟨hq, hx.trans hvu⟩
    have hqmax := hmax q hqcol
    have hneq : q.2 ≠ v.2 := fun he => hne (Prod.ext hx he)
    exact lt_of_le_of_ne hqmax hneq
  have hturn : ∀ l ∈ S, ∀ r ∈ S, l.1 < v.1 → v.1 < r.1 →
      edgeSlope v r < edgeSlope l v := by
    intro l hl r hr hlv hvr
    exact False.elim ((not_lt_of_ge (hxmin l hl)) hlv)
  have hvvertex : v ∈ upperVertices S :=
    (upperVertex_iff_slopes (S := S) (p := v)).2 ⟨hvS, hcolumn, hturn⟩
  exact ⟨v, mem_upperChain.mpr hvvertex, hvle⟩

end DCH
