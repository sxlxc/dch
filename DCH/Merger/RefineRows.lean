module

public import DCH.Merger.RefineColor
public import DCH.Splitter.Public
import Mathlib.Tactic

/-! Inclusive splitter views of the inner chain in a construction site.
Splitting at an uncolored record produces two overlapping views. Their
only common column is the selected pivot. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set

variable {S T : Finset Point} {H : Finset Shortcut}
local notation "C" => PointCertificate S T H

structure SiteRows (read : ℝ → SiteInput S) (p q : Point) (xs : List ℝ) : Prop where
  sorted : xs.Pairwise (· < ·)
  key : ∀ x ∈ xs, (read x).p.1 = x
  extent : ∀ x ∈ xs, x ∈ Icc p.1 q.1
  complete : ∀ v ∈ upperVertices S, v.1 ∈ Icc p.1 q.1 → v.1 ∈ xs

theorem SiteRows.lookup {read : ℝ → SiteInput S} {p q xs} (h : SiteRows read p q xs)
    {v : Point} (hv : v ∈ upperVertices S) (range : v.1 ∈ Icc p.1 q.1) : (read v.1).p = v :=
  upperVertex_x_injective (read v.1).ray.vertex hv (h.key _ (h.complete _ hv range))

theorem take_through {xs : List ℝ} (ord : xs.Pairwise (· < ·)) {i : ℕ} (hi : i < xs.length) (x : ℝ) :
    x ∈ xs.take (i+1) ↔ x ∈ xs ∧ x ≤ xs[i] := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp h
    refine ⟨List.getElem_mem _,?_⟩
    rcases lt_or_eq_of_le (by omega : j ≤ i) with lt | rfl
    · exact (ord.rel_getElem_of_lt (by omega) hi lt).le
    · rfl
  · rintro ⟨mem,le⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
    have hj' : j ≤ i := le_of_not_gt (fun lt => (ord.rel_getElem_of_lt hi hj lt).not_ge le)
    exact List.mem_take_iff_getElem.mpr ⟨j,by omega,rfl⟩

theorem drop_from {xs : List ℝ} (ord : xs.Pairwise (· < ·)) {i : ℕ} (hi : i < xs.length) (x : ℝ) :
    x ∈ xs.drop i ↔ x ∈ xs ∧ xs[i] ≤ x := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := List.mem_drop_iff_getElem.mp h
    refine ⟨List.getElem_mem _,?_⟩
    cases j with
    | zero => simp
    | succ j => exact (ord.rel_getElem_of_lt hi (by omega) (show i < i+(j+1) by omega)).le
  · rintro ⟨mem,le⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
    have hj' : i ≤ j := le_of_not_gt (fun lt => (ord.rel_getElem_of_lt hj hi lt).not_ge le)
    exact List.mem_drop_iff_getElem.mpr ⟨j-i,by omega,by simp [Nat.add_sub_of_le hj']⟩

theorem SiteRows.split {read : ℝ → SiteInput S} {p q xs} (h : SiteRows read p q xs)
    {i : ℕ} (hi : i < xs.length) :
    let v := (read xs[i]).p
    SiteRows read p v (xs.take (i+1)) ∧ SiteRows read v q (xs.drop i) := by
  have key := h.key xs[i] (List.getElem_mem hi)
  have vx := h.extent xs[i] (List.getElem_mem hi)
  dsimp only
  constructor
  · refine ⟨h.sorted.sublist (List.take_sublist ..),fun x hx => h.key x ((take_through h.sorted hi x).mp hx).1,?_,?_⟩
    · intro x hx
      obtain ⟨mem,le⟩ := (take_through h.sorted hi x).mp hx
      exact ⟨(h.extent x mem).1,by simpa only [key] using le⟩
    · intro z hz range
      exact (take_through h.sorted hi _).mpr ⟨h.complete z hz ⟨range.1,range.2.trans (by simpa only [key] using vx.2)⟩,by simpa only [key] using range.2⟩
  · refine ⟨h.sorted.sublist (List.drop_sublist ..),fun x hx => h.key x ((drop_from h.sorted hi x).mp hx).1,?_,?_⟩
    · intro x hx
      obtain ⟨mem,le⟩ := (drop_from h.sorted hi x).mp hx
      exact ⟨by simpa only [key] using le,(h.extent x mem).2⟩
    · intro z hz range
      exact (drop_from h.sorted hi _).mpr ⟨h.complete z hz ⟨vx.1.trans (by simpa only [key] using range.1),range.2⟩,by simpa only [key] using range.1⟩

open scoped Classical

def SiteBits (read : ℝ → SiteInput S) (p q : C) (xs : List ℝ) (c : ProtectedColoring xs.length) :=
  ∀ i (hi : i < xs.length), c.inspect (i+1) =
    (decide (rightShadowTest (read xs[i]).ray p.right),decide (leftShadowTest (read xs[i]).ray q.left))

theorem SiteBits.uncolored {read : ℝ → SiteInput S} {p q : C} {xs c} (h : SiteBits read p q xs c)
    (i : ℕ) (hi : i < xs.length) : c.Uncolored (i+1) ↔
      ¬rightShadowTest (read xs[i]).ray p.right ∧ ¬leftShadowTest (read xs[i]).ray q.left := by
  have r := congrArg Prod.fst (h i hi)
  have b := congrArg Prod.snd (h i hi)
  simp [ProtectedColoring.inspect] at r b
  unfold ProtectedColoring.Uncolored
  grind

/-- The concrete color oracle for a pair of selected boundaries. These
cutoffs describe the color function passed to the tree splitter. -/
theorem SiteRows.coloring {read : ℝ → SiteInput S} (p q : C) {xs : List ℝ}
    (h : SiteRows read p.origin q.origin xs) :
    ∃ c : ProtectedColoring xs.length, SiteBits read p q xs c := by
  have ord : (xs.map read).Pairwise (fun a b => a.p.1 < b.p.1) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp only [List.getElem_map,h.key _ (List.getElem_mem _)]
    exact h.sorted.rel_getElem_of_lt (by simpa using hi) (by simpa using hj) lt
  obtain ⟨c,inspect⟩ := site_coloring (xs.map read) ord (some p.right) (some q.left)
  refine ⟨⟨⟨c.redEnd.val,by simpa using c.redEnd.isLt⟩,⟨c.beforeBlue.val,by simpa using c.beforeBlue.isLt⟩⟩,?_⟩
  intro i hi
  have both := inspect i (by simpa using hi)
  simp only [List.getElem_map] at both
  simpa [ProtectedColoring.inspect,siteRed,siteBlue] using both

theorem TreeSplitter_close_shrinks (s : TreeSplitter.Open ℝ) (c : ProtectedColoring s.items.length) :
    (TreeSplitter.close s).colors.Shrinks c := by
  simp only [TreeSplitter.close]
  split
  next h =>
    have zero : s.items.length = 0 := s.ends.size_ok ▸ h
    change c.redEnd.val ≤ 0 ∧ 0 ≤ c.beforeBlue.val
    have := c.redEnd.isLt
    omega
  next h =>
    change c.redEnd.val ≤ s.items.length ∧ 0 ≤ c.beforeBlue.val
    have := c.redEnd.isLt
    omega

end DCH.Merger
