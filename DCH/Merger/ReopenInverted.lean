module

public import DCH.Merger.InitialInversion
public import DCH.Merger.RetractedColors
import Mathlib.Tactic

/-! Open a suspended splitter when an old selected endpoint is now inverted.
The old pair of disjoint extents provides an uncolored record. The updated
color history follows from retraction of the surviving selected rays. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter
open scoped Classical

variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "C" => PointCertificate S T H
local notation "IEnd" => InitialEnd S T U H

inductive Former (old : PointCertificate S V K) (T U : Finset Point) (H : Finset Shortcut) where
  | retains (c : PointCertificate S T H) (same : old.origin = c.origin)
  | inverted (above : roof (UpperChain U) old.origin.1 < old.origin.2)

namespace Former
variable {p q : PointCertificate S V K}

def endpoint (f : Former p T U H) : IEnd := match f with
  | .retains c _ => .fixed (.selected c)
  | .inverted h => .inverted p.origin (RoofSite.vertex_height p.rays.vertex) h

def red (f : Former p T U H) : Option Point := match f with | .retains c _ => some c.right | .inverted _ => none

def blue (f : Former p T U H) : Option Point := match f with | .retains c _ => some c.left | .inverted _ => none

theorem point_eq (f : Former p T U H) : f.endpoint.point = p.origin := by cases f <;> simp_all [endpoint,InitialEnd.point,SiteEnd.point]

theorem red_shrinks (f : Former p T U H) (v : SiteInput S) (shrunk : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K) :
    siteRed f.red v → rightShadowTest v.ray p.right := by
  cases f with
  | retains c same => simpa [red,siteRed] using (replacement_shrinks_tests p c same shrunk v.ray).1
  | inverted => simp [red,siteRed]

theorem blue_shrinks (f : Former p T U H) (v : SiteInput S) (shrunk : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K) :
    siteBlue f.blue v → leftShadowTest v.ray p.left := by
  cases f with
  | retains c same => simpa [blue,siteBlue] using (replacement_shrinks_tests p c same shrunk v.ray).2
  | inverted => simp [blue,siteBlue]

end Former

def CurrentBits {xs : List ℝ} (read : ℝ → SiteInput S) (red blue : Option Point) (c : ProtectedColoring xs.length) :=
  ∀ i (hi : i < xs.length), c.inspect (i+1) = (decide (siteRed red (read xs[i])),decide (siteBlue blue (read xs[i])))

theorem currentBits_exist {read : ℝ → SiteInput S} {p q : Point} {xs : List ℝ} (rows : SiteRows read p q xs)
    (red blue : Option Point) : ∃ c : ProtectedColoring xs.length, CurrentBits read red blue c := by
  have ord : (xs.map read).Pairwise (fun a b => a.p.1 < b.p.1) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp only [List.getElem_map,rows.key _ (List.getElem_mem _)]
    exact rows.sorted.rel_getElem_of_lt (by simpa using hi) (by simpa using hj) lt
  obtain ⟨c,inspect⟩ := site_coloring (xs.map read) ord red blue
  refine ⟨⟨⟨c.redEnd.val,by simpa using c.redEnd.isLt⟩,⟨c.beforeBlue.val,by simpa using c.beforeBlue.isLt⟩⟩,?_⟩
  intro i hi
  have both := inspect i (by simpa using hi)
  simpa only [ProtectedColoring.inspect,List.getElem_map] using both

theorem freshHistory {read : ℝ → SiteInput S} (p q : PointCertificate S V K) (a : Former p T U H) (b : Former q T U H)
    {xs : List ℝ} {old now : ProtectedColoring xs.length} (previous : SiteBits read p q xs old)
    (current : CurrentBits read a.red b.blue now) (shrunk : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K) :
    old.Shrinks now := by
  have bits (i : ℕ) (hi : i < xs.length) :
      (i+1 ≤ now.redEnd.val → i+1 ≤ old.redEnd.val) ∧
      (now.beforeBlue.val < i+1 → old.beforeBlue.val < i+1) := by
    obtain ⟨r,b₀⟩ := Prod.mk.inj (show (_,_) = (_,_) from current i hi)
    obtain ⟨r',b'⟩ := Prod.mk.inj (show (_,_) = (_,_) from previous i hi)
    simp only [decide_eq_decide] at r b₀ r' b'
    exact ⟨fun h => r'.mpr (a.red_shrinks _ shrunk (r.mp h)),fun h => b'.mpr (b.blue_shrinks _ shrunk (b₀.mp h))⟩
  by_contra! no
  have rn := now.redEnd.isLt
  have bo := old.beforeBlue.isLt
  change ¬(_ ∧ _) at no
  push Not at no
  by_cases bad : old.redEnd.val < now.redEnd.val
  · have h := (bits old.redEnd.val (by omega)).1 (by omega)
    omega
  · have hlt := no (by omega : now.redEnd.val ≤ old.redEnd.val)
    have h := (bits now.beforeBlue.val (by omega)).2 (by omega)
    omega

theorem CurrentBits.uncovered {read : ℝ → SiteInput S} {xs : List ℝ} {red blue c} (h : CurrentBits (xs := xs) read red blue c)
    (i : ℕ) (hi : i < xs.length) : c.Uncolored (i+1) ↔ ¬siteRed red (read xs[i]) ∧ ¬siteBlue blue (read xs[i]) := by
  obtain ⟨r,b⟩ := Prod.mk.inj (show (_,_) = (_,_) from h i hi)
  simp only [decide_eq_decide] at r b
  unfold ProtectedColoring.Uncolored
  grind

structure Reopened {read : ℝ → SiteInput S} {p q : PointCertificate S V K} (a : Former p T U H) (b : Former q T U H) {xs : List ℝ}
    (s : Closed ℝ xs) (rows : SiteRows read p.origin q.origin xs) where
  colors : ProtectedColoring xs.length
  correct : CurrentBits read a.red b.blue colors
  history : s.colors.Shrinks colors
  l : Open ℝ
  r : Open ℝ
  x : ℝ
  opened : (s.query rows.sorted colors history).val = .split l x r
  key : (read x).p.1 = x
  range : x ∈ Icc p.origin.1 q.origin.1
  free : ¬siteRed a.red (read x) ∧ ¬siteBlue b.blue (read x)
  leftRows : SiteRows read p.origin (read x).p l.items
  rightRows : SiteRows read (read x).p q.origin r.items

theorem reopenInversion {read : ℝ → SiteInput S} (p q : PointCertificate S V K) (a : Former p T U H) (b : Former q T U H)
    {xs : List ℝ} (s : Closed ℝ xs) (rows : SiteRows read p.origin q.origin xs) (ord : p.origin.1 ≤ q.origin.1)
    (separated : p.right.1 < q.left.1) (previous : SiteBits read p q xs s.colors)
    (inversion : a.red = none ∨ b.blue = none) (shrunk : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) K) :
    Nonempty (Reopened a b s rows) := by
  obtain ⟨c,bits⟩ := currentBits_exist rows a.red b.blue
  have history := freshHistory p q a b previous bits shrunk
  have available : ∃ i, c.Uncolored i := by
    rcases inversion with left|right
    · have w := rows.complete _ p.rays.vertex ⟨le_rfl,ord⟩
      obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp w
      have same := rows.lookup p.rays.vertex ⟨le_rfl,ord⟩
      rw [←eq] at same
      have dir := ((read xs[i]).ray.directions_congr p.rays same).2
      refine ⟨i+1,(bits.uncovered i hi).mpr ⟨by simp [left,siteRed],?_⟩⟩
      intro h
      have test := b.blue_shrinks _ shrunk h
      have old : leftShadowTest p.rays q.left := by simpa only [leftShadowTest,same,dir] using test
      exact separated.not_ge ((leftTest_iff p q).mp old)
    · have w := rows.complete _ q.rays.vertex ⟨ord,le_rfl⟩
      obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp w
      have same := rows.lookup q.rays.vertex ⟨ord,le_rfl⟩
      rw [←eq] at same
      have dir := ((read xs[i]).ray.directions_congr q.rays same).1
      refine ⟨i+1,(bits.uncovered i hi).mpr ⟨?_,by simp [right,siteBlue]⟩⟩
      intro h
      have test := a.red_shrinks _ shrunk h
      have old : rightShadowTest q.rays p.right := by simpa only [rightShadowTest,same,dir] using test
      exact separated.not_ge ((rightTest_iff p q).mp old)
  let response := s.query rows.sorted c history
  have sound := response.property
  cases run : response.val with
  | pause later =>
    rw [run] at sound
    obtain ⟨i,unc⟩ := available
    exact (sound.2 i unc).elim
  | split l x r =>
    rw [run] at sound
    obtain ⟨k,unc,hl,hr,tip,_⟩ := sound
    obtain ⟨hk,kn⟩ := unc.real
    cases k with
    | zero => omega
    | succ i =>
      have hi : i < xs.length := by omega
      have eq : xs[i] = x := by
        rw [hl,List.take_succ_eq_append_getElem hi,List.getLast?_append] at tip
        simpa using tip
      have member : x ∈ xs := eq ▸ List.getElem_mem hi
      obtain ⟨lo,ro⟩ := rows.split hi
      exact ⟨⟨c,bits,history,l,r,x,run,rows.key x member,rows.extent x member,eq ▸ (bits.uncovered i hi).mp unc,
        by simpa only [hl,←eq] using lo,by simpa only [hr,Nat.succ_sub_one,←eq] using ro⟩⟩

end DCH.Merger
