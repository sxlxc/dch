module

public import DCH.Merger.OrdinaryStreak
public import DCH.Merger.TrimSplitter
import Mathlib.Tactic

/-! One actual query at an aligned ordinary construction site. Its result
is either a stored gap certificate or the two inner splitter views and a
strictly interior, uncolored pivot. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set TreeSplitter

variable {S T : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H

structure ProbeCut (read : ℝ → SiteInput S) (p q : End) {xs : List ℝ}
    (s : Closed ℝ xs) (c : ProtectedColoring xs.length) (ord : xs.Pairwise (· < ·)) (hm : s.colors.Shrinks c) where
  left : Open ℝ
  right : Open ℝ
  x : ℝ
  called : (s.query ord c hm).val = .split left x right
  key : (read x).p.1 = x
  interior : x ∈ Ioo p.point.1 q.point.1
  uncolored : ¬siteRed p.redExit (read x) ∧ ¬siteBlue q.blueExit (read x)
  leftRows : SiteRows read p.point (read x).p left.items
  rightRows : SiteRows read (read x).p q.point right.items

theorem siteProbe {read : ℝ → SiteInput S} (p q : End) {xs : List ℝ}
    (s : Closed ℝ xs) (rows : SiteRows read p.point q.point xs) (ord : p.Ordered q)
    (c : ProtectedColoring xs.length) (bits : SiteEnd.Bits read p q xs c) (hm : s.colors.Shrinks c) :
    (∃ later, (s.query rows.sorted c hm).val = .pause later ∧
      Nonempty (SlabWitness S T H p.toRight q.toLeft)) ∨
      Nonempty (ProbeCut read p q s c rows.sorted hm) := by
  classical
  let response := s.query rows.sorted c hm
  have sound := response.property
  cases run : response.val with
  | pause later =>
    rw [run] at sound
    refine .inl ⟨later,rfl,p.covered_gap q ord ?_⟩
    intro v range
    have hv := rows.complete _ v.ray.vertex range
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hv
    have geom : (read xs[i]).p = v.p := eq ▸ rows.lookup v.ray.vertex range
    obtain ⟨sl,sr⟩ := (read xs[i]).ray.directions_congr v.ray geom
    have no := mt (bits.uncolored i hi).mpr (sound.2 (i+1))
    simp only [siteRed,siteBlue,rightShadowTest,leftShadowTest,sl,sr,geom] at no ⊢
    exact Classical.byContradiction fun bad => no (not_or.mp bad)
  | split left x right =>
    rw [run] at sound
    obtain ⟨k,found,hl,hr,tip,_⟩ := sound
    obtain ⟨hk,kn⟩ := found.real
    cases k with
    | zero => omega
    | succ i =>
      have hi : i < xs.length := by omega
      simp only [Nat.succ_sub_one] at hr
      have key : xs[i] = x := by
        rw [hl,List.take_succ_eq_append_getElem hi,List.getLast?_append] at tip
        simpa using tip
      have mem : x ∈ xs := key ▸ List.getElem_mem hi
      have unm := bits.uncolored i hi |>.mp found
      rw [key] at unm
      have eqx := rows.key x mem
      have hpos := p.pivot_interior q (read x) (by rw [eqx]; exact rows.extent x mem) unm.1 unm.2
      obtain ⟨l,r⟩ := rows.split hi
      exact .inr ⟨⟨left,right,x,run,eqx,eqx ▸ hpos,unm,by simpa only [hl,←key] using l,
        by simpa only [hr,←key] using r⟩⟩

theorem SiteRows.trimRight {read : ℝ → SiteInput S} {p q : Point} {s : Open ℝ}
    (rows : SiteRows read p q s.items) (u : Point) (small : u.1 ≤ q.1) :
    SiteRows read p u (trimSplitter .high u.1 s).1.items := by
  have members := (trimSplitter_spec .high u.1 s).2
  refine ⟨(trimSplitter .high u.1 s).1.sorted,fun x h => rows.key x ((members x).mp h).1,?_,?_⟩
  · intro x h
    obtain ⟨hx,hu⟩ := (members x).mp h
    exact ⟨(rows.extent x hx).1,hu⟩
  · intro v hv h
    exact (members _).mpr ⟨rows.complete _ hv ⟨h.1,h.2.trans small⟩,h.2⟩

theorem SiteRows.trimLeft {read : ℝ → SiteInput S} {p q : Point} {s : Open ℝ}
    (rows : SiteRows read p q s.items) (u : Point) (small : p.1 ≤ u.1) :
    SiteRows read u q (trimSplitter .low u.1 s).1.items := by
  have members := (trimSplitter_spec .low u.1 s).2
  refine ⟨(trimSplitter .low u.1 s).1.sorted,fun x h => rows.key x ((members x).mp h).1,?_,?_⟩
  · intro x h
    obtain ⟨hx,hu⟩ := (members x).mp h
    exact ⟨hu,(rows.extent x hx).2⟩
  · intro v hv h
    exact (members _).mpr ⟨rows.complete _ hv ⟨small.trans h.1,h.2⟩,h.1⟩

end DCH.Merger
