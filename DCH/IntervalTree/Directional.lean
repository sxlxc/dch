module

public import DCH.IntervalTree.TwoSided
public import DCH.Kinetic.Lifetime
import Mathlib.Tactic

/-! Directional vertical searches. At a tie the minimum just to the
right selects the least abscissa among all attaining primal points.
Searching the slope-reflected index returns the other end of the face. -/

@[expose] public section
noncomputable section
namespace DCH.Kinetic
open Envelope

theorem RightActive.leftmost {S : Finset Point} {p : Point} {x : ℝ} (a : RightActive S p x)
    {q : Point} (hq : q ∈ S) (tie : dual q x = dual p x) : p.1 ≤ q.1 := by
  obtain ⟨_,y,hy,h⟩ := a
  have le := h q hq
  dsimp [dual] at le tie
  by_contra! gt
  nlinarith [mul_pos (sub_pos.mpr gt) (sub_pos.mpr hy)]

theorem rightActive_iff {S : Finset Point} {p : Point} (hp : p ∈ S) (x : ℝ) :
    RightActive S p x ↔ x ∈ activity S p ∧ ∀ q ∈ S, dual q x = dual p x → p.1 ≤ q.1 := by
  refine ⟨fun a => ⟨a.1,fun _ => a.leftmost⟩,?_⟩
  rintro ⟨act,h⟩
  obtain ⟨a⟩ := rightAnswer_exists S ⟨p,hp⟩ x
  have eq := (a.active p hp).antisymm (act a.line a.stored)
  have hx := (h _ a.stored eq).antisymm (a.rightActive.leftmost hp eq.symm)
  have he : p = a.line := by
    refine Prod.ext hx ?_
    dsimp [dual] at eq
    rw [hx] at eq
    linarith
  exact he ▸ a.rightActive

end DCH.Kinetic

namespace DCH.IntervalTree
open Kinetic Envelope Set Cslib.Algorithms.Lean

/-- With ties routed to the right, every fixed search path persists on a
nontrivial closed interval to the right of its query coordinate. -/
theorem Index.path_right (t : Index) (x : ℝ) :
    ∃ y > x, ∀ u ∈ Icc x y, t.path u = t.path x := by
  induction t with
  | stop => exact ⟨x+1,by linarith,by simp [path]⟩
  | bucket B t ih =>
    obtain ⟨y,hy,he⟩ := ih
    exact ⟨y,hy,fun u hu => by simp [path,he u hu]⟩
  | cut c l r il ir =>
    by_cases lt : x < c
    · obtain ⟨y,hy,he⟩ := il
      obtain ⟨v,hxv,hvc⟩ := exists_between lt
      refine ⟨min y v,lt_min hy hxv,fun u hu => ?_⟩
      have uc := (hu.2.trans (min_le_right y v)).trans_lt hvc
      simp [path,lt,uc,he u ⟨hu.1,hu.2.trans (min_le_left ..)⟩]
    · obtain ⟨y,hy,he⟩ := ir
      refine ⟨y,hy,fun u hu => ?_⟩
      have uc : ¬u < c := ((le_of_not_gt lt).trans hu.1).not_gt
      simp [path,lt,uc,he u hu]

theorem Index.rightActive_global {S : Finset Point} (t : Index) (ord : t.Ordered S univ)
    (cov : t.Covers S ∅ univ) {x : ℝ} {p : Point} (a : RightActive (t.path x) p x) :
    RightActive S p x := by
  have transfer (u : ℝ) : u ∈ activity (t.path u) p → u ∈ activity S p := by
    obtain ⟨hn,hs,eq⟩ := path_min t ord cov (mem_univ u)
    simp only [mem_activity hn,mem_activity hs,eq,imp_self]
  refine ⟨transfer _ a.1,?_⟩
  obtain ⟨u,hu,ha⟩ := a.2
  obtain ⟨y,hy,he⟩ := t.path_right x
  have pos := lt_min hu hy
  refine ⟨min u y,pos,transfer _ ?_⟩
  rw [he _ ⟨pos.le,min_le_right ..⟩]
  exact activity_between a.1 ha pos.le (min_le_left ..)

def DirectionalAnswer (S : Finset Point) (x : ℝ) : Option Point → Prop
  | none => S = ∅
  | some p => p ∈ S ∧ RightActive S p x

def directedLower (x : ℝ) : Option Point → Option Point → Option Point
  | none,b => b
  | a,none => a
  | some p,some q =>
    if dual p x < dual q x ∨ (dual p x = dual q x ∧ p.1 ≤ q.1) then some p else some q

private theorem takeLower {A B : Finset Point} {p q : Point} {x : ℝ}
    (hp : p ∈ A) (_hq : q ∈ B) (ap : RightActive A p x) (aq : RightActive B q x)
    (ord : dual p x < dual q x ∨ (dual p x = dual q x ∧ p.1 ≤ q.1)) :
    DirectionalAnswer (A ∪ B) x (some p) := by
  have pm := Finset.mem_union_left B hp
  refine ⟨pm,(rightActive_iff pm x).mpr ⟨?_,?_⟩⟩
  · have le := ord.elim le_of_lt fun h => h.1.le
    intro r hr
    exact (Finset.mem_union.mp hr).elim (ap.1 r) fun h => le.trans (aq.1 r h)
  · intro r hr eq
    rcases Finset.mem_union.mp hr with h | h
    · exact ap.leftmost h eq
    · have qr := aq.1 r h
      rw [eq] at qr
      rcases ord with lt | ⟨tie,le⟩
      · exact (lt.not_ge qr).elim
      exact le.trans (aq.leftmost h (eq.trans tie))

theorem directedLower_valid {A B : Finset Point} {x : ℝ} {a b : Option Point}
    (ha : DirectionalAnswer A x a) (hb : DirectionalAnswer B x b) :
    DirectionalAnswer (A ∪ B) x (directedLower x a b) := by
  cases a with
  | none => simpa [show A = ∅ from ha,directedLower] using hb
  | some p =>
    cases b with
    | none => simpa [show B = ∅ from hb,directedLower] using ha
    | some q =>
      simp only [directedLower]
      split
      next h => exact takeLower ha.1 hb.1 ha.2 hb.2 h
      next h =>
        rw [Finset.union_comm]
        apply takeLower hb.1 ha.1 hb.2 ha.2
        rcases lt_trichotomy (dual p x) (dual q x) with lt | eq | gt
        · exact (h (.inl lt)).elim
        · exact .inr ⟨eq.symm,(lt_of_not_ge (fun le => h (.inr ⟨eq,le⟩))).le⟩
        · exact .inl gt

structure SecondaryDirectional where
  query : Finset Point → ℝ → TimeM ℕ (Option Point)
  correct : ∀ B x, DirectionalAnswer B x (query B x).ret

def Index.directional (sec : SecondaryDirectional) (x : ℝ) : Index → TimeM ℕ (Option Point)
  | .stop => ⟨none,1⟩
  | .bucket B t => do
    let a ← sec.query B x
    let b ← t.directional sec x
    TimeM.tick 1
    return directedLower x a b
  | .cut c l r => do
    TimeM.tick 1
    if x < c then l.directional sec x else r.directional sec x

theorem Index.directional_path (t : Index) (sec : SecondaryDirectional) (x : ℝ) :
    DirectionalAnswer (t.path x) x (t.directional sec x).ret := by
  induction t with
  | stop => rfl
  | bucket B t ih => exact directedLower_valid (sec.correct B x) ih
  | cut c l r il ir =>
    by_cases h : x < c
    · simpa [directional,path,h] using il
    · simpa [directional,path,h] using ir

theorem Index.directional_correct {S : Finset Point} (t : Index) (sec : SecondaryDirectional)
    (ord : t.Ordered S univ) (cov : t.Covers S ∅ univ) (x : ℝ) :
    DirectionalAnswer S x (t.directional sec x).ret := by
  have h := t.directional_path sec x
  cases eq : (t.directional sec x).ret with
  | none =>
    rw [eq] at h
    exact ((path_min t ord cov (mem_univ x)).choose.ne_empty h).elim
  | some p =>
    rw [eq] at h
    exact ⟨t.path_subset ord x h.1,t.rightActive_global ord cov h.2⟩

theorem Index.directional_cost (t : Index) (sec : SecondaryDirectional) (x : ℝ) (K : ℕ)
    (fits : t.Fits (fun B => (sec.query B x).time ≤ K)) :
    (t.directional sec x).time ≤ t.queryBudget K := by
  induction t with
  | stop => rfl
  | bucket B t ih =>
    have h := ih fits.2
    have hb := fits.1
    simp [directional,queryBudget]; omega
  | cut c l r il ir =>
    simp only [directional,queryBudget,TimeM.time_bind,TimeM.time_tick]
    split
    · exact Nat.add_le_add_left ((il fits.1).trans (le_max_left ..)) 1
    · exact Nat.add_le_add_left ((ir fits.2).trans (le_max_right ..)) 1

end DCH.IntervalTree
