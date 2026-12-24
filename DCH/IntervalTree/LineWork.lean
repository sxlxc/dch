module

public import DCH.IntervalTree.LineEdit
import Mathlib.Tactic

/-! The expensive secondary deletion occurs exactly on a failed span
test. One line edit creates at most one new exceptional handle over
all tested nodes, funding the subsequent physical clean operations. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory
open Parametric Cslib.Algorithms.Lean BTree.Addressed Sentinels Finset Registry
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

theorem extra_step {s t : Registry.State} (vs : s.Valid) (vt : t.Valid) (i : ℕ)
    (sameA : ∀ j, j≠i → t.actual.owner j=s.actual.owner j)
    (sameC : ∀ j, j≠i → t.canonical.owner j=s.canonical.owner j) (U : Finset ℕ) :
    bad U t ≤ bad U s+1 := by
  have bound k : (extra t k).card ≤ (extra s k).card+(if t.actual.owner i=some k then 1 else 0) := by
    have sub (j) (inNew : j ∈ extra t k) (other : j≠i) : j ∈ extra s k := by
      have h := ((populations vt k).2.2.1 j).mp inNew
      rw [sameA j other,sameC j other] at h; exact ((populations vs k).2.2.1 j).mpr h
    by_cases atK : t.actual.owner i=some k
    · have included : extra t k ⊆ insert i (extra s k) := fun j hj => (eq_or_ne j i).elim
          (fun e => e ▸ mem_insert_self ..) (fun ne => mem_insert_of_mem (sub _ hj ne))
      simpa [atK] using (card_le_card included).trans (card_insert_le _ _)
    · have included : extra t k ⊆ extra s k := fun j hj => sub _ hj (fun e => atK (e ▸ ((populations vt k).2.2.1 j).mp hj |>.1))
      simpa [atK] using card_le_card included
  have work := Finset.sum_le_sum (s := U) (fun k _ => bound k)
  rw [sum_add_distrib] at work
  have count : (∑ k ∈ U, if t.actual.owner i=some k then 1 else 0) ≤ 1 := by
    cases old : t.actual.owner i with
    | none => simp
    | some k => by_cases hit : k ∈ U <;> simp [hit]
  unfold bad; omega

def surcharge (hp : VerticalHeap H D) (m : Extents) (s : State H) (i : ℕ) (dest : Option Placement) : ℕ :=
  match dest,s.links.actual.owner i with
  | some z,some u => if fits (m u) z.lo z.hi then 0 else hp.factor*(D (s.heaps u).epoch.history+1)
  | _,_ => 0

theorem adjust_work (hp : VerticalHeap H D) (point : ℕ → Point) (m : Extents) (s : State H) (vs : Valid hp point s)
    (disj : Distinct point s) (i : ℕ) (dest : Option Placement) (U : Finset ℕ) (cap : ℕ)
    (inOld : ∀ u, s.links.actual.owner i=some u → u ∈ U) (inDest : ∀ z, dest=some z → z.node ∈ U)
    (bound : ∀ u ∈ U, (s.heaps u).epoch.live+1 ≤ cap) :
    let z := adjust hp point m s i dest
    z.time+credit hp U z.ret ≤ credit hp U s+3*rate hp cap+surcharge hp m s i dest := by
  cases dest with
  | none => change 1+credit hp U s ≤ credit hp U s+3*rate hp cap+0; unfold rate; omega
  | some z =>
    cases atU : s.links.actual.owner i with
    | none =>
      have chosen := inDest z rfl
      have ⟨_,_,_,_,work⟩ := place_ok hp point s vs i atU (some z.node)
      have price := work U (fun k eq => (Option.some.inj eq) ▸ chosen) cap (fun k eq => (Option.some.inj eq) ▸ bound _ chosen)
      simp only [adjust,atU,surcharge] at *
      unfold rate; omega
    | some u =>
      by_cases fit : fits (m u) z.lo z.hi
      · simp [adjust,atU,fit,surcharge,rate]; omega
      · let mid := (erase hp point s i).ret
        have ⟨valid,_,_,owners,eraseCost⟩ := erase_ok hp point s vs disj i
        have charge := eraseCost U inOld
        have fresh : mid.links.actual.owner i=none := by rw [show mid.links.actual.owner=_ from owners,Function.update_self]
        have subset (k) : contents mid k ⊆ contents s k := by
          intro p mem; obtain ⟨j,here,eq⟩ := (valid.2.2 _ _).mp mem
          rw [owners] at here; by_cases old : j=i
          · subst j; simp at here
          · rw [Function.update_of_ne old] at here; exact (vs.2.2 _ _).mpr ⟨j,here,eq⟩
        have smaller (k) : (mid.heaps k).epoch.live ≤ (s.heaps k).epoch.live :=
          (valid.2.1 k).2.1 ▸ (vs.2.1 k).2.1 ▸ card_le_card (subset k)
        have ⟨_,_,_,_,work⟩ := place_ok hp point mid valid i fresh (some z.node)
        have chosen := inDest z rfl
        have push := work U (fun k eq => (Option.some.inj eq) ▸ chosen) cap
          (fun k eq => (Nat.add_le_add_right (smaller k) 1).trans (bound k ((Option.some.inj eq) ▸ chosen)))
        have log := Rebuild.logBudget_mono (Nat.le_trans (Nat.le_succ _) (bound u (inOld u atU)))
        have price := Nat.mul_le_mul_left (6*hp.factor+32) log
        simp only [atU,Option.elim_some] at charge
        change (erase hp point s i).time+credit hp U mid ≤ _ at charge
        simp only [adjust,atU,fit,ite_false,surcharge]
        change _+(place hp point mid i (some z.node)).time+5+credit hp U (place hp point mid i (some z.node)).ret ≤ _
        unfold rate; nlinarith

theorem revise_work (hp : VerticalHeap H D) (point : ℕ → Point) (m : Extents) (s : State H) (vs : Valid hp point s)
    (disj : Distinct point s) (i : ℕ) (unique : ∀ j, s.links.actual.owner j≠none → point j=point i → j=i)
    (dest : Option Placement) (U : Finset ℕ) (cap : ℕ)
    (inOld : ∀ u, s.links.actual.owner i=some u → u ∈ U) (inDest : ∀ z, dest=some z → z.node ∈ U)
    (bound : ∀ u ∈ U, (s.heaps u).epoch.live+1 ≤ cap) :
    let z := revise hp point m s i dest
    z.time+bank hp cap U z.ret ≤ bank hp cap U s+5*rate hp cap+47+surcharge hp m s i dest := by
  let out := (revise hp point m s i dest).ret
  let a := adjust hp point m s i dest
  have ⟨valid,_,canon,actual⟩ := revise_ok hp point m s vs disj i unique dest
  have change := extra_step vs.1 valid.1 i (fun j ne => by rw [actual,Function.update_of_ne ne]) (fun j ne => by rw [canon,Function.update_of_ne ne]) U
  have scale := Nat.mul_le_mul_left (2*rate hp cap) change
  have ⟨v,_,_⟩ := adjust_ok hp point m s vs disj i dest
  have ⟨_,_,_,same,time⟩ := editHome_ok hp point a.ret v i (dest.map Placement.node)
  have creditEq : credit hp U out=credit hp U a.ret := by unfold credit; rw [show out.heaps=a.ret.heaps from same]
  have price := adjust_work hp point m s vs disj i dest U cap inOld inDest bound
  change a.time+credit hp U a.ret ≤ _ at price
  change 2*rate hp cap*bad U out.links ≤ _ at scale
  change a.time+(editHome a.ret _ _).time+2+(credit hp U out+2*rate hp cap*bad U out.links) ≤ _
  rw [creditEq]; unfold bank; nlinarith

end DCH.IntervalTree.BucketMemory
