module

public import DCH.IntervalTree.BucketMemory
import Mathlib.Tactic

/-! Destroy and repopulate one secondary. The cost is proportional to
its physical population times a secondary insertion budget. No call to
the supplied secondary's deletion routine is made during this cleanup. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory
open Cslib.Algorithms.Lean Parametric Incidence Finset
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

def replenish (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H) : List ℕ → TimeM ℕ (State H)
  | [] => ⟨s,1⟩
  | i::xs =>
    let first := place hp point s i (s.links.canonical.owner i)
    let rest := replenish hp point first.ret xs
    ⟨rest.ret,first.time+rest.time+2⟩

theorem replenish_ok (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H) (vs : Valid hp point s)
    (xs : List ℕ) (uniq : xs.Nodup) (fresh : ∀ i ∈ xs, s.links.actual.owner i=none) :
    let out := replenish hp point s xs
    Valid hp point out.ret ∧ out.ret.links.canonical=s.links.canonical ∧
      (∀ i, out.ret.links.actual.owner i = if i ∈ xs then s.links.canonical.owner i else s.links.actual.owner i) ∧
      (∀ u, contents s u ⊆ contents out.ret u) := by
  induction xs generalizing s with
  | nil => exact ⟨vs,rfl,by simp [replenish],fun _ => Subset.rfl⟩
  | cons i xs ih =>
    obtain ⟨outside,nd⟩ := List.nodup_cons.mp uniq
    let a := (place hp point s i (s.links.canonical.owner i)).ret
    have ⟨first,home,owner,change,_⟩ := place_ok hp point s vs i (fresh i List.mem_cons_self) (s.links.canonical.owner i)
    have unborn (j) (hj : j ∈ xs) : a.links.actual.owner j=none := by
      rw [show a.links.actual.owner = _ from owner,Function.update_of_ne (fun (e : j=i) => outside (e ▸ hj))]
      exact fresh j (List.mem_cons_of_mem _ hj)
    obtain ⟨final,same,spec,more⟩ := ih a first nd unborn
    have growing (u) : contents s u ⊆ contents a u := by rw [show contents a u = _ from change u]; exact Finset.subset_union_right
    refine ⟨final,same.trans home,?_,fun u => (growing u).trans (more u)⟩
    intro j; change (replenish hp point a xs).ret.links.actual.owner j = _
    rw [spec,show a.links.canonical=_ from home,show a.links.actual.owner=_ from owner]
    by_cases eq : j=i <;> by_cases member : j ∈ xs <;> simp [eq,member]

theorem replenish_cost (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H) (vs : Valid hp point s)
    (xs : List ℕ) (uniq : xs.Nodup) (fresh : ∀ i ∈ xs, s.links.actual.owner i=none) (U : Finset ℕ)
    (dest : ∀ i ∈ xs, ∀ u, s.links.canonical.owner i=some u → u ∈ U) (cap : ℕ)
    (capacity : ∀ u ∈ U, (contents (replenish hp point s xs).ret u).card+1 ≤ cap) :
    let out := replenish hp point s xs
    out.time + credit hp U out.ret ≤ credit hp U s+xs.length*((6*hp.factor+29)*logBudget cap+50)+1 := by
  induction xs generalizing s with
  | nil => simp [replenish,Nat.add_comm]
  | cons i xs ih =>
    let z := place hp point s i (s.links.canonical.owner i)
    have ⟨outside,nd⟩ := List.nodup_cons.mp uniq
    have ⟨first,home,owner,_,step⟩ := place_ok hp point s vs i (fresh _ List.mem_cons_self) (s.links.canonical.owner i)
    have ⟨_,_,_,more⟩ := replenish_ok hp point s vs (i::xs) uniq fresh
    have room (u) (hu : s.links.canonical.owner i=some u) : (s.heaps u).epoch.live+1 ≤ cap := by
      have sub := Finset.card_le_card (more u)
      have eq : (contents s u).card=(s.heaps u).epoch.live := (vs.2.1 u).2.1
      rw [←eq]; exact (Nat.add_le_add_right sub 1).trans (capacity _ (dest _ List.mem_cons_self _ hu))
    have pc := step U (dest _ List.mem_cons_self) cap room
    have tail := ih z.ret first nd (fun j hj => by
      rw [show z.ret.links.actual.owner = _ from owner,Function.update_of_ne (fun (e : j=i) => outside (e ▸ hj))]
      exact fresh j (List.mem_cons_of_mem _ hj)) (fun j hj u hu =>
        dest j (List.mem_cons_of_mem _ hj) u ((congrArg (fun f : Fields => f.owner j) home).symm.trans hu)) capacity
    change z.time+(replenish hp point z.ret xs).time+2+credit hp U (replenish hp point z.ret xs).ret ≤ _
    change z.time+credit hp U z.ret ≤ _ at pc
    rw [List.length_cons,Nat.add_one_mul xs.length]; omega

def clean (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H) (u : ℕ) : TimeM ℕ (State H) :=
  let old := clear hp s u
  let out := replenish hp point old.ret.1 old.ret.2
  ⟨out.ret,old.time+out.time+1⟩

/-- This is the exact actual-owner map after a split cleanup, including
discarded superfluous lines and lines reinstalled at the source itself. -/
theorem clean_ok (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H) (vs : Valid hp point s) (u : ℕ) :
    let out := clean hp point s u
    Valid hp point out.ret ∧ out.ret.links.canonical=s.links.canonical ∧
      (∀ i, out.ret.links.actual.owner i = if s.links.actual.owner i=some u then s.links.canonical.owner i else s.links.actual.owner i) ∧
      ∀ U cap, (∀ i, s.links.actual.owner i=some u → ∀ k, s.links.canonical.owner i=some k → k ∈ U) →
        (∀ k ∈ U, (contents out.ret k).card+1 ≤ cap) →
        out.time+credit hp U out.ret ≤ credit hp U s + (s.links.actual.count u+1)*
          ((6*hp.factor+29)*logBudget cap+2*hp.factor+104) := by
  let z := clear hp s u
  obtain ⟨first,homes,nd,len,member,removed,creditBound,price⟩ := clear_ok hp point s vs u
  have free (i) (hi : i ∈ z.ret.2) : z.ret.1.links.actual.owner i=none := by
    rw [show z.ret.1.links.actual.owner i = _ from removed i,ite_eq_left ((member i).mp hi)]
  obtain ⟨v,c,own,_⟩ := replenish_ok hp point z.ret.1 first z.ret.2 nd free
  refine ⟨v,c.trans homes,?_,?_⟩
  · intro i
    change (replenish hp point z.ret.1 z.ret.2).ret.links.actual.owner i = _
    rw [own,show z.ret.1.links.canonical = _ from homes,show z.ret.1.links.actual.owner i = _ from removed i]
    by_cases prev : s.links.actual.owner i=some u <;> simp [show i ∈ z.ret.2 ↔ _ from member i,prev]
  · intro U cap dest bound
    have billed := replenish_cost hp point z.ret.1 first z.ret.2 nd free U (fun i hi k hk =>
      dest i ((member i).mp hi) k ((congrArg (fun f : Fields => f.owner i) homes).symm.trans hk)) cap bound
    have start := creditBound U
    change z.time ≤ _ at price; change credit hp U z.ret.1 ≤ credit hp U s at start
    change z.ret.2.length = _ at len
    change z.time+(replenish hp point z.ret.1 z.ret.2).time+1+credit hp U (replenish hp point z.ret.1 z.ret.2).ret ≤ _
    change z.time ≤ (2*hp.factor+51)*(z.ret.2.length+1) at price
    rw [len] at price billed
    nlinarith

end DCH.IntervalTree.BucketMemory
