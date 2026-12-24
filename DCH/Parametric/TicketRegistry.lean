module

public import DCH.Parametric.TicketTransaction
import Mathlib.Tactic

/-! Decoder reads use only registered resident handles, independently
of the geometry and the chosen secondary heap implementation. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory
open Parametric Cslib.Algorithms.Lean
open scoped Classical
variable {H : Type} {D : ℕ→ℕ} {K : Set ℕ} {point next : ℕ→Point}

structure Allocated (K : Set ℕ) (s : Registry.State) : Prop where
  valid : s.Valid
  scoped_ : ∀ i u,s.actual.owner i=some u → i∈K

theorem Allocated.empty (K : Set ℕ) : Allocated K Registry.empty := ⟨Registry.empty_valid,by intro i u h;contradiction⟩

theorem Allocated.home {s : Registry.State} (ok : Allocated K s) (i : ℕ) (d : Option ℕ) :
    Allocated K (Registry.edit .canonical s i d).ret := by
  obtain ⟨v,_,_,same⟩ := Registry.edit_ok .canonical s ok.valid i d
  exact ⟨v,fun k u m => ok.scoped_ k u (by rwa [same] at m)⟩

theorem Allocated.touch {s : Registry.State} (ok : Allocated K s) (i : ℕ) (hit : i∈K) (d : Option ℕ) :
    Allocated K (Registry.edit .actual s i d).ret := by
  obtain ⟨v,_,same,_⟩ := Registry.edit_ok .actual s ok.valid i d
  refine ⟨v,?_⟩
  intro k u m;by_cases e : k=i
  · exact e ▸ hit
  · exact ok.scoped_ k u (by rwa [same,Function.update_of_ne e] at m)

theorem Allocated.place (hp : VerticalHeap H D) (point : ℕ→Point) {s : State H} (ok : Allocated K s.links)
    (i : ℕ) (hit : i∈K) (d : Option ℕ) : Allocated K (place hp point s i d).ret.links := by
  cases d with | none => exact ok | some u => exact ok.touch i hit (some u)

theorem Allocated.remove (hp : VerticalHeap H D) (point : ℕ→Point) {s : State H} (ok : Allocated K s.links)
    (i : ℕ) (hit : i∈K) : Allocated K (erase hp point s i).ret.links := by
  unfold erase;split
  · exact ok
  · exact ok.touch i hit none

theorem Allocated.refill (hp : VerticalHeap H D) (point : ℕ→Point) {s : State H} (ok : Allocated K s.links)
    (xs : List ℕ) (scope_ : ∀ i∈xs,i∈K) : Allocated K (replenish hp point s xs).ret.links := by
  induction xs generalizing s with
  | nil => exact ok
  | cons i xs ih =>
    exact ih (ok.place hp point i (scope_ _ List.mem_cons_self) _) (fun a m => scope_ a (List.mem_cons_of_mem _ m))

theorem Allocated.clearing (hp : VerticalHeap H D) {s : State H} (ok : Allocated K s.links) (u : ℕ) :
    Allocated K (clear hp s u).ret.1.links ∧ ∀ i∈(clear hp s u).ret.2,i∈K := by
  let xs := (Incidence.enumerate s.links.actual u).ret
  obtain ⟨valid,_,owners,_⟩ := removeLinks_ok s.links ok.valid xs
  have loc := (Registry.counts ok.valid u).2.2.1
  refine ⟨⟨valid,?_⟩,fun i m => ok.scoped_ _ _ ((loc _).mp m)⟩
  intro i v m
  change (removeLinks s.links xs).ret.actual.owner i=some v at m
  rw [owners] at m;split at m
  · contradiction
  · exact ok.scoped_ _ _ m

theorem Allocated.cleaning (hp : VerticalHeap H D) {s : State H} (ok : Allocated K s.links) (u : ℕ)
    (agree : ∀ i∈K,point i=next i) : clean hp point s u=clean hp next s u ∧ Allocated K (clean hp point s u).ret.links := by
  obtain ⟨first,inside⟩ := ok.clearing hp u
  have same := replenish_congr hp (clear hp s u).ret.1 (clear hp s u).ret.2 (fun i m => agree i (inside i m))
  exact ⟨by simp only [clean,same],first.refill hp point _ inside⟩

theorem Allocated.tidying (hp : VerticalHeap H D) {s : State H} (ok : Allocated K s.links) (d : Option ℕ)
    (agree : ∀ i∈K,point i=next i) : tidy hp point s d=tidy hp next s d ∧ Allocated K (tidy hp point s d).ret.links := by
  cases d with
  | none => exact ⟨rfl,ok⟩
  | some u =>
    have ⟨eq,scope_⟩ := ok.cleaning hp u agree
    change repair hp point s u=repair hp next s u ∧ Allocated K (repair hp point s u).ret.links
    by_cases dirty : s.links.dirty u
    · simp only [repair,dirty,ite_true];exact ⟨by rw [eq],scope_⟩
    · simp only [repair,dirty,ite_false];exact ⟨trivial,ok⟩

end DCH.IntervalTree.BucketMemory
