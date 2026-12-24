module
public import DCH.Unified.Merger.DisjointCoreFront.Edit
public import DCH.Merger.PublicEqualityDamage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open PerturbCmp Filter

def EventList (A B : Inputs) (l r : ℝ) (xs : List Point) :=
  xs.Pairwise (fun p q => p.1 ≤ q.1) ∧ xs.Nodup ∧
    ∀ v, v ∈ xs ↔ v ∈ B.equalities \ A.equalities ∧ v.1 ∈ Set.Icc l r

variable {I J : Inputs} {K G : Finset Point} {p : Point} {side lower : Bool} {L : List Point}

private theorem ordered (s : Finset Point) :
    ∃ xs : List Point, xs.Pairwise (fun p q => p.1 ≤ q.1) ∧ xs.Nodup ∧
      (∀ p, p ∈ xs ↔ p ∈ s) ∧ xs.length = s.card := by
  let cmp := fun (p q : Point) => decide (p.1 ≤ q.1)
  have perm := List.mergeSort_perm s.toList cmp
  refine ⟨_,?_,perm.nodup_iff.mpr (Finset.nodup_toList _),
    fun _ => perm.mem_iff.trans Finset.mem_toList,perm.length_eq.trans (Finset.length_toList _)⟩
  simpa [cmp] using List.pairwise_mergeSort (le := cmp)
    (by simp [cmp]; exact fun _ _ _ => le_trans)
    (by simpa [cmp] using fun (a b : Point) => le_total a.1 b.1) s.toList

theorem event_bound (edit : PosState.TicketStep I side p L J) (l r : ℝ) :
    ∃ xs, EventList I J l r xs ∧ xs.length ≤ 2*L.length+6 := by
  obtain ⟨valid,rep,rfl,gp,gp',dis,dis'⟩ := edit
  obtain ⟨_,born,_,eq,_,cap⟩ := rep.equality_damage valid gp gp' dis dis'
  obtain ⟨xs,sorted,nd,mem,len⟩ := ordered (born.filter fun v => v.1 ∈ Set.Icc l r)
  refine ⟨xs,⟨sorted,nd,fun v => ?_⟩,len.le.trans ((Finset.card_filter_le ..).trans cap)⟩
  rw [mem,Finset.mem_filter,← eq,Finset.mem_coe]

/-- The geometric target is specified for every slab of the painted edit.
Six further slots suffice for reissuing changed bridge contacts. -/
theorem painted_events (edit : PerturbedEdit I K side p L J G lower) :
    ∀ᶠ t in levels, ∀ l r, ∃ xs, EventList (painted t I K) (painted t J G) l r xs ∧
      xs.length ≤ 2*L.length+6 ∧
      ∀ changed : List Point, changed.length ≤ 6 →
        (xs ++ changed).dedup.length ≤ 2*L.length+12 := by
  filter_upwards [edit.geometry] with t geometry
  obtain ⟨step,_,len,_⟩ := geometry
  intro l r
  obtain ⟨xs,spec,bound⟩ := event_bound step l r
  rw [len] at bound
  refine ⟨xs,spec,bound,fun ys cap => ?_⟩
  have le := (List.dedup_sublist (xs ++ ys)).length_le
  rw [List.length_append] at le
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase
