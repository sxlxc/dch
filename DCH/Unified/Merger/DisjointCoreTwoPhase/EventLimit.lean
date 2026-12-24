module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Events
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EventStream
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open GuardWindowBridge Schedule PerturbCmp Filter
namespace Emit

theorem stream_bound {I J : Inputs} {K G : Finset Point} {p : Point} {side lower : Bool}
    {L : List Point} (edit : PerturbedEdit I K side p L J G lower) :
    ∀ᶠ t in levels, ∀ (l r : ℝ) (xs : List Event) (label : Event → Point)
      (changed : List Point), changed.length ≤ 6 →
      (xs.map label).Pairwise (fun a b => a.1 < b.1) →
      (∀ x ∈ xs, label x ∈ changed ∨
        label x ∈ (painted t J G).equalities \ (painted t I K).equalities ∧
          (label x).1 ∈ Set.Icc l r) →
      xs.length ≤ 2*L.length+12 := by
  filter_upwards [painted_events edit] with t ok
  intro l r xs label changed cap order mem
  obtain ⟨fresh,spec,_,bound⟩ := ok l r
  have nd : (xs.map label).Nodup := order.imp fun lt eq => lt.ne (congrArg Prod.fst eq)
  have sub : xs.map label ⊆ (fresh ++ changed).dedup := by
    intro a m
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
    rw [List.mem_dedup,List.mem_append,spec.2.2]
    exact (mem x h).symm
  simpa using (List.Nodup.length_le_of_subset nd sub).trans (bound changed cap)

end Emit

end DCH.Unified.Merger.DisjointCoreTwoPhase
