module

public import DCH.Unified.Merger.MergerReplace.Forest
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical


open Overlay Seeding PerturbBridge

/-- Project the two tagged selections onto the underlying input points.
An origin is counted only if it persists at sufficiently fine perturbations. -/
def selectedOrigins (I : Inputs) : Finset Point :=
  I.points.filter fun q => ∃ side, q ∈ I.side side ∧ ∀ᶠ t in levels,
    let J := evaluated t I
    ∃ b, (initialReal (J.side side) (J.side (!side))).1 = some b ∧
      (TaggedPoint.mk q (Seed.label side)).eval t ∈ b.selections.map Selected.origin

theorem selectedOrigins_sub (I : Inputs) : selectedOrigins I ⊆ I.points :=
  Finset.filter_subset _ _

theorem selectedOrigins_certificates {I : Inputs} {q : Point}
    (sel : q ∈ selectedOrigins I) :
    ∃ side, q ∈ I.side side ∧ ∀ᶠ t in levels,
      let J := evaluated t I
      ∀ {chain} (b : Directional (J.side side) (J.side (!side)) chain), b.Runs →
        ∃ c ∈ b.certs, c.origin = (TaggedPoint.mk q (Seed.label side)).eval t := by
  obtain ⟨side,m,event⟩ := (Finset.mem_filter.mp sel).2
  refine ⟨side,m,?_⟩
  filter_upwards [event] with t h
  intro J chain b run
  obtain ⟨batch,eq,hit⟩ := h
  obtain rfl := Option.some.inj (eq.symm.trans run.start)
  rw [← run.labels,List.map_map] at hit
  exact List.mem_map.mp hit

end DCH.Unified.Merger.MergerReplace
