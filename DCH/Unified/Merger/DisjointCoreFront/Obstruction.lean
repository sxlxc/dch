module
public import DCH.Unified.Merger.DisjointCoreFront.Edit
public import DCH.Unified.Merger.DisjointCoreFront.Rewire
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open TaggedBridgeSearch PointerBridgeSearch
open MergerReplace.Search (atAddr model)
open TieBookWrapper (Split sepKeys)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp Filter

variable {d : Directory} {x : Data} {b : Bool} {r k : ℕ} {h : Heap}
  {I : Inputs} {H : Finset Point} {u : Point → ℕ} {p : Point}

theorem rewire_logical (l : Logical x I H u) (j : Links)
    (owned : (rewire x b j).Bypasses) : Logical (rewire x b j) I H u := by
  refine ⟨l.legal,l.sources,l.names,l.publicOrder,l.cuts,l.capacity,owned,⟨l.index.span,l.index.targets⟩,l.oriented,?_⟩
  filter_upwards [l.cert] with t c
  refine ⟨?_,c.hull,c.bridges,c.incidence,c.sources⟩
  intro side
  have a := c.directions side
  exact ⟨a.source,a.valid,a.active,a.apart,a.owners,a.cutPool,a.strictLocal,a.brackets,a.polarity,a.crossings,a.archive,a.spaced⟩

theorem rewire_rep (g : Graph x r h) (l : Logical x I H u) (base : Bases d I x h)
    (cost : k = charge I x) {j : Links} (layout : Layout (addr x b) (path x b) j)
    (owned : (rewire x b j).Bypasses) :
    ∃ z : Heap, z.keys = h.keys ∧ DraftRep d r I H u k z ∧ Graph (rewire x b j) r z ∧
      ∀ i ∉ nodes x b, z.lookup i = h.lookup i := by
  obtain ⟨z,keys,graph,same⟩ := rewire_graph g layout
  exact ⟨z,keys,⟨_,graph,rewire_logical l j owned,
    ⟨by rw [keys];exact base.outside,base.inj,base.realBase⟩,cost⟩,graph,same⟩

/-- Clearing any subset of bypasses preserves ownership of the rest. -/
theorem clear_owned (l : Logical x I H u) {j : Links}
    (sub : ∀ i d k, j i d = some k → x.jump b i d = some k) :
    (rewire x b j).Bypasses := by
  intro a i d k e
  change Function.update x.jump b j a i d = some k at e
  by_cases same : a = b
  · subst a
    rw [Function.update_self] at e
    exact l.bypasses _ _ _ _ (sub _ _ _ e)
  rw [Function.update_of_ne same] at e
  exact l.bypasses _ _ _ _ e

end DCH.Unified.Merger.DisjointCoreFront
