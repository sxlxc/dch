module

public import DCH.Unified.Merger.GuardWindowBridge.Wire
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Billing
open SymbolicCreate MergerCharges

/-- A compressed window may reference old site boundaries, fresh patch
columns and the event separators. Each list has its own uniqueness test. -/
structure Columns where
  old : List SymX
  patch : List TaggedPoint
  events : List SymX

def Columns.localSet (c : Columns) := (c.old ++ c.patch.map SymX.point).toFinset
def Columns.all (c : Columns) := c.localSet ∪ c.events.toFinset

structure Indexed (c : Columns) (x : Views.Input) (spent : Rows 10) : Prop where
  once : (x.guards.map SymCutGuard.lo).Nodup
  owned : (x.guards.map SymCutGuard.lo).toFinset ⊆ c.localSet
  retired : ∃ cut descriptor : SymX → ℕ,
    spent.keys ⊆ c.localSet.image cut ∪ c.localSet.image descriptor
  left : (x.bands.map Gaps.Band.lo).Nodup
  bands : (x.bands.map Gaps.Band.lo).toFinset ⊆ c.all
  selected : ((x.bands.flatMap Gaps.Band.exits).map Prod.fst).Nodup
  exits : ((x.bands.flatMap Gaps.Band.exits).map Prod.fst).toFinset ⊆ c.all
  marked : (x.markers.points.map SymX.point).Nodup
  markers : (x.markers.points.map SymX.point).toFinset ⊆ c.all
  chain : (x.vertices.points.map SymX.point).Nodup
  vertices : (x.vertices.points.map SymX.point).toFinset ⊆ c.all

structure Fits (c : Columns) (n : ℕ) : Prop where
  old : c.old.length ≤ 24
  patch : c.patch.length ≤ n+2
  events : c.events.length ≤ 2*n+12

variable {c : Columns} {n : ℕ} {x : Views.Input} {spent : Rows 10}

theorem Indexed.sizes (a : Indexed c x spent) (fit : Fits c n) :
    x.guards.length ≤ n+26 ∧ spent.keys.card ≤ 2*(n+26) ∧ x.window.size ≤ 216*(1+n) := by
  have localSize : c.localSet.card ≤ n+26 := by
    apply (List.toFinset_card_le _).trans
    rw [List.length_append,List.length_map]
    have := fit.old
    have := fit.patch
    omega
  have cols : c.all.card ≤ 3*n+38 := (Finset.card_union_le ..).trans
    ((Nat.add_le_add localSize ((List.toFinset_card_le _).trans fit.events)).trans (by omega))
  have bound {α : Type} {xs : List α} {f : α → SymX} {s : Finset SymX}
      (nd : (xs.map f).Nodup) (sub : (xs.map f).toFinset ⊆ s) : xs.length ≤ s.card := by
    simpa only [List.toFinset_card_of_nodup nd,List.length_map] using Finset.card_le_card sub
  have guards := (bound a.once a.owned).trans localSize
  refine ⟨guards,?_,?_⟩
  · obtain ⟨_,_,sub⟩ := a.retired
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
      ((Nat.add_le_add (Finset.card_image_le.trans localSize)
        (Finset.card_image_le.trans localSize)).trans (by omega)))
  have := (bound a.left a.bands).trans cols
  have := (bound a.selected a.exits).trans cols
  have := (bound a.marked a.markers).trans cols
  have := (bound a.chain a.vertices).trans cols
  simp only [Views.Input.window,Renew.Window.size,gap_size]
  omega

theorem Indexed.tapes (a : Indexed c x spent) (fit : Fits c n)
    (u : MergerCharges.Publication) {N : ℕ} (le : 1+n ≤ N) : Tapes x.window u N 38 := by
  have big : c.all.card ≤ 38*N := by
    have := List.toFinset_card_le (c.old ++ c.patch.map SymX.point)
    rw [List.length_append,List.length_map] at this
    have small : c.localSet.card ≤ c.old.length+c.patch.length := this
    have := fit.patch
    have := fit.old
    have := fit.events
    exact (Finset.card_union_le ..).trans
      ((Nat.add_le_add small (List.toFinset_card_le _)).trans (by omega))
  have bound {α : Type} {xs : List α} {f : α → SymX}
      (nd : (xs.map f).Nodup) (sub : (xs.map f).toFinset ⊆ c.all) : xs.length ≤ 38*N := by
    simpa only [List.toFinset_card_of_nodup nd,List.length_map] using (Finset.card_le_card sub).trans big
  have := (a.sizes fit).1
  have := bound a.left a.bands
  have := bound a.selected a.exits
  have := bound a.marked a.markers
  have := bound a.chain a.vertices
  refine ⟨?_,?_,?_,x.bands,rfl,?_,?_⟩ <;> (try simp only [Views.Input.window]) <;> omega

end Billing

end DCH.Unified.Merger.GuardWindowBridge
