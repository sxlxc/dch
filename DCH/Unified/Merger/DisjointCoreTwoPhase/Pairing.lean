module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.SelectionBill
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

variable {side : Bool}

open Phase
namespace Fusion

/-- Each archived joined wrapper supplies both operands. Its endpoints
are retained. A reverse equality descriptor contributes no selection. -/
theorem packed_names {js : List Job} {xs : List SiteData}
    (rep : xs.Forall₂ Represents js)
    (ends : ∀ j ∈ js, j.revLo.kind = .equality ∧ j.revHi.kind = .equality) :
    names js ⊆ origins xs := by
  induction rep with
  | nil => exact Finset.Subset.refl _
  | @cons x j xs js same _ ih =>
    obtain ⟨l,r⟩ := ends j List.mem_cons_self
    have a : marks j.revLo = ∅ := by simp [marks,l]
    have b : marks j.revHi = ∅ := by simp [marks,r]
    have sub := ih fun y m => ends y (.tail _ m)
    rw [names,same.1,same.2.1,a,b,Finset.union_empty,Finset.union_empty,origins]
    exact Finset.union_subset_union (Finset.Subset.refl _) sub

end Fusion

open GuardWindowBridge Schedule
namespace Engine

variable {s t : State} {xs zs : List SiteData} {one two : Limits} {I J : Inputs}
  {K G : Finset Point} {L : List Point} {work m : ℕ} {js : List Fusion.Job}
  {a b : Phase.Queue} {raw : List Event}

theorem Trace.units_eq (trace : Trace side s t xs one two I J K G L work js a b zs m raw) :
    units xs js a b m raw.length =
      1 + zs.length + b.done.length + volume js + a.tested + b.tested + m + raw.length := by
  obtain ⟨_,_,_,_,ys,_,_,_,_,_,_,_,_,_,_,_,_,first,_,joined,last,_⟩ := trace.stages
  have front := first.settled.2
  have back := last.settled.2
  have lens := joined.cells.length
  have count := trace.packed.length_eq
  rw [List.length_reverse] at count back
  unfold units
  omega

end Engine
end DCH.Unified.Merger.DisjointCoreTwoPhase
