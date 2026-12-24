module
public import DCH.Unified.Merger.DisjointCoreWindow.CenterOutput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open Scrubbing

variable {x : Data} {t : Store R_win 10} {τ : Params} {b d : Bool} {A B : Inputs}
  {gone : Finset Cut} {p : Point} {ys : List Point} {vs : List Loc} {k : Shortcut}

theorem retained_mem {c : Cut} :
    c ∈ retainedCuts x b gone d ↔ c ∈ x.cuts d ∧ (d = b → c ∉ gone) := by
  by_cases eq : d = b <;> simp [retainedCuts,eq]

theorem ticket_other (step : PosState.TicketStep A b p ys B) (ne : d ≠ b) :
    B.side d = A.side d := by
  rw [← step.result]
  cases d <;> cases b <;> first | rfl | contradiction

theorem ticket_shrink (step : PosState.TicketStep A b p ys B) (d : Bool) :
    upperClosure (B.side d).toFinset ⊆ upperClosure (A.side d).toFinset := by
  by_cases eq : d = b
  · rw [eq,← step.result];exact step.edit.shrinking
  rw [ticket_other step eq]

theorem family_iff (step : PosState.TicketStep A b p ys B) (dir : Direction τ A x d)
    (eq : gone = expired x τ b (B.side b).toFinset) :
    k ∈ (exteriorData x t b vs gone).family τ d ↔
      k ∈ x.family τ d ∧ k.effective (B.side d).toFinset := by
  simp only [Data.family,exteriorData,List.mem_toFinset,List.mem_filterMap,List.mem_map]
  constructor
  · rintro ⟨_,⟨c,mc,rfl⟩,ev⟩
    obtain ⟨mem,live⟩ := retained_mem.mp mc
    change c.symbolic.evalOption τ = some k at ev
    refine ⟨⟨c,mem,ev⟩,?_⟩
    by_cases same : d = b
    · subst d
      by_contra off
      apply live rfl
      rw [eq]
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr mem,k,ev,off⟩
    rw [ticket_other step same]
    exact (dir.active k (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨c,mem,ev⟩))).1
  rintro ⟨⟨c,mc,ev⟩,act⟩
  refine ⟨scrubCut t c,⟨c,retained_mem.mpr ⟨mc,?_⟩,rfl⟩,ev⟩
  rintro rfl hit
  rw [eq] at hit
  obtain ⟨_,l,e,off⟩ := Finset.mem_filter.mp hit
  obtain rfl := Option.some.inj (ev.symm.trans e)
  exact off act

structure Geometry (τ : Params) (A B : Inputs) (x y : Data) (d : Bool) : Prop where
  valid : ∀ c ∈ y.cuts d, (c.left.eval τ).1 < (c.right.eval τ).1
  exactFamily : ∀ k, k ∈ y.family τ d ↔ k ∈ x.family τ d ∧ k.effective (B.side d).toFinset
  active : ∀ k ∈ y.family τ d, k.effective (B.side d).toFinset ∧
    k.Local (upperClosure (B.side (!d)).toFinset) (upperClosure (B.side d).toFinset)
  apart : (↑(y.family τ d) : Set Shortcut).PairwiseDisjoint
    (fun k => k.extent (upperClosure (B.side d).toFinset))
  owners : ∀ v ∈ x.lane d, ∀ c ∈ y.cuts d, v.shortcut = some c.addr ↔
    ∃ k, c.symbolic.evalOption τ = some k ∧ k.height (v.eval τ).1 < (v.eval τ).2
  region : clippedRegion (upperClosure (B.side d).toFinset) (y.family τ d) =
    clippedRegion (upperClosure (B.side d).toFinset) (x.family τ d)
  shrink : upperClosure (B.side d).toFinset ⊆ upperClosure (A.side d).toFinset

theorem geometry (step : PosState.TicketStep A b p ys B) (dir : Direction τ A x d)
    (eq : gone = expired x τ b (B.side b).toFinset) (t : Store R_win 10) (vs : List Loc) :
    Geometry τ A B x (exteriorData x t b vs gone) d := by
  have family := fun k => family_iff (k:=k) (vs:=vs) (t:=t) step dir eq
  refine ⟨?_,family,?_,?_,?_,SpliceView.clearance_after family,ticket_shrink step d⟩
  · intro c mc
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mc
    exact dir.valid u (retained_mem.mp mu).1
  · intro l m
    obtain ⟨before,act⟩ := (family l).mp m
    exact ⟨act,(dir.active l before).2.shrink (ticket_shrink step _) (ticket_shrink step _)⟩
  · intro l ml k mk ne
    exact (dir.apart ((family l).mp ml).1 ((family k).mp mk).1 ne).mono
      (fun _ mem => ticket_shrink step d mem) (fun _ mem => ticket_shrink step d mem)
  intro v mv c mc
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mc
  exact dir.owners v mv u (retained_mem.mp mu).1

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
