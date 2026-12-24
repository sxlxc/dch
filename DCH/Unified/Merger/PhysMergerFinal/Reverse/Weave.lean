module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Program
public import DCH.Unified.Merger.TwoPhaseEngine.EnginePublish
import all DCH.Unified.Merger.TwoPhaseEngine.StackWeave
import all DCH.Unified.Merger.TwoPhaseEngine.StackOrder
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine ArchiveWindow
open DCH.Unified.JoinDelete Cleanup

open Launch (oldInner edited family)
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h₀ f₀ : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h₀ f₀ src out} {τ : Params}
  {tab : CandidateTable (edited w τ)} {h g f base : Heap} {v m : Word} {es : List Entry}


open Second Refine MergerCharges
open Second.Direction (Keeps bit)

variable {s t : State} {ys zs : List SiteData} {raw : List (BandAt w τ)}
  {k : ℕ}

theorem Swept.woven (sw : Swept w τ base raw tab s t k) (rep : Repaired raw) :
    ∃ op : Opposite (K:=RevFamily w τ) tab (interiorBands raw), ∃ fresh,
      Woven τ (roof w τ) op sw.zs.reverse sw.edit fresh ∧ Follows (Publish.order t) fresh := by
  obtain ⟨left,right⟩ := sw.stack.models
  rw [List.reverse_reverse] at left
  simp only [List.reverse_reverse] at right
  obtain ⟨pieces,groups,cols,flat,aligned⟩ := sw.segments
  obtain ⟨op,fresh,woven,blocks,flow⟩ :=
    Second.weave_groups rep.geometry.cuts (interior_whole raw) left rep.turns (cols.trans right)
      (show pieces.Forall₂ (Group τ (roof w τ)) groups from aligned)
  have d : Publish.order t = Direction.first (interiorBands raw) false := by
    rw [Publish.order,sw.closed.empty]
    exact sw.direction
  rw [d,←flat]
  exact ⟨op,fresh,⟨woven,groups,rfl,blocks.symm ▸ aligned⟩,flow false⟩

theorem Swept.separated (sw : Swept w τ base raw tab s t k) (rep : Repaired raw) :
    Refine.Separated (jobs sw.blocks sw.ys) ∧ sw.events.length = (PhaseEvent.selections sw.events).card := by
  have cols := (frames sw.models sw.forest.valid).1
  have shape := sw.stack.shape
  unfold Shape at shape
  have ordered : ((jobs sw.blocks sw.ys).map Refine.Job.columns).reverse.Pairwise
      (fun x y => x.2 ≤ y.1) := by
    rw [cols,shape]
    exact Second.ordered_columns rep.complete.1
  have sep : Refine.Separated (jobs sw.blocks sw.ys) :=
    List.pairwise_map.mp (List.pairwise_reverse.mp ordered)
  exact ⟨sep,sw.forest.selected_count sep⟩

theorem Swept.feed (sw : Swept w τ base raw tab s t k) :
    Publish.Retained t sw.frame base sw.zs.reverse := by
  obtain ⟨g,sp,keys⟩ := sw.sites.split
  obtain ⟨links,clean⟩ := sw.retained.restore g _ sp keys
  exact ⟨sw.retained.head,links,sw.sites.unique,g,sp,keys,clean⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
