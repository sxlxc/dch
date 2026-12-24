module
public import DCH.Unified.Merger.PhysMergerStep.Reverse
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerStep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical DisjointCoreTwoPhase Filter
open DisjointCoreWindow.History (Guarded)

open Set Exchange
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {view : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners view}
  {tab : CandidateTable V} {bands : List (SiteBand S V H)}

private theorem outside_append {tail : List (SiteBand S V H)}
    (a : Opposite (K:=L) tab bands) (b : Opposite (K:=L) tab tail) :
    outside (a.append b) = outside a ++ outside b := by
  induction a with
  | done => rfl
  | forward _ _ _ ih => exact ih
  | reverse _ _ _ _ _ _ _ _ ih =>
    simp only [Opposite.append,outside,ih,List.append_assoc]

private theorem transport {tail : List (SiteBand S V H)} (eq : bands = tail)
    (a : Opposite (K:=L) tab bands) :
    outside (eq ▸ a : Opposite (K:=L) tab tail) = outside a := by subst tail;rfl

variable (w : Guarded τ S V T H L ss us view l r own)
include w

/-- Split both the opposite archive and its physical records at the very
same two historical boundaries, preserving the identities of the handles. -/
theorem opposite_rows :
    ∃ (head : Opposite (K:=L) (storedRows (UpperChain V) rfl) w.faces.part.before.bands)
      (mid : Opposite (K:=L) (storedRows (UpperChain V) rfl) w.faces.part.live.bands)
      (last : Opposite (K:=L) (storedRows (UpperChain V) rfl) w.faces.part.after.bands),
      outside w.pair.back = outside head ++ (outside mid ++ outside last) ∧
      ∃ pre live post, us = pre ++ (live ++ post) ∧
        List.Forall₂ (History.Corresponds τ) (outside head) pre ∧
        List.Forall₂ (History.Corresponds τ) (outside mid) live ∧
        List.Forall₂ (History.Corresponds τ) (outside last) post := by
  have shape := congrArg Sites.bands w.faces.part.same
  rw [Sites.append_bands,Sites.append_bands] at shape
  obtain ⟨head,rest,first⟩ := (shape ▸ w.pair.back).split_exact
  obtain ⟨mid,last,rfl⟩ := rest.split_exact
  have eq := transport shape w.pair.back
  rw [first,outside_append,outside_append] at eq
  have rows := w.pair.opposite
  rw [←eq] at rows
  obtain ⟨pre,tail,one,front,more⟩ := DisjointCoreCreate.Archive.partition rows
  obtain ⟨live,post,rfl,inner,back⟩ := DisjointCoreCreate.Archive.partition more
  exact ⟨head,mid,last,eq.symm,pre,live,post,one,front,inner,back⟩

theorem pivot_above (visible : view.old ∈ upperVertices (S ∪ V : Finset Point)) :
    roof (UpperChain S) view.old.1 < roof (UpperChain (discretize V H)) view.old.1 := by
  have diff := Finset.disjoint_left.mp w.facts.oldDis.symm
    (upperVertices_subset _ w.facts.valid.old_vertex)
  have span := span_between (endpoint_inner w.faces.p) (endpoint_inner w.faces.q)
    ⟨w.faces.left.le,w.faces.right.le⟩
  exact (exposed_above w.facts.valid w.facts.west w.facts.east visible diff span w.facts.cuts).2

/-- A consumed opposite selection would have to be the old pivot, which
lies strictly above the stationary roof. -/
theorem consumed_empty (visible : view.old ∈ upperVertices (S ∪ V : Finset Point))
    (mid : Opposite (K:=L) tab w.faces.part.live.bands) : mid.selections = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro c hc
  have rec_ := (mid.selection_iff c).mp hc
  have pos := (w.faces.part.consumed_selection w.facts.valid w.facts.west w.facts.east
    w.faces.first w.faces.last mid c rec_).1
  have eq : c.origin.1 = view.old.1 := le_antisymm
    (le_of_not_gt fun h => pos.2.not_ge
      (w.facts.valid.right_target_covers w.facts.east c.rays.vertex h))
    (le_of_not_gt fun h => pos.1.not_ge
      (w.facts.valid.left_target_covers w.facts.west c.rays.vertex h))
  have neg := (w.faces.part.live.old_reverse
    (w.faces.part.live.selected_reverseAt mid rec_)).2
  rw [eq] at neg
  exact neg.asymm (pivot_above w visible)

end DCH.Unified.Merger.PhysMergerStep
