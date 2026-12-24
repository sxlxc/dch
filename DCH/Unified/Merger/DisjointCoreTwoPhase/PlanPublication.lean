module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ReverseModels
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.ArchiveWindow
open DCH.Merger Historical Overlay Set PerturbCmp DisjointCore
open scoped Classical

variable {S T V : Finset Point} {H D : Finset Shortcut} {csp : ℕ}
    {A B : List Point} {τ : Params} {xs ys : List SiteData}

private theorem canonical_rows (chain : A = UpperChain S) :
    storedRows A chain = storedRows (UpperChain S) rfl := by subst A;rfl

private theorem publication (chain : A = UpperChain A.toFinset)
    {blocks : List (HeldSegment B.toFinset H (storedRows (UpperChain A.toFinset) rfl))}
    (columns : blocks.map Seeding.columns = realBands A B)
    (rows : Archive.Records τ blocks xs)
    (models : ∀ z ∈ blocks, RoofSite A.toFinset B.toFinset (discretize B.toFinset H) H
      z.a.point.1 z.b.point.1) : Archive.Publication τ A B H xs := by
  refine ⟨chain,?_⟩
  rw [canonical_rows chain]
  exact ⟨blocks,columns,rows,models⟩

def isForward : SiteBand S T H → Bool
  | .ordinary (.normal ..) => true
  | _ => false

variable {w : ArchiveWindow A.toFinset V B.toFinset H D}

/-- Physical records for both directions of a repair spanning the real
bands. The forward groups partition precisely the normal bands of the
repaired archive. Reverse groups come from the same repair's Opposite. -/
structure WrittenPair (plan : w.Plan csp) (τ : Params) (xs ys : List SiteData) : Prop where
  forward : ∃ blocks : List (HeldSegment B.toFinset H (storedRows (UpperChain A.toFinset) rfl)),
    blocks.flatMap (fun z => cellBands z.cells) = plan.forward.bands.filter isForward ∧
    blocks.map Seeding.columns = realBands A B ∧ Archive.Records τ blocks xs ∧
    ∀ z ∈ blocks, plan.start.point.1 ≤ z.a.point.1 ∧ z.b.point.1 ≤ plan.stop.point.1
  reverse : plan.forward.bands.filterMap reverseColumns = realBands B A ∧
    Archive.Records τ plan.reverse.blocks ys

theorem WrittenPair.publish {plan : w.Plan csp} (pair : WrittenPair (w:=w) plan τ xs ys)
    (first : A = UpperChain A.toFinset) (second : B = UpperChain B.toFinset) :
    Archive.Publication τ A B H xs ∧ Archive.Publication τ B A D ys := by
  obtain ⟨blocks,_,cols,rows,range⟩ := pair.forward
  refine ⟨publication first cols rows ?_,publication second
    ((block_columns plan.reverse).trans pair.reverse.1) pair.reverse.2 (w.block_model plan.reverse)⟩
  intro z m
  have cuts (k : Shortcut) (mem : k ∈ H) :=
    (w.fringe.cuts k mem).shrink (Subset.rfl : upperClosure A.toFinset ⊆ _) w.fringe.shrink
  have model := RoofSite.on_domains w.fringe.gp w.fringe.dis cuts w.domains
  obtain ⟨lo,hi⟩ := range z m
  rw [plan.source.1] at lo
  rw [plan.source.2] at hi
  exact model.restrict lo hi

end DCH.Unified.Merger.DisjointCoreTwoPhase.ArchiveWindow
