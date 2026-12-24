module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ArchivePlan
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Certification
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.ArchiveWindow
open DCH.Merger Historical Overlay Set PerturbCmp DisjointCore
open scoped Classical

variable {S V T : Finset Point} {H D : Finset Shortcut} {tab : CandidateTable T}
    {bs : List (SiteBand S T H)} {w : ArchiveWindow S V T H D} {csp : ℕ}

def reverseColumns : SiteBand S T H → Option ColumnBand
  | .reversed (.equality e) (.equality f) => some (e.point.1,f.point.1)
  | _ => none

theorem block_columns (op : Opposite (K:=D) tab bs) :
    op.blocks.map Seeding.columns = bs.filterMap reverseColumns := by
  induction op with
  | done => rfl
  | forward _ _ _ ih => exact ih
  | reverse _ _ _ _ lo hi _ _ ih =>
    simp [Opposite.blocks,Seeding.columns,reverseColumns,lo,hi,ih]

/-- Forward steps of the stored pass have no reverse queue cell. -/
theorem Plan.core_columns (plan : w.Plan csp) :
    plan.core.blocks.map Seeding.columns =
      (interiorBands plan.raw).filterMap reverseColumns :=
  block_columns plan.core

theorem block_domains (op : Opposite (K:=D) tab bs)
    (z : HeldSegment S D tab) (m : z ∈ op.blocks) :
    ∀ x ∈ Icc z.a.point.1 z.b.point.1, InnerSpan (UpperChain T) x ∧ InnerSpan (UpperChain S) x := by
  induction op with
  | done => cases m
  | forward _ _ _ ih => exact ih m
  | reverse e f a b lo hi _ _ ih =>
    rcases List.mem_cons.mp m with rfl|tail
    · intro x range
      change x ∈ Icc a.point.1 b.point.1 at range
      exact ⟨a.span_pair b range,e.span_pair f (by rwa [lo,hi] at range)⟩
    exact ih tail

theorem block_model (w : ArchiveWindow S V T H D) (op : Opposite (K:=D) tab bs)
    (z : HeldSegment S D tab) (m : z ∈ op.blocks) :
    RoofSite T S (discretize S D) D z.a.point.1 z.b.point.1 := by
  have gp := w.fringe.gp
  rw [Finset.union_comm] at gp
  exact RoofSite.on_domains gp w.fringe.dis.symm
    (fun k h => (w.fringe.rev k h).shrink w.fringe.shrink (Subset.rfl : upperClosure S ⊆ _))
    (block_domains op z m)

theorem Plan.reverse_aligned {τ : Params} {xs : List SiteData}
    (plan : w.Plan csp) (rows : Archive.Records τ plan.reverse.blocks xs) :
    ∃ groups : List (List SiteData), groups.flatten = xs ∧
      plan.reverse.blocks.Forall₂ (fun z block => aligned τ z.cells block ∧
        SiteBand.Tiling (discretize S D) z.a.point.1 z.b.point.1 (cellBands z.cells)) groups :=
  Archive.groups rows (w.block_model plan.reverse)

end DCH.Unified.Merger.DisjointCoreTwoPhase.ArchiveWindow
