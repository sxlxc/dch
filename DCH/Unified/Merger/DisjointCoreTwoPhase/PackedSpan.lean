module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Mixed
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open scoped Classical

/-- A choice of the descriptors behind the incident pointers, in worklist order. -/
structure AvailableSpan (f : Heap) (z : SiteData) (r : ReverseSpan) : Prop where
  source : SpanSource f z r
  sorted : (Candidate.keys r.vs).Pairwise (· < ·)
  path : Candidate.Segment f r.stop r.first r.vs.reverse

def PackedSpan (r : ReverseSpan) (j : Job) :=
  j.vs = r.vs ∧ j.revLo = r.lo ∧ j.revHi = r.hi ∧ j.first = r.first ∧ j.stop = r.stop ∧
    j.startL = r.startL ∧ j.startR = r.startR

variable {f g h : Heap} {w : Word} {zs jobs kept : List SiteData} {rs : List ReverseSpan}

theorem available_mono (spans : jobs.Forall₂ (AvailableSpan f) rs) (sub : Seed.Contains f g) :
    jobs.Forall₂ (AvailableSpan g) rs := by
  induction spans with
  | nil => exact .nil
  | cons a _ ih => exact .cons ⟨a.source.mono sub,a.sorted,a.path.mono sub⟩ ih

theorem Mixed.available (rows : Mixed f h w zs jobs kept) :
    ∃ rs, jobs.Forall₂ (AvailableSpan f) rs := by
  induction rows with
  | nil => exact ⟨[],.nil⟩
  | pass _ _ _ ih => exact ih
  | join _ _ _ sorted path _ _ src ih =>
    obtain ⟨rs,spans⟩ := ih
    exact ⟨_::rs,.cons ⟨src,sorted,path⟩ spans⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
