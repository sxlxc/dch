module
public import DCH.Unified.Merger.TwoPhaseEngine.PositiveJobs
public import DCH.Unified.Merger.TwoPhaseEngine.GuardedStack
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open Fusion ArchiveWindow Historical Set
namespace Second
variable {S T : Finset Point} {H L : Finset Shortcut} {tab : CandidateTable T}
    {blocks : List (HeldSegment S L tab)} {raw : List (SiteBand S T H)}
    {zs ys : List SiteData} {τ : Params} {b : Bool}

private theorem locate (models : blocks.Forall₂ (CandidateModels b τ) ys)
    (j : Refine.Job T S L) (hit : j ∈ jobs blocks ys) :
    j.columns ∈ blocks.map Seeding.columns := by
  rw [jobs,List.mem_reverse] at hit
  induction models with
  | nil => cases hit
  | cons h _ ih =>
    rw [List.zipWith_cons_cons] at hit
    rw [List.map_cons]
    rcases List.mem_cons.mp hit with rfl|m
    · exact List.mem_cons_self
    exact .tail _ (ih m)

theorem Repaired.positive {base h : Heap} {w : Word} {mode rel}
    (d : Repaired raw) (cuts : ∀ k ∈ L, k.Local (upperClosure T) (upperClosure S))
    (stack : CoalescingStack mode base rel h w raw.reverse zs blocks.reverse)
    (models : blocks.Forall₂ (CandidateModels b τ) ys) :
    Refine.Positive (discretize S L) (jobs blocks ys) := by
  have gp := d.geometry.gp
  rw [Finset.union_comm] at gp
  have rev := RoofSite.on_domains gp d.geometry.dis.symm cuts
    (fun x m => (d.geometry.spans x m).symm)
  intro j m
  have cols := stack.models.2
  simp only [List.reverse_reverse] at cols
  have pos := locate models j m
  rw [cols] at pos
  obtain ⟨band,mem,eq⟩ := List.mem_filterMap.mp pos
  obtain ⟨ok,above,_,below⟩ := d.complete.1.restrictions _ (List.mem_filter.mp mem).1
  cases band with
  | ordinary => cases eq
  | reversed p q =>
    cases p with
    | cut => cases eq
    | equality e =>
    cases q with
    | cut => cases eq
    | equality f =>
      obtain ⟨lo,hi⟩ := Prod.mk.inj (show (e.point.1,f.point.1) = (j.a.point.1,j.d.point.1)
        from Option.some.inj eq)
      change d.lo ≤ e.point.1 at above
      change f.point.1 ≤ d.hi at below
      rw [lo] at above
      rw [hi] at below
      refine ⟨rev.restrict above below,?_⟩
      intro x xx
      have dom : x ∈ Icc d.lo d.hi := ⟨above.trans xx.1.le,xx.2.le.trans below⟩
      exact reverse_polarity d.geometry.roofSite rev d.geometry.cuts cuts
        (d.geometry.spans x dom).1 dom (ok.2.2 x ⟨lo.trans_lt xx.1,xx.2.trans_eq hi.symm⟩)

end Second

end DCH.Unified.Merger.TwoPhaseEngine
