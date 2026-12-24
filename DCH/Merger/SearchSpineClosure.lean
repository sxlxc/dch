module

public import DCH.Merger.SearchSpinePaid
public import DCH.Merger.ReverseJobCrossings
import Mathlib.Tactic

/-! Pass from strict reverse intervals to their endpoints.
Every interior equality is in the closure of a reverse interval.
The finite union of closed job windows includes its own limit points. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}
variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {a₀ b₀ i₀ j₀ : SiteEnd S V H} {hist : Sites table a₀ b₀} {part : hist.Local i₀ j₀}
  {prior : Opposite (K:=K) source hist.bands} {written : ℕ} {patch : ArchivePatch part ss written}
  {arr : ColumnArray (UpperChain (discretize T H))} {phaseWork : ℕ}
  {back : ColumnArray (UpperChain T)} {fetch : ReadCross} {phase : PhaseStream patch arr phaseWork}
  {v : SpliceView} {read : GuardAccess} {blocks : List (HeldSegment S K tab)}
  {hd : Opposite (K:=K) source part.before.bands} {md : Opposite (K:=K) source part.live.bands}
  {tl : Opposite (K:=K) source part.after.bands}

open ReverseWing ReverseJobs CreateShortcuts Links
variable {l r' : Point} {m : HeldSegment S K source} {at_ : ℝ}
  {js : List Job} {stream : List (SiteBand S T H)}

local notation "active" => reverseZone S T H
local notation "slab" => Icc (Prod.fst (SiteEnd.point i₀)) (Prod.fst (SiteEnd.point j₀))
local notation "model_" => RoofSite S T (discretize T H) H (Prod.fst (SiteEnd.point a₀)) (Prod.fst (SiteEnd.point b₀))
local notation "local_" => RoofSite S T (discretize T H) H (Prod.fst (SiteEnd.point i₀)) (Prod.fst (SiteEnd.point j₀))


variable {d : Point} {N : Finset Shortcut} {range : Set ℝ}

theorem avoids_open (js : List Job) : IsOpen {x | Avoids js x} := by
  induction js with
  | nil => simp [Avoids]
  | cons j js ih =>
    have split : {x | Avoids (j::js) x} = (Icc j.lo j.hi)ᶜ ∩ {x | Avoids js x} := by
      ext x
      simp [Avoids]
    rw [split]
    exact isClosed_Icc.isOpen_compl.inter ih

theorem avoid_closed (into : ∀x∈active, Avoids js x → x∈range)
    (closed : IsClosed range) (limit : at_∈closure active) (free : Avoids js at_) :
    at_∈range := by
  have inc : active ⊆ {x | Avoids js x}ᶜ ∪ range := by
    intro x m
    by_cases h : Avoids js x
    · exact .inr (into x m h)
    · exact .inl h
  exact (closure_minimal inc ((avoids_open js).isClosed_compl.union closed) limit).resolve_left
    (fun f => f free)

theorem clipped_top (m : d∈ClippedChain S K) :
    d.2=roof (UpperChain (discretize S K)) d.1 :=
  RoofSite.vertex_height (by simpa only [ClippedChain,upperVertices,discretize_exact] using m)

theorem query_closure (ss : Sites table u w) (rev : Opposite (K:=K) tab ss.bands)
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀k∈H,k.Local (upperClosure S) (upperClosure T))
    (domain : ∀x∈Icc u.point.1 w.point.1,InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (inside : d.1∈Ioo u.point.1 w.point.1) (m : d∈ClippedChain S N)
    (zone : d.1∈forwardZone T S N) : d.1∈closure active := by
  by_cases neg : d.1∈active
  · exact subset_closure neg
  have pos := Ioo_subset_Icc_self inside
  have model := RoofSite.on_domains gp dis cuts domain
  have cm : (d.1,roof (UpperChain (discretize T H)) d.1)∈upperClosure (discretize T H) :=
    closure_iff_roof.mpr ⟨model.span pos,le_rfl⟩
  rw [discretize_exact] at cm
  have below : roof (UpperChain (discretize T H)) d.1≤d.2 :=
    (closure_iff_roof.mp (mem_clippedRegion.mp cm).1).2.trans (zone.trans_eq (clipped_top m).symm)
  have height : roof (UpperChain S) d.1=roof (UpperChain (discretize T H)) d.1 :=
    le_antisymm (le_of_not_gt neg)
      (below.trans (closure_iff_roof.mp (mem_clippedRegion.mp m.1).1).2)
  obtain ⟨e,eq⟩ := model.equality_record (z:=(d.1,roof (UpperChain S) d.1)) ⟨pos,rfl,height⟩
  have mem : e.point∈endMarks rev.ends := by
    rw [rev.marker_fields]
    exact Finset.mem_union_right _ (ss.inner_crossing rev model cuts gp dis domain e (by rw [eq];exact inside))
  obtain ⟨a,b,_,_,lt,p,sub⟩ := supported ss rev mem
  rw [eq] at p
  exact closure_mono sub (by rw [closure_Ioo lt.ne];exact p)

end Spine
end DCH.Merger.ReversePatch
