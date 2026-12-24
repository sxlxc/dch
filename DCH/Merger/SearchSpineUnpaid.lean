module

public import DCH.Merger.SearchSpineShoulders
import Mathlib.Tactic

/-! Locality for both pin tables. The two unchanged exterior
pieces may use the frame rule. On an opened wing the reverse rows
outside the job are strictly inside the retained ray interval. -/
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

variable {L R : Point} {α β : Signal} {k : Cut} {ptr : Ref}

variable {i j : Point}

theorem Shoulders.front (h : Shoulders S V H L R i j α β js)
    (past : at_∈forwardZone S V H) (away : at_∉Icc i.1 j.1) : at_∉Ioo L.1 R.1 := by
  change roof (UpperChain S) at_≤roof (UpperChain (discretize V H)) at_ at past
  intro pos
  rcases lt_or_ge at_ i.1 with lt|ge
  · rcases h.left with eq|⟨neg,_⟩
    · exact lt.not_ge ((congrArg Prod.fst eq.symm).trans_le pos.1.le)
    · exact past.not_gt (neg ⟨pos.1,lt⟩)
  have gt := lt_of_not_ge fun le => away ⟨ge,le⟩
  rcases h.right with eq|⟨neg,_⟩
  · exact gt.not_ge (pos.2.le.trans_eq (congrArg Prod.fst eq))
  · exact past.not_gt (neg ⟨gt,pos.2⟩)

theorem Shoulders.left_bound (h : Shoulders S V H L R i j α β js) :
    ∃c : ℝ,(∀x,Avoids js x → x< i.1 → x≤c) ∧
      ∀x,Avoids js x → L.1<x → x≤c → x<α.right := by
  rcases h.left with eq|⟨_,k,m,first,lt,last⟩
  · subst L
    exact ⟨i.1,fun _ _ t => t.le,fun _ _ gt le => (gt.not_ge le).elim⟩
  · refine ⟨k.lo,?_,?_⟩
    · intro x free low
      exact le_of_not_gt fun gt => free k m ⟨gt.le,low.le.trans last⟩
    · intro x free _ le
      exact (lt_of_not_ge fun ge => free k m ⟨ge,le.trans (lt.le.trans last)⟩).trans_eq first

theorem Shoulders.right_bound (h : Shoulders S V H L R i j α β js) :
    ∃c : ℝ,(∀x,Avoids js x → j.1<x → c≤x) ∧
      ∀x,Avoids js x → x<R.1 → c≤x → β.left<x := by
  rcases h.right with eq|⟨_,k,m,last,gt,first⟩
  · subst R
    exact ⟨j.1,fun _ _ t => t.le,fun _ _ lt le => (lt.not_ge le).elim⟩
  · refine ⟨k.hi,?_,?_⟩
    · intro x free high
      exact le_of_not_gt fun lt => free k m ⟨first.trans high.le,lt.le⟩
    · intro x free _ ge
      exact last.symm.trans_lt (lt_of_not_ge fun le => free k m ⟨(first.trans gt.le).trans ge,le⟩)

theorem Shoulders.rear (h : Shoulders S V H L R i₀.point j₀.point α β js)
    (yes : Supplied phase v prior tab js)
    (fr : FringeInput part prior v l r' T) (model : model_)
    (lim : at_∈closure active) (off : Avoids js at_) (pos : at_∈Ioo L.1 R.1) :
    at_<α.right ∨ β.left<at_ := by
  obtain ⟨lo,low,left⟩ := h.left_bound
  obtain ⟨hi,high,right⟩ := h.right_bound
  have into : ∀x∈active,Avoids js x → x∈Iic lo ∪ Ici hi := by
    intro x neg free
    have out := core_paid yes fr model neg free
    rcases lt_or_ge x i₀.point.1 with lt|ge
    · exact .inl (low x free lt)
    · exact .inr (high x free (lt_of_not_ge (fun le => out ⟨ge,le⟩)))
  exact (avoid_closed into (isClosed_Iic.union isClosed_Ici) lim off).imp
    (left _ off pos.1) (right _ off pos.2)

end Spine
end DCH.Merger.ReversePatch
