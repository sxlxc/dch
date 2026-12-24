module

public import DCH.Merger.SearchSpineReachAll
public import DCH.Merger.SearchSpineUnpaid
import Mathlib.Tactic

/-! At most one job can reach across each working guard.
The queue order and the block geometry force the job crossing that
guard to be the distinguished wing job. -/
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

variable {i j hit : Point} {b₁ : HeldSegment S K tab} {edge : EdgeEquality S T H}
  {core side : List (HeldSegment S K tab)} {was : List (HeldSegment S K source)}
local notation "Block" => HeldSegment S K tab
local notation "Bnd" => SiteBand S T H

variable {low high : Point} {c d : Job} {α β : Signal} {k : Cut}

def Middle (i j : Point) (c d : Job) := c.hi≤j.1 ∧ i.1≤d.lo

theorem queue_order (run : Queue blocks js n) (order : OrderedBlocks blocks)
    (reach : ∀b∈blocks, Reaches v i j b) :
    js.Pairwise (Middle i j) := by
  induction run with
  | nil => exact .nil
  | cons e more ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp order
    obtain ⟨first,others⟩ := List.forall_mem_cons.mp reach
    refine List.pairwise_cons.mpr ⟨?_,ih rest others⟩
    intro j m
    obtain ⟨b,mb,y,rfl⟩ := more.evidence m
    exact ⟨e.range.2.2.trans ((before _ mb).trans (others _ mb).hi),
      first.lo.trans ((before _ mb).trans y.range.1)⟩

theorem queue_pair (order : js.Pairwise (Middle i j)) (one : c∈js) (two : d∈js) :
    c=d ∨ Middle i j c d ∨ Middle i j d c := by
  induction js with
  | nil => cases one
  | cons x xs ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp one with l|m <;> rcases List.mem_cons.mp two with r|p
    · exact .inl (l.trans r.symm)
    · subst c; exact .inr (.inl (before _ p))
    · subst d; exact .inr (.inr (before _ m))
    · exact ih rest m p

theorem Near.strict (h : Near xs true a b) (line : Line low high xs) : a.1<b.1 := by
  cases h with
  | shield one two meet =>
    exact (line.bounds one).2.1.trans
      ((congrArg Prod.fst meet).trans_lt (line.bounds two).2.1)

theorem Stretch.extents (s : Stretch k low high a b α β) :
    a.1≤α.right ∧ β.left≤b.1 := by
  obtain ⟨x,m,first,eq₁⟩ := leftmost s.fresh s.second s.wide
  obtain ⟨y,p,last,eq₂⟩ := rightmost s.fresh s.second s.wide
  exact ⟨(congrArg Prod.fst first.symm).trans_le
      ((s.tidy _ (fresh_sub k m)).lower.trans_eq (congrArg Signal.right eq₁)),
    (congrArg Signal.left eq₂.symm).trans_le
      ((s.tidy _ (fresh_sub k p)).upper.trans_eq (congrArg Prod.fst last))⟩

theorem job_bounds (s : Stretch k low high a b α β)
    (rim : Shoulders S V H a b i j α β js)
    (nearL : Near k.before (inward v false i) a i)
    (nearR : Near k.before (inward v true j) j b)
    (run : Queue blocks js n) (order : OrderedBlocks blocks)
    (reach : ∀b∈blocks, Reaches v i j b) (mem : c∈js) :
    a.1≤c.lo ∧ c.hi≤b.1 := by
  have sorted := queue_order run order reach
  obtain ⟨e,me,entry,h⟩ := run.evidence mem
  have named := reach _ me
  have range := entry.range
  rw [h] at range
  constructor
  · by_cases le : i.1≤c.lo
    · exact (nearL.le s.before).trans le
    have lt := lt_of_not_ge le
    rw [named.left (range.1.trans_lt lt)] at nearL
    obtain ⟨_,d,md,eq,earlier,_⟩ := rim.left.resolve_left
      (fun same => (nearL.strict s.before).ne (congrArg Prod.fst same))
    rcases queue_pair sorted mem md with same|later|before
    · rw [same,eq]; exact s.extents.1
    · exact (earlier.not_ge later.2).elim
    · exact (le before.2).elim
  · by_cases le : c.hi≤j.1
    · exact le.trans (nearR.le s.before)
    have lt := lt_of_not_ge le
    rw [named.right (lt.trans_le range.2.2)] at nearR
    obtain ⟨_,d,md,eq,later,_⟩ := rim.right.resolve_left
      (fun same => (nearR.strict s.before).ne (congrArg Prod.fst same.symm))
    rcases queue_pair sorted mem md with same|after|before
    · rw [same,eq]; exact s.extents.2
    · exact (le after.1).elim
    · exact (later.not_ge before.1).elim

end Spine
end DCH.Merger.ReversePatch
