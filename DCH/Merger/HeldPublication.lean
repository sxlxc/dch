module

public import DCH.Merger.HeldSegments
import Mathlib.Tactic

/-! The two retained portions of a reverse archive keep their endpoint pairs and all their suspended searches, in order. These descriptions are projections of the two exterior lists of stored cells. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

variable {V : Finset Point} {K : Finset Shortcut} {tab : CandidateTable V}
  {rows : CandidateTable T}

namespace Historical

def Published (left right : List (HeldSegment S K tab))
    (middle result : List (HeldSegment S K rows)) :=
  ∃pre post,result=pre++(middle++post) ∧
    pre.map HeldSegment.code=left.map HeldSegment.code ∧
    post.map HeldSegment.code=right.map HeldSegment.code

theorem Published.sub {left right : List (HeldSegment S K tab)}
    {middle result : List (HeldSegment S K rows)} (p : Published left right middle result) :
    middle <:+: result := by
  obtain ⟨pre,post,eq,_⟩ := p
  exact ⟨pre,post,by rw [eq,List.append_assoc]⟩

end Historical

end DCH.Merger
