module

public import DCH.Merger.SearchSpineBorder
import Mathlib.Tactic

/-! The actual packet call and the budget proof can use different encodings of crossing replies. Their common old line and published blocks determine the very same inner segments and tape. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseJobs ReverseWing

variable {S T V : Finset Point} {H K : Finset Shortcut} {source : CandidateTable V}
  {tab : CandidateTable T} {v : SpliceView} {low high : Point} {read : GuardAccess}
  {was mid : List (HeldSegment S K source)} {m k : HeldSegment S K source}
  {stream : List (SiteBand S T H)} {core out rest : List (HeldSegment S K tab)}
  {time : ℕ}
local notation "Block" => HeldSegment S K tab
local notation "Prior" => HeldSegment S K source

variable {tip₁ tip₂ : Option Point} {left right : Bool}
  {first last : List (HeldSegment S K source)}

def strip (left right : Bool) (xs : List Block) :=
  let tail := if left then xs.tail else xs
  if right then tail.dropLast else tail

theorem SideOutput.one (run : SideOutput v read left m low out time xs) :
    ∃b,out=[b] := by
  cases run <;> exact ⟨_,rfl⟩

theorem JointOutput.one (run : JointOutput v read m k out time xs) :
    ∃b,out=[b] := by
  cases run
  exact ⟨_,rfl⟩

theorem Output.inner (run : Output v read low high was tip₁ tip₂ core out time xs) :
    core=strip (inward v false low) (inward v true high) out := by
  cases run with
  | closed _ a b => rw [a,b]; rfl
  | left core a b _ _ side =>
    obtain ⟨_,rfl⟩ := side.one
    rw [a,b]
    rfl
  | right core a b _ _ side =>
    obtain ⟨_,rfl⟩ := side.one
    simp [a,b,strip]
  | both core a b _ _ _ _ front back =>
    obtain ⟨_,rfl⟩ := front.one
    obtain ⟨_,rfl⟩ := back.one
    simp [a,b,strip]
  | joined a b _ _ _ _ joint =>
    obtain ⟨_,rfl⟩ := joint.one
    rw [a,b]
    rfl

theorem LeftEdge.unique (e : LeftEdge low left first xs) (f : LeftEdge low left first ys) :
    xs=ys := by
  cases e with
  | shut => cases f; rfl
  | shield _ u =>
    cases f with
    | shield _ w => exact List.append_inj_left' (u.symm.trans w) rfl

theorem RightEdge.unique (e : RightEdge high right last xs) (f : RightEdge high right last ys) :
    xs=ys := by
  cases e with
  | shut => cases f; rfl
  | shield _ u =>
    cases f with
    | shield _ w => exact List.append_inj_right (u.symm.trans w) rfl

theorem Border.unique (l : Border low high left right first last zs xs)
    (r : Border low high left right first last zs ys) : xs=ys := by
  obtain ⟨a,f,g,b,s,t,l,r₁,L,R,image⟩ := l
  obtain ⟨c,i,j,d,u,w,p,q,P,Q,next⟩ := r
  obtain ⟨rfl,rfl⟩ := List.append_inj' (l.symm.trans p) (L.length.trans P.length.symm)
  obtain ⟨rfl,rfl⟩ := List.append_inj (r₁.symm.trans q) (R.length.trans Q.length.symm)
  obtain rfl := L.unique P
  obtain rfl := R.unique Q
  exact List.append_cancel_right (List.append_cancel_left (image.symm.trans next))

end Spine
end DCH.Merger.ReversePatch
