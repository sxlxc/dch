module

public import DCH.Merger.SearchSpineSettle
import Mathlib.Tactic

/-! A canonical choice between the two possible attachments. At a
junction both incident cells choose the junction. Inside a selected
point's ray interval the attachment goes to that selected point. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseWing Links
variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S}
  {p q r : SiteEnd T S K} {u w i j : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {g : Store}
local notation "End" => SiteEnd S T H

variable {at_ : ℝ} {ptr : Ref} {pins : Point → Ref}

def key (x : Slot) (u : ℝ) :=
  if u=x.2.1.1 then x.2.1
  else if u≤x.1.1 ∨ u≤x.2.2.2.1.right then x.1 else x.2.1

def Position (terminal : Point) (xs : Tape) (u : ℝ) (ptr : Ref) :=
  ∃x∈xs, u∈Icc x.1.1 x.2.1.1 ∧ ptr=atGuard terminal (key x u)

theorem key_first (lt : x.1.1<x.2.1.1) : key x x.1.1=x.1 := by
  simp [key,lt.ne]

@[simp] theorem key_last : key x x.2.1.1=x.2.1 := by simp [key]

theorem Position.mono (p : Position c xs at_ ptr) (sub : xs⊆ys) :
    Position c ys at_ ptr := by
  obtain ⟨s,m,h⟩ := p
  exact ⟨s,sub m,h⟩

theorem Position.home (p : Position c xs at_ ptr) (line : Line a b xs) :
    Home c xs at_ ptr := by
  obtain ⟨s,m,⟨lo,hi⟩,rfl⟩ := p
  refine ⟨s,m,?_⟩
  rcases hi.eq_or_lt with rfl|before
  · rw [key_last]; exact .inr ⟨(line.bounds m).2.1,hi,rfl⟩
  unfold key
  rw [ite_eq_right before.ne]
  split
  · exact .inl ⟨lo,before,rfl⟩
  · next h => exact .inr ⟨lt_of_not_ge (mt Or.inl h),hi,rfl⟩

theorem key_start (line : Line a b xs) (m : x∈xs) (pos : at_∈Icc x.1.1 x.2.1.1)
    (le : at_≤a.1) : at_=a.1 ∧ key x at_=a := by
  have eq := line.initial m (pos.1.trans le)
  have same := le_antisymm le ((line.bounds m).1.trans pos.1)
  exact ⟨same,by rw [same,←eq,key_first (line.bounds m).2.1]⟩

theorem key_stop (line : Line a b xs) (m : x∈xs) (pos : at_∈Icc x.1.1 x.2.1.1)
    (le : b.1≤at_) : at_=b.1 ∧ key x at_=b := by
  have eq := line.final_ m (le.trans pos.2)
  have same := le_antisymm (pos.2.trans (line.bounds m).2.2) le
  exact ⟨same,by rw [same,←eq,key_last]⟩

theorem Line.same_key (line : Line a b xs) (m : x∈xs) (n : y∈xs)
    (one : at_∈Icc x.1.1 x.2.1.1) (two : at_∈Icc y.1.1 y.2.1.1) :
    key x at_=key y at_ := by
  induction line with
  | nil => cases m
  | cons s _ tail ih =>
    rcases List.mem_cons.mp m with rfl|later <;> rcases List.mem_cons.mp n with h|further
    · rw [h]
    · obtain ⟨eq,ok⟩ := key_start tail further two one.2
      rw [ok,eq,key_last]
    · subst y
      obtain ⟨eq,ok⟩ := key_start tail later one two.2
      rw [ok,eq,key_last]
    · exact ih later further

theorem Position.unique {other : Ref} (line : Line a b xs) (p : Position c xs at_ ptr)
    (q : Position c xs at_ other) : ptr=other := by
  obtain ⟨x,m,one,rfl⟩ := p
  obtain ⟨y,n,two,rfl⟩ := q
  exact congrArg _ (line.same_key m n one two)

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex

def Planted (ss : Sites table u w) (rev : Opposite (K:=K) tab ss.bands)
    (pins : Point → Ref) :=
  ∀z∈ClippedChain T H, z.1∈Icc u.point.1 w.point.1 → z.1∈forwardZone S T H →
    Position w.point (ss.slots++held rev) z.1 (pins z)

theorem Planted.placed (sprout : Planted ss rev pins) : Placed ss rev pins := by
  obtain ⟨xs,cv⟩ := cover ss rev
  intro z m pos zone
  have p := (sprout z m pos zone).mono cv.2.symm.subset
  exact (p.home cv.1).mono cv.2.subset

end Spine
end DCH.Merger.ReversePatch
