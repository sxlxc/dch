module

public import DCH.Merger.SearchSpinePosition
public import DCH.Merger.PhaseShoot
import Mathlib.Tactic

/-! The two ray intervals cannot overlap in the open interior
of a search cell. Pins on either ray interval therefore keep their
endpoint if the other endpoint changes. -/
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

structure Tidy (x : Slot) : Prop where
  hi : x.2.2.2.1.right ≤ x.2.1.1
  lo : x.1.1 ≤ x.2.2.2.2.left
  lower : x.1.1 ≤ x.2.2.2.1.right
  upper : x.2.2.2.2.left ≤ x.2.1.1
  apart : ∀z : ℝ, x.1.1<z → z<x.2.1.1 → z≤x.2.2.2.1.right → x.2.2.2.2.left≤z → False

theorem key_left (le : at_≤x.2.2.2.1.right) (lt : at_<x.2.1.1) :
    key x at_=x.1 := by simp [key,lt.ne,le]

theorem Tidy.key_right (h : Tidy x) (ge : x.2.2.2.2.left≤at_)
    (gt : x.1.1<at_) (le : at_≤x.2.1.1) : key x at_=x.2.1 := by
  rcases le.eq_or_lt with rfl|lt
  · exact key_last
  · simp [key,lt.ne,gt.not_ge,show ¬at_≤x.2.2.2.1.right from fun h₀ => h.apart _ gt lt h₀ ge]

theorem tidy_pair {token : SearchToken} (ord : i.Ordered j) :
    Tidy (i.point,j.point,token,signal i,signal j) := by
  have low : i.point.1≤ i.toRight.1 := by
    cases i with
    | equality => exact le_rfl
    | selected c => exact c.origin_mem.2
  have high : j.toLeft.1≤j.point.1 := by
    cases j with
    | equality => exact le_rfl
    | selected c => exact c.origin_mem.1
  have mid := i.exits_ordered j ord
  refine ⟨?_,?_,?_,?_,?_⟩
  · have := mid.trans high; cases i <;> exact this
  · have := low.trans mid; cases j <;> exact this
  · cases i <;> exact low
  · cases j <;> exact high
  · intro z gt lt a b
    cases i with
    | equality => exact gt.not_ge a
    | selected c =>
      cases j with
      | equality => exact lt.not_ge b
      | selected d => exact (show c.right.1<d.left.1 from ord.2).not_ge (b.trans a)

theorem tidy_active (m : x∈ss.slots) : Tidy x := by
  induction ss with
  | done => cases m
  | step c tail ih =>
    cases c with
    | reverse => exact ih m
    | forward _ _ arc _ _ =>
      rcases List.mem_cons.mp m with rfl|later
      · exact tidy_pair arc.valid.2.1
      · exact ih later

theorem tidy_other {s : HeldSites tab p q} (m : x∈(tokens s).map ready) : Tidy x := by
  induction s with
  | done => cases m
  | step c _ ih =>
    rcases List.mem_cons.mp m with rfl|later
    · exact tidy_pair c.order
    · exact ih later

theorem Cover.tidy (cv : Cover ss rev xs) (m : x∈xs) : Tidy x := by
  rcases List.mem_append.mp (cv.2.mem_iff.mp m) with active|other
  · exact tidy_active active
  · rw [held,flat,List.map_flatMap] at other
    obtain ⟨b,_,hit⟩ := List.mem_flatMap.mp other
    exact tidy_other (s:=b.cells) hit

end Spine
end DCH.Merger.ReversePatch
