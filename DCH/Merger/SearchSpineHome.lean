module

public import DCH.Merger.SearchSpineProbe
import Mathlib.Tactic

/-! A clipped vertex may refer to either endpoint of its containing
cell. This matters when an unchanged selected point borders a resplit
cell. One predecessor read normalizes the pointer to the left neighbor. -/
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

def OnCell (terminal : Point) (x : Slot) (z : ℝ) (ptr : Ref) :=
  (x.1.1≤z ∧ z<x.2.1.1 ∧ ptr=atGuard terminal x.1) ∨
  (x.1.1<z ∧ z≤x.2.1.1 ∧ ptr=atGuard terminal x.2.1)

def Home (terminal : Point) (xs : Tape) (z : ℝ) (ptr : Ref) :=
  ∃x∈xs, OnCell terminal x z ptr

theorem Home.mono (found : Home c xs at_ ptr) (sub : xs⊆ys) :
    Home c ys at_ ptr := by
  obtain ⟨x,m,h⟩ := found
  exact ⟨x,sub m,h⟩

/-- One incoming link, its payload, the final coordinate, a tag test,
one comparison, and returning the chosen pointer. -/
def settle (g : Store) (z : ℝ) (ptr : Ref) : TimeM ℕ Ref := do
  TimeM.tick 6
  let before := g.prev ptr
  let some x := g.payload before | return ptr
  return if z<x.2.1.1 then before else ptr

theorem settle_time : (settle g at_ ptr).time=6 := by
  simp only [settle,TimeM.time_bind,TimeM.time_tick]
  split <;> rfl

theorem atGuard_inj (h : atGuard c a=atGuard c b) : a=b := by
  unfold atGuard at h
  split at h <;> split at h <;> simp_all

theorem prev_next {l r : Ref} (path : Path g l xs r) (m : x∈xs) :
    g.next (g.prev (ref x))=ref x := by
  induction xs generalizing l with
  | nil => cases m
  | cons y ys ih =>
    obtain ⟨one,tail⟩ := path_cons.mp path
    rcases List.mem_cons.mp m with rfl|after
    · rw [one.2,one.1]
    · exact ih tail after

theorem settle_next (line : Line a c xs) (valid : Valid g xs) (m : x∈xs)
    (low : x.1.1≤at_) :
    (settle g at_ (atGuard c x.1)).ret=atGuard c x.1 := by
  cases e : g.payload (g.prev (atGuard c x.1)) with
  | none => simp [settle,e]
  | some y =>
    have ⟨hit,eq⟩ := (valid.live _ _).mp e
    have back := (next_guard valid.chain line hit).1
    rw [line.ref_eq hit,←eq,line.ref_eq m,prev_next valid.chain m] at back
    have same : y.2.1=x.1 := atGuard_inj (back.symm.trans (line.ref_eq m).symm)
    simp [settle,e,same,low.not_gt]

theorem settle_before (line : Line a c xs) (valid : Valid g xs) (m : x∈xs) :
    (settle g at_ (atGuard c x.2.1)).ret=
      if at_ < x.2.1.1 then atGuard c x.1 else atGuard c x.2.1 := by
  have found := (valid.live _ x).mpr ⟨m,rfl⟩
  simp only [settle,TimeM.ret_bind,TimeM.ret_pure,(next_guard valid.chain line m).2,
    line.ref_eq m,found]

end Spine
end DCH.Merger.ReversePatch
