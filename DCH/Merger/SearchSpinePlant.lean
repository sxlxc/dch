module

public import DCH.Merger.SearchSpinePosition
import Mathlib.Tactic

/-! Write attachment pointers by a simultaneous walk of emitted
cell handles and clipped vertices. Each handle carries its own address.
The other address comes from its link in the newly installed list. -/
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

variable {ps qs : List Point} {d : Point} {fuel : ℕ}

def chooseRef (g : Store) (x : Slot) (u : ℝ) : Ref :=
  if u=x.2.1.1 then g.next (ref x)
  else if u≤x.1.1 ∨ u≤x.2.2.2.1.right then ref x else g.next (ref x)

theorem chooseRef_ok (line : Line a c xs) (valid : Valid g xs) (m : x∈xs) :
    chooseRef g x at_=atGuard c (key x at_) := by
  simp only [chooseRef,key,←line.ref_eq m,(next_guard valid.chain line m).1]
  split <;> first | rfl | split <;> rfl

/-- Each nonempty step pays for both list tests, fields of a vertex
and of its incident cell and signal, three comparisons and a branch,
a link read, advancing one input, and at most one field write. -/
def plant (g : Store) (pins : Point → Ref) :
    ℕ → Tape → List Point → TimeM ℕ (Point → Ref)
  | 0,_,_ => do TimeM.tick 2; return pins
  | _+1,[],_ => do TimeM.tick 2; return pins
  | _+1,_::_,[] => do TimeM.tick 2; return pins
  | n+1,x::xs,p::ps => do
    TimeM.tick 20
    if x.2.1.1<p.1 then plant g pins n xs (p::ps)
    else if p.1<x.1.1 then plant g pins n (x::xs) ps
    else
      let more ← plant g pins n (x::xs) ps
      return Function.update more p (chooseRef g x p.1)

/-- Include a traversal for the lengths even when they are not cached. -/
def attach (g : Store) (pins : Point → Ref) (xs : Tape) (ps : List Point) := do
  TimeM.tick (4*(xs.length+ps.length)+2)
  plant g pins (xs.length+ps.length) xs ps

theorem plant_time :
    (plant g pins fuel xs ps).time ≤ 20*fuel+2 := by
  induction fuel generalizing xs ps with
  | zero => simp [plant]
  | succ n ih =>
    cases xs with
    | nil => simp [plant]
    | cons x xs =>
      cases ps with
      | nil => simp [plant]
      | cons p ps =>
        have lhs := @ih (x::xs) ps
        have rhs := @ih xs (p::ps)
        simp only [plant,TimeM.time_bind,TimeM.time_tick]
        split
        · omega
        · split
          · omega
          · simp only [TimeM.time_bind,TimeM.time_pure]; omega

theorem attach_time :
    (attach g pins xs ps).time ≤ 24*(xs.length+ps.length)+4 := by
  simp only [attach,TimeM.time_bind,TimeM.time_tick]
  have := plant_time (g:=g) (pins:=pins) (fuel:=xs.length+ps.length) (xs:=xs) (ps:=ps)
  omega

def Hits (xs : Tape) (u : ℝ) := ∃x∈xs, u∈Icc x.1.1 x.2.1.1

theorem Hits.mono (m : Hits xs at_) (sub : xs⊆ys) : Hits ys at_ := by
  obtain ⟨x,h,pos⟩ := m
  exact ⟨x,sub h,pos⟩

theorem plant_frame (off : d∈ps → ¬ Hits xs d.1) :
    (plant g pins fuel xs ps).ret d=pins d := by
  induction fuel generalizing xs ps with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases ps with
      | nil => rfl
      | cons p ps =>
        simp only [plant,TimeM.ret_bind]
        have later := @ih (x::xs) ps (fun m => off (List.mem_cons_of_mem _ m))
        split
        · exact @ih xs (p::ps) (fun m h => off m (h.mono (List.subset_cons_of_subset _ (List.Subset.refl _))))
        next lo =>
          split
          · exact later
          next hi =>
            have ne : d≠p := by
              rintro rfl
              exact off List.mem_cons_self ⟨x,List.mem_cons_self,le_of_not_gt hi,le_of_not_gt lo⟩
            simp only [TimeM.ret_bind,TimeM.ret_pure,Function.update_of_ne ne,later]

theorem attach_frame (off : d∈ps → ¬ Hits xs d.1) :
    (attach g pins xs ps).ret d=pins d := by
  simp only [attach,TimeM.ret_bind]
  exact plant_frame off

end Spine
end DCH.Merger.ReversePatch
