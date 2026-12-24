module

public import DCH.Merger.SearchSpineHome
public import DCH.Merger.GuardLanding
import Mathlib.Tactic

/-! The predecessor in the interleaved list is exactly the active
landing station at every forward-zone query. An opposite-polarity cell
can meet such a query only at one of its two exterior crossings. -/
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

theorem Line.initial (line : Line a b xs) (m : x∈xs) (eq : x.1.1≤a.1) :
    x.1=a := by
  cases line with
  | nil => cases m
  | cons y width rest =>
    rcases List.mem_cons.mp m with rfl|later
    · rfl
    · exact (width.not_ge ((rest.bounds later).1.trans eq)).elim

theorem Line.final_ (line : Line a b xs) (m : x∈xs) (eq : b.1≤x.2.1.1) :
    x.2.1=b := by
  induction line with
  | nil => cases m
  | cons y width rest ih =>
    rcases List.mem_cons.mp m with rfl|later
    · exact rest.increasing.resolve_right (not_lt.mpr eq)
    · exact ih later eq

theorem landing_here (s : Sites table u w) (mem : i∈u::s.records) :
    s.Landing i.point.1 i := ⟨mem,le_rfl,fun _ _ pos => pos⟩

theorem lift_landing {cell : Historical.Cell table i u} (found : ss.Landing at_ j) :
    (Sites.step cell ss).Landing at_ j := by
  have bound : u.point.1≤j.point.1 := by
    rcases List.mem_cons.mp found.mem with rfl|m
    · exact le_rfl
    · exact (ss.record_range _ m).1.le
  refine ⟨List.mem_cons_of_mem _ found.mem,found.le,?_⟩
  intro c m pos
  rcases List.mem_cons.mp m with rfl|m
  · exact cell.width.le.trans bound
  · exact found.last c m pos

theorem land_first {cell : Historical.Cell table i u} (pos : at_∈Ico i.point.1 u.point.1) :
    (Sites.step cell ss).Landing at_ i := by
  refine ⟨List.mem_cons_self,pos.1,?_⟩
  intro c m lo
  rcases List.mem_cons.mp m with rfl|m
  · exact le_rfl
  · rcases List.mem_cons.mp m with rfl|later
    · exact (pos.2.not_ge lo).elim
    · exact (pos.2.not_ge ((ss.record_range _ later).1.le.trans lo)).elim

def preceding (x : Slot) (z : ℝ) := if z<x.2.1.1 then x.1 else x.2.1

theorem slot_lands (path : Sites table u w) (other : Opposite (K:=K) tab path.bands)
    (hit : x∈path.slots++held other) (pos : at_∈Icc x.1.1 x.2.1.1)
    (zone : at_∈forwardZone S T H) :
    ∃j, path.Landing at_ j ∧ preceding x at_=j.point := by
  induction path with
  | done => cases other;cases hit
  | @step a b c cell tail ih =>
    have up (member : ∃j,tail.Landing at_ j ∧ preceding x at_=j.point) :
        ∃j,(Sites.step cell tail).Landing at_ j ∧ preceding x at_=j.point := by
      obtain ⟨j,l,eq⟩ := member
      exact ⟨j,lift_landing l,eq⟩
    cases cell with
    | forward a b arc data width =>
      cases other with
      | forward _ _ more =>
        rcases List.mem_cons.mp hit with eq|later
        · subst x
          change at_∈Icc a.point.1 b.point.1 at pos
          rcases pos.2.eq_or_lt with eq|lt
          · subst at_
            exact ⟨b,landing_here _ (List.mem_cons_of_mem _ List.mem_cons_self),by simp [preceding]⟩
          · exact ⟨a,land_first ⟨pos.1,lt⟩,by simp [preceding,lt]⟩
        · exact up (ih more later)
    | reverse e f width neg =>
      cases other with
      | reverse _ _ i j lo hi cells more =>
        simp only [Sites.slots,Historical.Cell.save,held,Opposite.blocks,flat_cons,List.map_append] at hit
        rcases List.mem_append.mp hit with ordinary|reverse
        · exact up (ih more (List.mem_append_left _ ordinary))
        rcases List.mem_append.mp reverse with here|later
        · have line : Line e.point f.point ((tokens cells).map ready) := by
            rw [←lo,←hi]
            exact held_line cells
          obtain ⟨low,strict,high⟩ := line.bounds here
          rcases (low.trans pos.1).eq_or_lt with eq|after
          · have first_ := line.initial here (pos.1.trans_eq eq.symm)
            have lt := eq.symm.trans_lt (low.trans_lt strict)
            exact ⟨.equality e,land_first ⟨eq.le,eq.symm.trans_lt width⟩,by simp [preceding,lt,first_,SiteEnd.point]⟩
          · have stop_ : f.point.1=at_ :=
              le_antisymm (le_of_not_gt fun before => (neg _ ⟨after,before⟩).not_ge zone) (pos.2.trans high)
            have last_ := line.final_ here (stop_.trans_le pos.2)
            subst at_
            exact ⟨.equality f,landing_here (i:=.equality f) _ (List.mem_cons_of_mem _ List.mem_cons_self),
              by simp [preceding,last_,SiteEnd.point]⟩
        · exact up (ih more (List.mem_append_right _ later))

end Spine
end DCH.Merger.ReversePatch
