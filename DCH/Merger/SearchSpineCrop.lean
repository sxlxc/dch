module

public import DCH.Merger.SearchSpinePlant
import Mathlib.Tactic

/-! Exact success and frame conditions for the local attachment
scan. A contact at a shared endpoint can be visited from either side. -/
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

def Ascending (ps : List Point) := ps.Pairwise fun a b => a.1≤b.1

theorem plant_complete {a' : Point} (line : Line a b xs) (total : Line a' c ys)
    (valid : Valid g ys) (sub : xs⊆ys)
    (enough : xs.length+ps.length≤fuel)
    (sorted : Ascending ps) (mem : d∈ps) (hit : Hits xs d.1) :
    Position c xs d.1 ((plant g pins fuel xs ps).ret d) := by
  induction fuel generalizing a xs ps with
  | zero =>
    cases ps with
    | nil => cases mem
    | cons => simp at enough
  | succ n ih =>
    cases line with
    | nil => obtain ⟨x,m,_⟩ := hit; cases m
    | @cons b x xs width tail =>
      cases ps with
      | nil => cases mem
      | cons p ps =>
        obtain ⟨le,order⟩ := List.pairwise_cons.mp sorted
        have same := Line.cons x width tail
        have more (ne : d≠p) : Position c (x::xs) d.1 ((plant g pins n (x::xs) ps).ret d) :=
          ih same sub (by simp only [List.length_cons] at *; omega) order
            ((List.mem_cons.mp mem).resolve_left ne) hit
        simp only [plant,TimeM.ret_bind]
        split
        next later =>
          have lower : p.1≤d.1 := by
            rcases List.mem_cons.mp mem with rfl|m
            · exact le_rfl
            · exact le d m
          have next_ : Hits xs d.1 := by
            obtain ⟨s,m,h⟩ := hit
            rcases List.mem_cons.mp m with rfl|m
            · exact (later.not_ge (lower.trans h.2)).elim
            · exact ⟨s,m,h⟩
          have small := List.subset_cons_of_subset x (List.Subset.refl xs)
          exact (ih tail (fun _ m => sub (small m)) (by simp only [List.length_cons] at *; omega)
            sorted mem next_).mono small
        next before =>
          split
          next early =>
            apply more
            rintro rfl
            obtain ⟨s,m,h⟩ := hit
            exact early.not_ge ((same.bounds m).1.trans h.1)
          next after =>
            simp only [TimeM.ret_bind,TimeM.ret_pure]
            by_cases eq : d=p
            · subst d
              rw [Function.update_self]
              exact ⟨x,List.mem_cons_self,⟨le_of_not_gt after,le_of_not_gt before⟩,
                chooseRef_ok total valid (sub List.mem_cons_self)⟩
            · rw [Function.update_of_ne eq]; exact more eq

theorem attach_complete {a' : Point} (line : Line a b xs) (total : Line a' c ys)
    (valid : Valid g ys) (sub : xs⊆ys) (sorted : Ascending ps)
    (mem : d∈ps) (hit : Hits xs d.1) :
    Position c xs d.1 ((attach g pins xs ps).ret d) := by
  simp only [attach,TimeM.ret_bind]
  exact plant_complete line total valid sub le_rfl sorted mem hit

theorem Line.hits (line : Line a b xs) (lt : a.1<b.1) (pos : at_∈Icc a.1 b.1) :
    Hits xs at_ := by
  induction line with
  | nil => exact (lt_irrefl _ lt).elim
  | @cons b x xs _ tail ih =>
    by_cases le : at_≤x.2.1.1
    · exact ⟨x,List.mem_cons_self,pos.1,le⟩
    · have gt := lt_of_not_ge le
      exact (ih (gt.trans_le pos.2) ⟨gt.le,pos.2⟩).mono
        (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem Hits.range (h : Hits xs at_) (line : Line a b xs) : at_∈Icc a.1 b.1 := by
  obtain ⟨s,m,p⟩ := h
  exact ⟨(line.bounds m).1.trans p.1,p.2.trans (line.bounds m).2.2⟩

end Spine
end DCH.Merger.ReversePatch
