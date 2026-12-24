module

public import DCH.Merger.SearchSpineTrim
public import DCH.Merger.SearchSpineCover
public import DCH.Merger.SearchSpineBorder
import Mathlib.Tactic

/-! Project the retained wings onto the interleaved list. No search for the first or last occurrence is required. -/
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

variable {dir : Bool}

theorem LeftEdge.split (e : LeftEdge b dir mid zs) (line : Line a b xs)
    (perm : xs.Perm (ys++(flat (was++mid)).map ready)) :
    ∃q pre removed, xs=pre++removed ∧ Line a q pre ∧ Line q b removed ∧
      Near removed dir q b ∧ pre.Perm (ys++(flat was++zs).map ready) := by
  cases e with
  | shut =>
    simp only [List.append_nil] at perm ⊢
    exact ⟨_,xs,[],(List.append_nil _).symm,line,.nil _,.same _,perm⟩
  | @shield m _ x y key cells =>
    have data : Line m.a.point b ((tokens m.cells).map ready) :=
      key ▸ held_line m.cells
    rw [cells,List.map_append] at data
    obtain ⟨q,_,pair⟩ := data.split
    have old : xs.Perm ((ys++(flat was++zs).map ready)++[ready x,ready y]) := by
      rw [flat_append,flat_single,cells] at perm
      simpa only [List.map_append,List.map_cons,List.map_nil,List.append_assoc] using perm
    obtain ⟨zs,eq,keep,near,new⟩ := trimLeft line pair old
    exact ⟨q,zs,_,eq,keep,pair,near,new⟩

theorem RightEdge.split (e : RightEdge a dir mid zs) (line : Line a b xs)
    (perm : xs.Perm (ys++(flat (mid++was)).map ready)) :
    ∃q post removed, xs=removed++post ∧ Line a q removed ∧ Line q b post ∧
      Near removed dir a q ∧ post.Perm (ys++(zs++flat was).map ready) := by
  cases e with
  | shut =>
    simp only [List.nil_append] at perm ⊢
    exact ⟨_,xs,[],rfl,.nil _,line,.same _,perm⟩
  | @shield m _ x y key cells =>
    have data : Line a m.b.point ((tokens m.cells).map ready) :=
      key ▸ held_line m.cells
    rw [cells,List.map_append] at data
    obtain ⟨q,pair,_⟩ := data.split
    have old : xs.Perm ([ready x,ready y]++(ys++(zs++flat was).map ready)) := by
      rw [flat_append,flat_single,cells,List.append_assoc,List.map_append] at perm
      exact perm.trans (List.perm_append_comm_assoc ..)
    obtain ⟨zs,eq,keep,near,new⟩ := trimRight line pair old
    exact ⟨q,zs,_,eq,pair,keep,near,new⟩

end Spine
end DCH.Merger.ReversePatch
