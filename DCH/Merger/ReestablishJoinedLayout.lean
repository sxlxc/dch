module

public import DCH.Merger.ReestablishFringeInput
public import DCH.Merger.ReestablishReverseRange
import Mathlib.Tactic

/-! A joined fringe identifies its two old negative bands in the original
forward stream. The optional outer streams keep their exact reverse energy
and the old records used by both margins belong to the represented index. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V}
variable {v : SpliceView} {l r : Point}
local notation "Old" => SiteEnd S V G
local notation "F" => EdgeEquality S V G
local notation "U" => discretize V G

structure JoinedLayout {a b p q : Old} {all : Sites table a b} (s : all.Local p q) (prior : Opposite (K:=K) tab all.bands) (l r : Point) where
  a₀ : F
  a₁ : F
  b₀ : F
  b₁ : F
  beginEq : p=.equality a₁
  endEq : q=.equality b₀
  expanded : Expanded s
  start : expanded.low=.equality a₀
  stop : expanded.high=.equality b₁
  head : Opposite (K:=K) tab expanded.front.bands
  tail : Opposite (K:=K) tab expanded.back.bands
  left : OwnedMargin tab a₀ a₁
  right : OwnedMargin tab b₀ b₁
  leftInside : l.1∈Ioo left.lo.point.1 left.hi.point.1
  rightInside : r.1∈Ioo right.lo.point.1 right.hi.point.1
  leftOwned : left.cells.ends⊆ends prior.selections prior.crossings
  rightOwned : right.cells.ends⊆ends prior.selections prior.crossings
  segment : ∃mid,prior.blocks=head.blocks++(left.block::(mid++right.block::tail.blocks))
  stored : left.block∈prior.blocks ∧ right.block∈prior.blocks
  energy : head.energy+left.cells.energy+right.cells.energy+tail.energy≤prior.energy
  covers : ∀ c∈prior.selections, c.origin∈head.selections.image PointCertificate.origin ∨ c.origin∈left.cells.origins ∨
    c.origin∈right.cells.origins ∨ c.origin∈tail.selections.image PointCertificate.origin ∨ c.origin.1∈Ioo l.1 r.1

theorem FringeInput.join_layout {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) tab all.bands}
    (h : FringeInput s prior v l r T) (low : l.1<p.point.1) (high : q.point.1<r.1) : Nonempty (JoinedLayout s prior l r) := by
  obtain ⟨head,core,tail,blocks,bank,names⟩ := s.cut_archive prior
  obtain ⟨i,j,front,outer,m,w,eq,atL,_,frontBlocks,leftBank,leftMarks,headNames,_,pre⟩ := s.old_left_margin head (h.edit.old_left_link h.left).1 h.low.1 h.first low
  obtain ⟨k,n,back,last,z,w',eq',atR,_,backBlocks,rightBank,rightMarks,tailNames,_,post⟩ := s.old_right_margin tail (h.edit.old_right_link h.right).2.1 h.high.2 h.last high
  subst p q
  let expanded : Expanded s := ⟨.equality i,.equality n,front,back,.inverted i j w m.negative,.inverted k n w' z.negative,pre,post⟩
  have subL : head.ends⊆ends prior.selections prior.crossings := by rw [←prior.record_index,names]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have subR : tail.ends⊆ends prior.selections prior.crossings := by rw [←prior.record_index,names]; exact Finset.subset_union_right
  refine ⟨⟨i,j,k,n,rfl,rfl,expanded,rfl,rfl,outer,last,m,z,atL,atR,leftMarks.trans subL,rightMarks.trans subR,?_,?_,by omega,?_⟩⟩
  · refine ⟨core.blocks,?_⟩
    rw [blocks,frontBlocks,backBlocks]
    simp only [List.append_assoc,List.singleton_append]
  · rw [blocks,frontBlocks,backBlocks];simp
  intro c hit
  have record := (prior.selection_iff c).mp hit
  rw [names,headNames,tailNames] at record
  rcases Finset.mem_union.mp record with mid|right
  · rcases Finset.mem_union.mp mid with left|middle
    · rcases Finset.mem_union.mp left with front|margin
      · exact .inl (Finset.mem_image_of_mem _ ((outer.selection_iff c).mpr front))
      · exact .inr (.inl ((m.cells.recorded_origin c margin).resolve_right (by simp)))
    · have extent := s.live.reverse_range core middle
      exact .inr (.inr (.inr (.inr ⟨low.trans_le extent.1,extent.2.trans_lt high⟩)))
  · rcases Finset.mem_union.mp right with margin|back
    · exact .inr (.inr (.inl ((z.cells.recorded_origin c margin).resolve_right (by simp))))
    · exact .inr (.inr (.inr (.inl (Finset.mem_image_of_mem _ ((last.selection_iff c).mpr back)))))

end DCH.Merger.Historical
