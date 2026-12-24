module

public import DCH.Merger.ReestablishAttachedMargin
public import DCH.Merger.ReestablishOwnedPieces
public import DCH.Merger.ReestablishEnlarge
import Mathlib.Tactic

/-! Locate the exact reverse streak adjoining an inward guard in the old
paired archives. Its residual outside stream is recovered at the same
band boundary and has its exact old splitter energy. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V}
local notation "Old" => SiteEnd S V G
local notation "F" => EdgeEquality S V G
local notation "E" => EdgeEquality V S K
local notation "U" => discretize V G

structure OwnedMargin (tab : CandidateTable V) (i j : F) where
  lo : E
  hi : E
  start : lo.point=i.point
  stop : hi.point=j.point
  cells : HeldSites tab (.equality lo) (.equality hi)
  negative : ∀ x∈Ioo i.point.1 j.point.1, roof (UpperChain U) x<roof (UpperChain S) x

def OwnedMargin.block {i j : F} (m : OwnedMargin (K:=K) tab i j) : HeldSegment S K tab :=
  ⟨m.lo,m.hi,m.cells⟩

private theorem single_margin {i j : F} (rev : Opposite (K:=K) tab [SiteBand.reversed (.equality i) (.equality j)])
    (neg : ∀ x∈Ioo i.point.1 j.point.1, roof (UpperChain U) x<roof (UpperChain S) x) :
    ∃ m : OwnedMargin tab i j, rev.blocks=[m.block] ∧ m.cells.energy=rev.energy ∧ m.cells.ends=rev.ends := by
  cases rev with | reverse _ _ a b left right cells tail =>
  cases tail
  exact ⟨⟨a,b,left,right,cells,neg⟩,rfl,(Nat.add_zero _).symm,by simp only [Opposite.ends,Finset.union_empty,Finset.insert_eq_of_mem cells.last_end,Finset.insert_eq_of_mem cells.first_end]⟩

theorem Sites.Local.old_left_margin {a b p q : Old} {all : Sites table a b} (s : all.Local p q)
    (saved : Opposite (K:=K) tab s.before.bands) {x : Point} (anchor : x∈upperVertices V) {center : ℝ}
    (begins : a.point.1≤x.1) (choice : Choice false all.certs all.equalities x.1 center p) (inward : x.1<p.point.1) :
    ∃ (i j : F) (head : Sites table a (.equality i)) (prior : Opposite (K:=K) tab head.bands) (m : OwnedMargin tab i j) (w : i.point.1<j.point.1),
      p=.equality j ∧ x.1∈Ioo m.lo.point.1 m.hi.point.1 ∧ s.before.bands=head.bands++[SiteBand.reversed (.equality i) (.equality j)] ∧
      saved.blocks=prior.blocks++[m.block] ∧ saved.energy=prior.energy+m.cells.energy ∧ m.cells.ends⊆saved.ends ∧ saved.ends=prior.ends∪m.cells.ends ∧
      ∃ (eq : p=.equality j), eq ▸ s.before=head.append (.step (.reverse i j w m.negative) (.done _)) := by
  obtain ⟨u,head,margin,bound,pre⟩ := s.left_margin begins choice
  cases margin with
  | same p => exact (inward.not_ge ((owner_before false p).trans bound)).elim
  | inverted i j w neg =>
    have shape : s.before.bands=head.bands++[SiteBand.reversed (.equality i) (.equality j)] := by rw [pre,Sites.append_bands]; rfl
    obtain ⟨front,one,split⟩ := (shape ▸ saved).split_exact
    obtain ⟨m,part,energy,records⟩ := single_margin one neg
    have blocks := Opposite.blocks_cast shape.symm saved
    rw [split,Opposite.append_blocks,part] at blocks
    have old := Opposite.transport shape saved
    rw [split,Opposite.append_energy,Opposite.append_ends] at old
    have low : m.lo.point.1<x.1 := lt_of_le_of_ne ((congrArg Prod.fst m.start).trans_le bound) (fun h => m.lo.no_vertex anchor h.symm)
    refine ⟨i,j,head,front,m,w,rfl,⟨low,inward.trans_eq (congrArg Prod.fst m.stop).symm⟩,shape,blocks.symm,by omega,fun z h => old.2 ▸ Finset.mem_union_right _ (records ▸ h),old.2.symm.trans (congrArg (front.ends∪·) records.symm),rfl,?_⟩
    exact pre

theorem Sites.Local.old_right_margin {a b p q : Old} {all : Sites table a b} (s : all.Local p q)
    (saved : Opposite (K:=K) tab s.after.bands) {x : Point} (anchor : x∈upperVertices V) {center : ℝ}
    (ends_ : x.1≤b.point.1) (choice : Choice true all.certs all.equalities x.1 center q) (inward : q.point.1<x.1) :
    ∃ (i j : F) (tail : Sites table (.equality j) b) (later : Opposite (K:=K) tab tail.bands) (m : OwnedMargin tab i j) (w : i.point.1<j.point.1),
      q=.equality i ∧ x.1∈Ioo m.lo.point.1 m.hi.point.1 ∧ s.after.bands=[SiteBand.reversed (.equality i) (.equality j)]++tail.bands ∧
      saved.blocks=m.block::later.blocks ∧ saved.energy=m.cells.energy+later.energy ∧ m.cells.ends⊆saved.ends ∧ saved.ends=m.cells.ends∪later.ends ∧
      ∃ (eq : q=.equality i), eq ▸ s.after=(Sites.step (.reverse i j w m.negative) (.done _)).append tail := by
  obtain ⟨u,tail,margin,bound,post⟩ := s.right_margin ends_ choice
  cases margin with
  | same q => exact (inward.not_ge (bound.trans (neg_le_neg_iff.mp (owner_before true q)))).elim
  | inverted i j w neg =>
    have shape : s.after.bands=[SiteBand.reversed (.equality i) (.equality j)]++tail.bands := by rw [post,Sites.append_bands]; rfl
    obtain ⟨one,back,split⟩ := (shape ▸ saved).split_exact
    obtain ⟨m,part,energy,records⟩ := single_margin one neg
    have blocks := Opposite.blocks_cast shape.symm saved
    rw [split,Opposite.append_blocks,part] at blocks
    have old := Opposite.transport shape saved
    rw [split,Opposite.append_energy,Opposite.append_ends] at old
    have hi : x.1<m.hi.point.1 := lt_of_le_of_ne (bound.trans_eq (congrArg Prod.fst m.stop).symm) (fun h => m.hi.no_vertex anchor h)
    refine ⟨i,j,tail,back,m,w,rfl,⟨(congrArg Prod.fst m.start).trans_lt inward,hi⟩,shape,blocks.symm,by omega,fun z h => old.2 ▸ Finset.mem_union_left _ (records ▸ h),old.2.symm.trans (congrArg (·∪back.ends) records.symm),rfl,?_⟩
    exact post

end DCH.Merger.Historical
