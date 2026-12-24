module

public import DCH.Merger.SearchSpineTrack
public import DCH.Merger.ReverseJobLimits
import Mathlib.Tactic

/-! The endpoints of a buffered reverse repair are the outgoing
and incoming ray coordinates of actual neighbors on the pre-edit
spine. This identifies the precise part of a wing which is skipped. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}
variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {a₀ b₀ i₀ j₀ : SiteEnd S V H} {hist : Sites table a₀ b₀} {part : hist.Local i₀ j₀}
  {prior : Opposite (K:=K) source hist.bands} {written : ℕ} {patch : ArchivePatch part ss written}
  {arr : ColumnArray (UpperChain (discretize T H))} {phaseWork : ℕ}
  {back : ColumnArray (UpperChain T)} {fetch : ReadCross} {phase : PhaseStream patch arr phaseWork}
  {v : SpliceView} {read : GuardAccess} {blocks : List (HeldSegment S K tab)}
  {hd : Opposite (K:=K) source part.before.bands} {md : Opposite (K:=K) source part.live.bands}
  {tl : Opposite (K:=K) source part.after.bands}

open ReverseWing ReverseJobs CreateShortcuts Links
variable {l r' : Point} {m : HeldSegment S K source} {at_ : ℝ}
  {js : List Job} {stream : List (SiteBand S T H)}

theorem old_cells (cv : Cover hist prior xs) (mem : m∈prior.blocks) :
    (tokens m.cells).map ready ⊆ xs := by
  intro x h
  apply cv.2.mem_iff.mpr
  apply List.mem_append_right
  rw [held,flat,List.map_flatMap]
  exact List.mem_flatMap.mpr ⟨m,mem,h⟩

theorem old_negative (hist : Sites table a₀ b₀) (prior : Opposite (K:=K) source hist.bands)
    (mem : m∈prior.blocks) : Ioo m.a.point.1 m.b.point.1 ⊆ reverseZone S V H := by
  induction hist with
  | done => cases prior; cases mem
  | step cell _ ih =>
    cases cell with
    | forward =>
      cases prior with | forward _ _ more => exact ih more mem
    | reverse e f _ neg =>
      cases prior with
      | reverse _ _ i j first last cells more =>
        rcases List.mem_cons.mp mem with h|h
        · subst m
          change Ioo i.point.1 j.point.1 ⊆ _
          rw [first,last]
          exact fun _ pos => neg _ pos
        · exact ih more h

theorem left_pair (fr : FringeInput part prior v l r' T)
    (mem : m∈prior.blocks) (where_ : m.b.point=i₀.point)
    (limit : LeftLimit (T:=T) m at_) (cv : Cover hist prior xs) :
    ∃x∈xs,∃y∈xs,x.2.1=y.1 ∧ y.2.1=i₀.point ∧ x.2.2.2.1.right=at_ ∧
      m.a.point.1≤x.1.1 ∧ at_< i₀.point.1 ∧ at_<x.2.1.1 := by
  have sub := old_cells cv mem
  obtain ⟨i,a,b,lt,_,ord,eq,rfl,_,t,c,arc,cells⟩ := limit
  have edge := fr.edit.old_left_link fr.left
  have before : i.origin.1<v.old.1 :=
    lt.trans ((congrArg Prod.fst where_).trans_lt (fr.first.bound edge.2.2.1))
  have earlier : i.origin.1≤l.1 := le_of_not_gt fun inside =>
    before.not_ge (edge.2.2.2 i.origin i.rays.vertex inside)
  have out := (exterior fr eq (.inl (ord.1.trans_le earlier))).2
  have hit : b.toRight.1< i.origin.1 := by
    rw [out]
    cases a with
    | equality => exact ord.1
    | selected d => exact (show d.right.1< i.left.1 from ord.2).trans_le i.origin_mem.1
  rw [cells,tokens_append,tokens_append,List.append_assoc,List.map_append] at sub
  refine ⟨_,sub (List.mem_append_right _ List.mem_cons_self),
    _,sub (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)),rfl,where_,?_,
    t.order,hit.trans (lt.trans_eq (congrArg Prod.fst where_)),hit⟩
  rw [out]
  cases a <;> rfl

theorem right_pair (fr : FringeInput part prior v l r' T)
    (mem : m∈prior.blocks) (where_ : m.a.point=j₀.point)
    (limit : RightLimit (T:=T) m at_) (cv : Cover hist prior xs) :
    ∃x∈xs,∃y∈xs,x.2.1=y.1 ∧ x.1=j₀.point ∧ y.2.2.2.2.left=at_ ∧
      y.2.1.1≤m.b.point.1 ∧ j₀.point.1<at_ ∧ y.1.1<at_ := by
  have sub := old_cells cv mem
  obtain ⟨i,a,b,lt,_,ord,eq,rfl,_,c,t,arc,cells⟩ := limit
  have edge := fr.edit.old_right_link fr.right
  have later : v.old.1< i.origin.1 :=
    (neg_lt_neg_iff.mp (fr.last.bound (neg_lt_neg edge.2.2.1))).trans ((congrArg Prod.fst where_.symm).trans_lt lt)
  have after : r'.1≤ i.origin.1 := edge.2.2.2 i.origin i.rays.vertex later
  have out := (exterior fr eq (.inr (after.trans_lt ord.1))).1
  have hit : i.origin.1<b.toLeft.1 := by
    rw [out]
    cases a with
    | equality => exact ord.1
    | selected d => exact i.origin_mem.2.trans_lt (show i.right.1<d.left.1 from ord.2)
  rw [cells] at sub
  refine ⟨_,sub List.mem_cons_self,_,sub (List.mem_cons_of_mem _ List.mem_cons_self),rfl,where_,?_,
    t.order,((congrArg Prod.fst where_.symm).trans_lt lt).trans hit,hit⟩
  rw [out]
  cases a <;> rfl

end Spine
end DCH.Merger.ReversePatch
