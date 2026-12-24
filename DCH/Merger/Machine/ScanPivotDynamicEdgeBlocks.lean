module

public import DCH.Merger.Machine.ScanPivotDynamicStrictBlocks
public import DCH.Merger.ReestablishMarginSource
import Mathlib.Tactic

/-! Read one old margin exactly when that guard is inward. Every surviving block outside this detachment is on the unedited side of its neighboring source record. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open OracleArray Overlay Historical
open scoped Classical

namespace Gaps
open GuardIndex
variable {S T V : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
  {source : CandidateTable V} {dest : CandidateTable T} {lo hi : Point} {v : SpliceView}
  {a b p q : SiteEnd S V G} {hist : Sites table a b} {part : hist.Local p q}
  {old : Opposite (K:=K) source hist.bands}
  {m n : HeldSegment S K source} {result next : List (HeldSegment S K dest)}
local notation "Segment" => HeldSegment S K source
variable {u z : Option (HeldSegment S K source)}

inductive Left (v : SpliceView) (p : Point) (was : List Segment) : Option Segment → Prop
  | closed (off : inward v false p=false) : Left v p was none
  | opened {m : Segment} (on_ : inward v false p=true) (mem : m∈was) (key : m.b.point=p) : Left v p was (some m)

inductive Right (v : SpliceView) (q : Point) (was : List Segment) : Option Segment → Prop
  | closed (off : inward v true q=false) : Right v q was none
  | opened {n : Segment} (on_ : inward v true q=true) (mem : n∈was) (key : n.a.point=q) : Right v q was (some n)

theorem before_block (fr : FringeInput part old v lo hi T)
    (front : Opposite (K:=K) source part.before.bands)
    (sub : front.blocks⊆old.blocks) (arm : Left v p.point old.blocks u) :
    ∃xs,front.blocks=xs++u.toList ∧ (∀m∈xs,m.b.point.1≤lo.1) ∧
      part.before.spans=xs.length+(inward v false p.point).toNat := by
  rw [part.before.spans_blocks front]
  cases arm with
  | closed off =>
    refine ⟨front.blocks,by simp,?_,by simp [off]⟩
    intro x mem
    have stop : p.point.1≤lo.1 := by simpa [inward,fr.left] using off
    exact ((ordered part.before front).1 _ mem).2.2.trans stop
  | @opened m on_ mem key =>
    have start : lo.1<p.point.1 := by simpa [inward,fr.left] using on_
    obtain ⟨i,j,head,held,margin,_,shape,inside,_,eq,_⟩ := part.old_left_margin front
      (fr.edit.old_left_link fr.left).1 fr.low.1 fr.first start
    have stop : margin.block.b.point=p.point := margin.stop.trans (by rw [shape];rfl)
    have same : m=margin.block := unique_segment (hist:=hist) mem
      (sub (by rw [eq]; simp)) (.inr (key.trans stop.symm))
    refine ⟨held.blocks,by rw [same]; exact eq,?_,by simp [eq,on_]⟩
    intro x placed
    have le : x.b.point.1≤ i.point.1 := ((ordered head held).1 _ placed).2.2
    exact le.trans ((congrArg Prod.fst margin.start.symm).trans_le inside.1.le)

theorem after_block (fr : FringeInput part old v lo hi T)
    (back : Opposite (K:=K) source part.after.bands)
    (sub : back.blocks⊆old.blocks) (arm : Right v q.point old.blocks z) :
    ∃ys,back.blocks=z.toList++ys ∧ (∀m∈ys,hi.1≤m.a.point.1) ∧
      part.after.spans=(inward v true q.point).toNat+ys.length := by
  rw [part.after.spans_blocks back]
  cases arm with
  | closed off =>
    refine ⟨back.blocks,by simp,?_,by simp [off]⟩
    intro x mem
    have start : hi.1≤q.point.1 := by simpa [inward,fr.right] using off
    exact start.trans ((ordered part.after back).1 _ mem).1
  | @opened n on_ mem key =>
    have stop : q.point.1<hi.1 := by simpa [inward,fr.right] using on_
    obtain ⟨i,j,tail,held,margin,_,shape,inside,_,eq,_⟩ := part.old_right_margin back
      (fr.edit.old_right_link fr.right).2.1 fr.high.2 fr.last stop
    have start : margin.block.a.point=q.point := margin.start.trans (by rw [shape];rfl)
    have same : n=margin.block := unique_segment (hist:=hist) mem
      (sub (by rw [eq]; simp)) (.inl (key.trans start.symm))
    refine ⟨held.blocks,by rw [same]; exact eq,?_,by simp [eq,on_,Nat.add_comm]⟩
    intro x placed
    have le : j.point.1≤x.a.point.1 := ((ordered tail held).1 _ placed).1
    exact (inside.2.le.trans_eq (congrArg Prod.fst margin.stop)).trans le

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
