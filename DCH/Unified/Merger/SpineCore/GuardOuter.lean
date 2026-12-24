module
public import DCH.Unified.Merger.SpineCore.GuardGap
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Seek
open Overlay Historical Set GuardIndex Init
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {v : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners v}
  {a e p q : SiteEnd S V H} {table : CandidateTable S} {d : Bool} {y mid : ℝ}
  {A I : Inputs} {x : Data} {b : Bool} {c : Columns} {z : SiteData}
open Cross (Stu Model)
variable {w : History.Guarded τ S V T H L ss us v l r own} {query : Point} {bound : ℝ}

theorem extra (m : Model τ A I x c) (mz : z ∈ spine x)
    (same : S = Stu A (!b)) (other : V = Stu A b)
    (sign : Gap S V d query.1 bound) (lt : key d query.1 < key d bound)
    (edge : Pin.column c (!d) z = bound)
    (away : ∀ a ∈ upperVertices V, key d query.1 < key d a.1 → key d bound ≤ key d a.1) :
    Test τ A b false d query z true true := by
  subst S V
  have pol := gap_side m mz sign lt edge
  apply Test.reverse m mz pol
  simp only [iff_true]
  by_contra! bad
  have width : key d (Pin.column c d z) < key d bound := by
    rw [←edge]
    cases d
    · exact m.shape.order.width z mz
    exact neg_lt_neg (m.shape.order.width z mz)
  obtain ⟨e,_,col⟩ := m.endpoint mz pol d
  rw [col] at bad width
  cases e with
  | selected k => exact width.not_ge (away _ k.rays.vertex bad)
  | equality i =>
    let P := (m.strip b).some
    exact (sign _ ⟨bad,width⟩).ne (Seeding.common P.strip i (P.range i))

theorem outer_low (m : Model τ A I x c) (mz : z ∈ spine x)
    (same : S = Stu A (!b)) (other : V = Stu A b)
    (lt : l.1 < w.faces.p.point.1) (edge : c.hi z = w.faces.p.point.1) :
    Test τ A b false false l z true true :=
  extra m mz same other (gap w.pair w.faces.first w.faces.low lt) lt edge
    (fun _ mem h => w.faces.left.le.trans
      ((w.facts.valid.old_left_link w.facts.west).2.2.2 _ mem h))

theorem outer_high (m : Model τ A I x c) (mz : z ∈ spine x)
    (same : S = Stu A (!b)) (other : V = Stu A b)
    (lt : w.faces.q.point.1 < r.1) (edge : c.lo z = w.faces.q.point.1) :
    Test τ A b false true r z true true := by
  have k := neg_lt_neg lt
  refine extra m mz same other (gap w.pair w.faces.last w.faces.high k) k edge ?_
  intro a mem h
  apply neg_le_neg
  exact le_of_not_gt fun bad => (neg_lt_neg_iff.mp h).not_ge
    ((w.facts.valid.old_right_link w.facts.east).2.2.2 _ mem (w.faces.right.trans bad))

end Seek

end DCH.Unified.Merger.SpineCore
