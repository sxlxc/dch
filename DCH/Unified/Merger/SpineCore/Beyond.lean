module
public import DCH.Unified.Merger.SpineCore.GuardOuter
public import DCH.Unified.Merger.SpineCore.Outward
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

open Axis (Tiles)
theorem span (m : Model τ A I x c) (P : History.Pair τ S V H L ss us)
    (one : S = Stu A (!b)) (two : V = Stu A b) :
    ∃ lo hi, Tiles c lo hi (spine x) ∧ lo ≤ P.e.point.1 ∧ P.f.point.1 ≤ hi := by
  subst S V
  let U := (m.strip false).some
  refine ⟨_,_,m.tiles U,?_⟩
  have bound (i : EdgeEquality (Stu A (!b)) (Stu A b) H) :
      i.point.1 ∈ Icc U.e.point.1 U.f.point.1 := by
    let e := Seeding.uncut i P.strip.front
    cases b
    · exact U.reverseRange (Seeding.install e U.strip.back)
    exact U.range (Seeding.install e U.strip.front)
  exact ⟨(bound P.e).1,(bound P.f).2⟩

variable {pre post : List SiteData}

theorem left_extra (m : Model τ A I x c) (one : S = Stu A (!b)) (two : V = Stu A b)
    (cut : spine x = pre ++ z::post) (first : c.lo z = w.faces.p.point.1)
    (lt : l.1 < w.faces.p.point.1) :
    Trace x τ A b false false l 1 (backPtr pre) (.ptr z.addr) := by
  cases pre using List.reverseRecOn with
  | nil =>
    obtain ⟨lo,hi,tiles,start,_⟩ := span m w.pair one two
    rw [cut,List.nil_append] at tiles
    have eq := Cross.first_eq tiles z rfl
    exact (lt.not_ge (first.ge.trans (eq.le.trans (start.trans w.faces.low.1)))).elim
  | append_singleton pre u =>
    rw [back_single]
    have path : spine x = pre ++ u::z::post := by simpa using cut
    have edge := (m.shape.order.adjacent _ _ _ _ path).trans first
    exact .done path (outer_low m (by simp [path]) one two lt edge)

theorem right_extra (m : Model τ A I x c) (one : S = Stu A (!b)) (two : V = Stu A b)
    (cut : spine x = pre ++ z::post) (last : c.hi z = w.faces.q.point.1)
    (lt : w.faces.q.point.1 < r.1) :
    Trace x τ A b false true r 1 (head post) (head post) := by
  cases post with
  | nil =>
    obtain ⟨lo,hi,tiles,_,end_⟩ := span m w.pair one two
    rw [cut] at tiles
    have eq := Cross.last_eq tiles z (by simp)
    exact (lt.not_ge (w.faces.high.2.trans (end_.trans (eq.ge.trans last.le)))).elim
  | cons u post =>
    have path : spine x = (pre++[z]) ++ u::post := by simpa using cut
    have edge := (m.shape.order.adjacent _ _ _ _ cut).symm.trans last
    exact .done path (outer_high m (by simp [path]) one two lt edge)

end Seek

end DCH.Unified.Merger.SpineCore
