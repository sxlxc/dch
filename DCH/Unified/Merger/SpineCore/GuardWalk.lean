module
public import DCH.Unified.Merger.SpineCore.Beyond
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
variable {pre post seg : List SiteData}

theorem walk_left (m : Model τ A I x c) (one : S = Stu A (!b)) (two : V = Stu A b)
    (cut : spine x = pre ++ (seg ++ post)) (len : seg.length ≤ 24)
    (first : ∀ u ∈ seg.head?, c.lo u = w.faces.p.point.1)
    (mark : ∀ u ∈ seg, Tests w A b c u) (ne : seg ≠ []) :
    Trace x τ A b false false l 25 (backPtr (pre ++ seg)) (head (seg ++ post)) := by
  cases seg with
  | nil => contradiction
  | cons u us =>
    have eq := first u rfl
    have path : spine x = pre ++ u::(us ++ post) := cut
    obtain ⟨hit,rev,test,cond,ok⟩ := (mark u List.mem_cons_self).1
    have stop : Trace x τ A b false false l 2 (.ptr u.addr) (.ptr u.addr) := by
      cases hit
      · have lt : l.1 < w.faces.p.point.1 :=
          lt_of_not_ge fun bad => Bool.false_ne_true (cond.mpr ⟨eq,bad⟩)
        exact .step path test (left_extra m one two path eq lt)
      obtain rfl := ok rfl
      exact .done path test
    have init : Trace x τ A b false false l 2 (backPtr (pre++[u])) (.ptr u.addr) := by
      rw [back_single];exact stop
    have chain : spine x = (pre++[u]) ++ (us ++ post) := by simpa using cut
    have skip (t) (mt : t ∈ us) : Skip τ A b false l t := by
      obtain ⟨h,r,has,iff_,_⟩ := (mark t (.tail _ mt)).1
      have ord := m.shape.order.sorted
      rw [path] at ord
      have le := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 t
        (List.mem_append_left _ mt)
      have lt := (m.shape.order.width u (by simp [path])).trans_le le
      cases h
      · exact ⟨r,has⟩
      exact (lt.ne (eq.trans (iff_.mp rfl).1.symm)).elim
    have go := west chain skip init
    rw [List.append_assoc,List.singleton_append] at go
    exact go.weaken (by simp at len;omega)

theorem walk_right (m : Model τ A I x c) (one : S = Stu A (!b)) (two : V = Stu A b)
    (cut : spine x = pre ++ (seg ++ post)) (len : seg.length ≤ 24)
    (last : ∀ u ∈ seg.getLast?, c.hi u = w.faces.q.point.1)
    (mark : ∀ u ∈ seg, Tests w A b c u) (ne : seg ≠ []) :
    Trace x τ A b false true r 25 (head (seg ++ post)) (head post) := by
  cases seg using List.reverseRecOn with
  | nil => contradiction
  | append_singleton us u =>
    have eq := last u (by simp)
    have path : spine x = (pre ++ us) ++ u::post := by simpa using cut
    obtain ⟨hit,rev,test,cond,ok⟩ := (mark u (by simp)).2
    have stop : Trace x τ A b false true r 2 (head (u::post)) (head post) := by
      cases hit
      · have lt : w.faces.q.point.1 < r.1 :=
          lt_of_not_ge fun bad => Bool.false_ne_true (cond.mpr ⟨eq,neg_le_neg bad⟩)
        exact .step path test (right_extra m one two path eq lt)
      obtain rfl := ok rfl
      exact .done path test
    have chain : spine x = pre ++ (us ++ u::post) := by simpa using cut
    have skip (t) (mt : t ∈ us) : Skip τ A b true r t := by
      obtain ⟨h,a,has,iff_,_⟩ := (mark t (List.mem_append_left _ mt)).2
      have ord := m.shape.order.sorted
      rw [path] at ord
      have le := (List.pairwise_append.mp ord).2.2 t (List.mem_append_right _ mt) u List.mem_cons_self
      have lt := le.trans_lt (m.shape.order.width u (by simp [path]))
      cases h
      · exact ⟨a,has⟩
      exact (lt.ne ((iff_.mp rfl).1.trans eq.symm)).elim
    rw [List.append_assoc,List.singleton_append]
    exact (east chain skip stop).weaken (by simp at len;omega)

end Seek

end DCH.Unified.Merger.SpineCore
