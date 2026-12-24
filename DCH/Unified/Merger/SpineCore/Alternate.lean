module
public import DCH.Unified.Merger.SpineCore.Trail
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Axis
open Overlay Historical Seeding Exchange Set
open DisjointCoreWindow.History (Ranges Corresponds)
variable {S T : Finset Point} {G K : Finset Shortcut} {tab : CandidateTable S}
  {other : CandidateTable T} {t : Params} {c : Columns} {d : Bool}
  {e f : EdgeEquality S T G} {i j : EdgeEquality T S K}
  {l h : ℝ} {xs ys zs : List SiteData}

theorem advances (w : Strip e f i j) (start : Opens e i) :
    ∃ (u : EdgeEquality S T G) (v : EdgeEquality T S K), Strip e u i v ∧
      u.point.1 ≤ f.point.1 ∧
      (e.point.1,u.point.1) ∈ realBands (UpperChain S) (UpperChain T) ∧ Opens v u := by
  obtain ⟨u,v,z,le,a|b⟩ := nextBand w
  · have low := (below_of_band w.toGeometry a).2
    have rev : Below S T e.point.1 v.point.1 := by rw [z.hi];exact low
    exact ⟨u,v,z,le,a,at_end z.hi.symm (by rw [z.hi];exact z.width) rev⟩
  have rev := below_of_band w.flip.toGeometry b
  exact (lt_asymm start (at_start w.lo.symm rev.1 rev.2)).elim

theorem alternate {ps : List (HeldSegment T G tab)} {qs : List (HeldSegment S K other)}
    (geo : Exchange.Geometry S T G K) (lo : i.point = e.point) (hi : j.point = f.point)
    (start : Opens e i) (le : e.point.1 ≤ f.point.1)
    (a : Ranges ps e.point.1 f.point.1) (b : Ranges qs i.point.1 j.point.1)
    (fw : OnLane c t d (records ps) xs) (bw : OnLane c t (!d) (records qs) ys) :
    Trail c d e.point.1 f.point.1 xs ys := by
  suffices ∀ n, ps.length + qs.length ≤ n → Trail c d e.point.1 f.point.1 xs ys from
    this _ le_rfl
  intro n
  induction n generalizing S T G K tab other e f i j ps qs xs ys d with
  | zero =>
    intro bound
    have lp : ps = [] := List.length_eq_zero_iff.mp (by omega)
    have lq : qs = [] := List.length_eq_zero_iff.mp (by omega)
    subst ps qs
    rcases le.eq_or_lt with eq|lt
    · cases fw;cases bw
      rw [eq];exact .done
    obtain ⟨_,_,block,m,h,_⟩ := advances ⟨geo,lo,hi,lt⟩ start
    obtain ⟨_,_,bad,_⟩ := a.take block.width m h
    contradiction
  | succ n ih =>
    intro bound
    have rev : Exchange.Geometry T S K G :=
      ⟨by rw [Finset.union_comm];exact geo.gp,geo.dis.symm,geo.back,geo.front⟩
    rcases le.eq_or_lt with eq|lt
    · rw [eq] at a
      rw [lo,hi,eq] at b
      rw [a.done geo] at fw
      rw [b.done rev] at bw
      cases fw;cases bw;rw [eq];exact .done
    obtain ⟨u,v,w,m,h,op⟩ := advances ⟨geo,lo,hi,lt⟩ start
    obtain ⟨cells,tail,eq,more⟩ := a.take w.width m h
    subst ps
    have low := (below_of_band geo h).2
    have opp : Below S T i.point.1 v.point.1 := by rw [lo,w.hi];exact low
    have other_ := b.skip rev w.flip.width.le opp
    refine block cells (by constructor) ?_ le_rfl w.width fw ?_
    · intro y yl yr
      exact (low _ ⟨yl,yr⟩).ne (common w y ⟨yl.le,yr.le⟩)
    intro vs row
    have back : OnLane c t (!!d) (records tail) vs := by simpa
    have lim : v.point.1 ≤ j.point.1 := by rw [w.hi,hi];exact m
    have size : qs.length + tail.length ≤ n := by simp only [List.length_cons] at bound;omega
    have final := ih rev w.hi.symm hi.symm op lim other_ more bw back size
    rw [w.hi,hi] at final
    exact final

end Axis

end DCH.Unified.Merger.SpineCore.Init
