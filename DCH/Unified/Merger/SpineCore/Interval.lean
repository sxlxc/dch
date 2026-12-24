module
public import DCH.Unified.Merger.SpineCore.Order
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open DisjointCoreWindow

/-- An exact tiling with half-open intervals. -/
inductive Interval (c : Columns) : ℝ → ℝ → List SiteData → Prop
  | done {a} : Interval c a a []
  | step {a b z zs} (start : c.lo z = a) (tail : Interval c (c.hi z) b zs) :
      Interval c a b (z::zs)

variable {x : Data} {c : Columns} {a b : ℝ} {z y : SiteData} {zs : List SiteData}

theorem Ordered.follows (ord : Ordered x c) {l r : List SiteData}
    (split : spine x = l ++ z :: r) (m : y ∈ spine x) (eq : c.lo y = c.hi z) :
    ∃ tail, r = y :: tail := by
  have lt := ord.width y m
  have sorted := ord.sorted
  have wz := ord.width z (by simp [split])
  rw [split] at sorted m
  obtain ⟨_,pair,left⟩ := List.pairwise_append.mp sorted
  rcases List.mem_append.mp m with ml|mr
  · have le := left y ml z List.mem_cons_self
    exact (lt.not_ge (le.trans (wz.le.trans_eq eq.symm))).elim
  rcases List.mem_cons.mp mr with rfl|mem
  · exact (lt.ne eq).elim
  cases r with
  | nil => cases mem
  | cons v vs =>
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ⟨_,rfl⟩
    have start := (List.pairwise_cons.mp pair).1 v List.mem_cons_self
    have final := (List.pairwise_cons.mp (List.pairwise_cons.mp pair).2).1 y tail
    have wv := ord.width v (by simp [split])
    exact (wv.not_ge (final.trans (eq.le.trans start))).elim

theorem Interval.extend (ord : Ordered x c) {l r : List SiteData}
    (split : spine x = l ++ z :: r) (tiles : Interval c (c.hi z) b zs)
    (sub : zs ⊆ spine x) : ∃ post, r = zs ++ post := by
  induction zs generalizing l z r with
  | nil => exact ⟨_,rfl⟩
  | cons y ys ih =>
    cases tiles with
    | step eq tail =>
      obtain ⟨more,rfl⟩ := ord.follows split (sub List.mem_cons_self) eq
      obtain ⟨post,rfl⟩ := ih (l:=l++[z]) (z:=y) (r:=more) (by simpa using split)
        tail (fun _ h => sub (.tail _ h))
      exact ⟨_,rfl⟩

theorem Interval.contiguous (tiles : Interval c a b zs) (ord : Ordered x c)
    (sub : zs ⊆ spine x) : ∃ pre post, spine x = pre ++ (zs ++ post) := by
  cases tiles with
  | done => exact ⟨[],_,rfl⟩
  | step _ tail =>
    obtain ⟨l,r,eq⟩ := List.append_of_mem (sub List.mem_cons_self)
    obtain ⟨post,rfl⟩ := tail.extend ord eq (fun _ m => sub (.tail _ m))
    exact ⟨l,post,eq⟩

end DCH.Unified.Merger.SpineCore
