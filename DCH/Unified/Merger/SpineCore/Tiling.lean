module
public import DCH.Unified.Merger.SpineCore.Alternate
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

inductive Tiles (c : Columns) : ℝ → ℝ → List SiteData → Prop
  | nil {a} : Tiles c a a []
  | cons {a b : ℝ} {z : SiteData} {us : List SiteData} (lo : c.lo z = a)
      (lt : a < c.hi z) (tail : Tiles c (c.hi z) b us) : Tiles c a b (z::us)

theorem Trail.exact_ {n : ℕ} (path : Trail c d l h xs ys) (fuel : xs.length + ys.length ≤ n) :
    Tiles c l h (interleave n xs ys) ∧
      (interleave n xs ys).filter (fun z => z.polarity == d) = xs ∧
      (interleave n xs ys).filter (fun z => z.polarity == !d) = ys := by
  induction path generalizing n with
  | done => cases n <;> exact ⟨.nil,rfl,rfl⟩
  | @step d a b us vs z pol lo lt tail ih =>
    cases n with
    | zero => simp at fuel
    | succ n =>
      rw [List.length_cons] at fuel
      simp only [interleave]
      by_cases k : z.hi.kind = .equality
      · simp only [turn,k,↓reduceIte,Bool.not_not] at ih ⊢
        obtain ⟨tiles,v,u⟩ := ih (n:=n) (by omega)
        exact ⟨.cons lo lt tiles,by simp [pol,u],by simp [pol,v]⟩
      simp only [turn,k,↓reduceIte] at ih ⊢
      obtain ⟨tiles,u,v⟩ := ih (n:=n) (by omega)
      exact ⟨.cons lo lt tiles,by simp [pol,u],by simp [pol,v]⟩

theorem Tiles.range (tiles : Tiles c l h zs) :
    l ≤ h ∧ ∀ z ∈ zs, l ≤ c.lo z ∧ c.lo z < c.hi z ∧ c.hi z ≤ h := by
  induction tiles with
  | nil => exact ⟨le_rfl,by simp⟩
  | cons a b _ ih =>
    refine ⟨b.le.trans ih.1,?_⟩
    intro z m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨a.ge,a.trans_lt b,ih.1⟩
    exact ⟨b.le.trans (ih.2 z m).1,(ih.2 z m).2⟩

theorem Tiles.sorted (tiles : Tiles c l h zs) : zs.Pairwise (fun z y => c.hi z ≤ c.lo y) := by
  induction tiles with
  | nil => exact .nil
  | cons _ _ tail ih => exact .cons (fun z m => (tail.range.2 z m).1) ih

theorem Tiles.neighbors {z y : SiteData} (tiles : Tiles c l h (xs ++ z::y::ys)) :
    c.hi z = c.lo y := by
  induction xs generalizing l with
  | nil =>
    cases tiles with
    | cons _ _ tail => cases tail with
      | cons eq => exact eq.symm
  | cons a xs ih =>
    cases tiles with
    | cons _ _ tail => exact ih tail

theorem Tiles.ordered {x : Data} (tiles : Tiles c l h (spine x)) : Ordered x c := by
  refine ⟨fun z m => (tiles.range.2 z m).2.1,tiles.sorted,?_⟩
  intro xs z y ys eq
  rw [eq] at tiles
  exact tiles.neighbors

end Axis

end DCH.Unified.Merger.SpineCore.Init
