module
public import DCH.Unified.Merger.SpineCore.Slopes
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

inductive Trail (c : Columns) : Bool → ℝ → ℝ → List SiteData → List SiteData → Prop
  | done {d : Bool} {l : ℝ} : Trail c d l l [] []
  | step {d : Bool} {l h : ℝ} {xs ys : List SiteData} {z : SiteData} (pol : z.polarity = d) (lo : c.lo z = l)
      (lt : l < c.hi z) (tail : Trail c (if z.hi.kind = .equality then !d else d) (c.hi z) h
        (turn z xs ys).1 (turn z xs ys).2) : Trail c d l h (z::xs) ys

def OnLane (c : Columns) (t : Params) (d : Bool) (rs : List (Record tab T G))
    (xs : List SiteData) :=
  List.Forall₂ (fun a z => Corresponds t a z ∧ z.polarity = d ∧
    c.lo z = a.lo.point.1 ∧ c.hi z = a.hi.point.1) rs xs

theorem onLane {rs : List (Record tab T G)} (rows : List.Forall₂ (Corresponds t) rs xs)
    (pol : ∀ z ∈ xs, z.polarity = d) (bounds : Reflects t S T G xs c) :
    OnLane c t d rs xs := by
  induction rows with
  | nil => exact .nil
  | cons a _ ih =>
    exact .cons ⟨a,pol _ List.mem_cons_self,bounds _ List.mem_cons_self _ _ a.low a.high⟩
      (ih (fun _ m => pol _ (.tail _ m)) (fun _ m => bounds _ (.tail _ m)))

def IsEq : SiteEnd S T G → Prop
  | .equality _ => True
  | .selected _ => False

theorem cells_order {p q : SiteEnd S T G} (a : HeldSites tab p q) : p.point.1 ≤ q.point.1 := by
  induction a with
  | done => rfl
  | step u _ ih => exact u.order.1.le.trans ih

theorem block {p q : SiteEnd S T G} {r : ℝ} {rs : List (Record tab T G)}
    (a : HeldSites tab p q) (last : IsEq q)
    (gap : ∀ u : EdgeEquality S T G, l < u.point.1 → u.point.1 < q.point.1 → False)
    (start : l ≤ p.point.1) (pos : p.point.1 < q.point.1)
    (rows : OnLane c t d (stored a ++ rs) xs)
    (rest : ∀ vs, OnLane c t d rs vs → Trail c (!d) q.point.1 r ys vs) :
    Trail c d p.point.1 r xs ys := by
  induction a generalizing xs with
  | done => exact (lt_irrefl _ pos).elim
  | @step p u q cell more ih =>
    rw [stored,List.cons_append] at rows
    unfold OnLane at rows
    cases rows with
    | cons one tail =>
      obtain ⟨corr,pol,lo,hi⟩ := one
      have low := cell.order.1
      refine .step pol lo (low.trans_eq hi.symm) ?_
      rw [hi,turn]
      have hit := corr.high
      change BoundRec.matches t true _ u at hit
      rcases (cells_order more).eq_or_lt with eq|lt
      · have same := SiteEnd.column_injective eq
        subst u
        cases more with
        | done =>
          cases q with
          | selected => contradiction
          | equality => simp only [hit.1,↓reduceIte];exact rest _ tail
        | step a b => exact (a.order.1.not_ge (cells_order b)).elim
      cases u with
      | equality u => exact (gap u (start.trans_lt low) lt).elim
      | selected u =>
        simp only [hit.1,reduceCtorEq,↓reduceIte]
        exact ih last gap (start.trans low.le) lt tail rest

end Axis

end DCH.Unified.Merger.SpineCore.Init
