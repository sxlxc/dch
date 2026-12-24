module

public import DCH.IntervalTree.SymbolicLayout
import Mathlib.Tactic

/-! Query the maintained symbolic tree using original coordinates. Each
visited binary comparison reads its two stored edge records and computes
the original separator by a constant number of real RAM operations. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic
open Parametric Cslib.Algorithms.Lean BTree

def Page.query {α β : Type} (test : ℝ→Bool) (child : α→TimeM ℕ β) : Page α→TimeM ℕ β
  | .tip a => child a.data
  | .fork _ _ a b l r =>
    let rest := if test (a.center b) then l.query test child else r.query test child
    ⟨rest.ret,40+rest.time⟩

def descend (look : ℕ→TimeM ℕ (Option Point)) (merge : Option Point→Option Point→Option Point) (x : ℝ) :
    (h : ℕ)→Tree h→TimeM ℕ (Option Point)
  | 0,t => let a := look t.1;⟨merge a.ret none,a.time+2⟩
  | h+1,t =>
    let a := look t.1
    let b := t.2.dir.query (fun k => decide (x<k)) (descend look merge x h)
    ⟨merge a.ret b.ret,a.time+b.time+1⟩

def contact (look : ℕ→TimeM ℕ (Option Point)) (q : Point) : (h : ℕ)→Tree h→Option Point→TimeM ℕ (Option Point)
  | 0,t,a => let z := look t.1;⟨choose q a z.ret,z.time+2⟩
  | h+1,t,a =>
    let z := look t.1
    let next := choose q a z.ret
    let b := t.2.dir.query (fun k => decide (value q next < ↑k)) (fun c => contact look q h c next)
    ⟨b.ret,z.time+1+b.time⟩

def Root.descend (look : ℕ→TimeM ℕ (Option Point)) (merge : Option Point→Option Point→Option Point) (x : ℝ) :
    Root→TimeM ℕ (Option Point)
  | .empty => ⟨none,1⟩
  | .live h t => Symbolic.descend look merge x h t

def Root.contact (look : ℕ→TimeM ℕ (Option Point)) (q : Point) : Root→Option Point→TimeM ℕ (Option Point)
  | .empty,a => ⟨a,1⟩
  | .live h t,a => Symbolic.contact look q h t a

def Sim {α : Type*} (a b : TimeM ℕ α) := a.ret=b.ret ∧ a.time≤40*b.time

theorem Page.query_nominal {α β γ : Type} (test : ℝ→Bool) (child : α→TimeM ℕ β) (f : α→γ)
    (other : Child γ→TimeM ℕ β) (tag : Point→ℕ) (t : Page α)
    (ok : ∀ c : Item α, Sim (child c.data) (other (c.real f tag 0))) :
    Sim (t.query test child) (Addressed.branch test other (t.real f tag 0)) := by
  induction t with
  | tip a => exact ok a
  | fork _ _ a b l r il ir =>
    simp only [Sim,Page.query,Page.real,Addressed.branch,a.at_zero,b.at_zero,Leaf.center]
    by_cases c : test (decode ((a.base+b.base)/2))=true <;> simp [c]
    · exact ⟨il.1,by have := il.2;omega⟩
    · exact ⟨ir.1,by have := ir.2;omega⟩

private theorem priced_merge (a b c : ℕ) (h : b≤40*c) : a+b+1≤40*(a+c+1) := by omega
private theorem priced_choose (a b c : ℕ) (h : b≤40*c) : a+1+b≤40*(a+1+c) := by omega

theorem Root.descend_nominal (root : Root) (tag : Point→ℕ) (look : ℕ→TimeM ℕ (Option Point))
    (merge : Option Point→Option Point→Option Point) (x : ℝ) :
    Sim (root.descend look merge x) ((root.real tag 0).descend look merge x) := by
  cases root with
  | empty => exact ⟨rfl,by change 1≤40*1; decide⟩
  | live h t =>
    induction h with
    | zero => exact ⟨rfl,Nat.le_mul_of_pos_left _ (by decide)⟩
    | succ h ih =>
      let p := t.2.dir
      have ⟨v,tm⟩ := p.query_nominal (fun k => decide (x<k)) (Symbolic.descend look merge x h) (realTree tag 0 h)
        (fun c => Addressed.descend look merge x h c.data) tag (fun c => ih c.data)
      refine ⟨congrArg (merge (look t.1).ret) v,?_⟩
      change (look t.1).time+_+1≤40*((look t.1).time+_+1)
      exact priced_merge _ _ _ tm

theorem Root.contact_nominal (root : Root) (tag : Point→ℕ) (look : ℕ→TimeM ℕ (Option Point))
    (q : Point) (a : Option Point) : Sim (root.contact look q a) ((root.real tag 0).contact look q a) := by
  cases root with
  | empty => exact ⟨rfl,by change 1≤40*1; decide⟩
  | live h t =>
    induction h generalizing a with
    | zero => exact ⟨rfl,Nat.le_mul_of_pos_left _ (by decide)⟩
    | succ h ih =>
      let next := choose q a (look t.1).ret
      have ⟨v,tm⟩ := t.2.dir.query_nominal (fun k => decide (value q next<↑k))
        (fun c => Symbolic.contact look q h c next) (realTree tag 0 h) (fun c => Addressed.contact look q h c.data next) tag
        (fun c => ih next c.data)
      refine ⟨v,?_⟩
      change (look t.1).time+1+_≤40*((look t.1).time+1+_)
      exact priced_choose _ _ _ tm

end DCH.IntervalTree.Sentinels.Symbolic
