module

public import DCH.IntervalTree.SplitCreditHistory
public import DCH.Parametric.SymbolicSpace
import Mathlib.Tactic

/-! Endpoint credit depends only on the symbolic tree shape, independently of tag values and the real perturbation. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance.SplitCredit
open BTree Kinetic
open scoped Classical
variable {g h b j : ℕ}

variable (tag : Point → ℕ) (η : ℝ) (f : ℕ → ℕ)
open Sentinels

def view (tag : Point → ℕ) (η : ℝ) (h : ℕ) (t : Symbolic.Tree h) :=
  Addressed.forget h (Symbolic.realTree tag η h t)

theorem mass_eq (h : ℕ) (t : Symbolic.Tree h) :
    Cached.mass f h (view tag η h t)=Cached.mass f h (view (fun _ => 0) 0 h t) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    unfold view at *
    simp only [Cached.mass,Addressed.forget,Store.map_entries]
    simp only [Symbolic.realTree,Symbolic.Store.real,
      Store.entries,Symbolic.Page.items_real,List.map_map,Function.comp_def,Child.map,Symbolic.Item.real,ih]

theorem count_eq (h : ℕ) (t : Symbolic.Tree h) :
    (Cached.keys h (view tag η h t)).length=(Cached.keys h (view (fun _ => 0) 0 h t)).length := by
  induction h with
  | zero => rfl
  | succ h ih =>
    unfold view at *
    simp only [Cached.keys,Addressed.forget,Store.map_entries]
    simp only [Symbolic.realTree,Symbolic.Store.real,
      Store.entries,Symbolic.Page.items_real,List.length_flatMap,List.map_map,Function.comp_def,
      Child.map,Symbolic.Item.real,ih]

def balance (j : ℕ) (t : Symbolic.Root) :=
  remaining j (t.real (fun _ => 0) 0).forget

theorem balance_real (j : ℕ) (t : Symbolic.Root) :
    balance j t=remaining j (t.real tag η).forget := by
  cases t with
  | empty => rfl
  | live h t =>
    unfold balance remaining
    have count := count_eq tag η h t
    unfold view at count
    simp only [Symbolic.Root.real,Addressed.Root.forget,Cached.Root.keys,count,spent,weight,Cached.Root.height]
    cases h with
    | zero => rfl
    | succ h =>
      have mass := mass_eq tag η (splitPrice (degree j) (chunkSize j)) h
      simp only [Cached.Root.reserve,Cached.childMass,Addressed.forget,Store.map_entries]
      simp only [Symbolic.realTree,Symbolic.Store.real,Store.entries,Symbolic.Page.items_real,
        List.map_map,Function.comp_def,Child.map,Symbolic.Item.real]
      unfold view at mass
      simp only [mass]

end DCH.IntervalTree.Maintenance.SplitCredit
