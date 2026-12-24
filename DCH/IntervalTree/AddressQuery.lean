module

public import DCH.IntervalTree.AddressCapacity
import Mathlib.Tactic

/-! Query the dynamically updated address table. At a physical node the
routine loads one secondary heap and descends one directory branch. The
layout used in the proof is never constructed by the query. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed
open Parametric Cslib.Algorithms.Lean Sentinels

def branch {α β} (test : ℝ → Bool) (child : Child α → TimeM ℕ β) : Directory α → TimeM ℕ β
  | .tip c => child c
  | .fork _ _ k l r =>
    let out := if test (decode k) then branch test child l else branch test child r
    ⟨out.ret,1+out.time⟩

def descend (look : ℕ → TimeM ℕ (Option Point)) (merge : Option Point → Option Point → Option Point) (x : ℝ) :
    (h : ℕ) → Tree h → TimeM ℕ (Option Point)
  | 0,t =>
    let v := look t.1
    ⟨merge v.ret none,v.time+1+1⟩
  | h+1,t =>
    let a := look t.1
    let b := branch (fun k => decide (x<k)) (fun c => descend look merge x h c.data) t.2.dir
    ⟨merge a.ret b.ret,a.time+b.time+1⟩

def Root.descend (f : ℕ → TimeM ℕ (Option Point)) (merge : Option Point → Option Point → Option Point) (x : ℝ) :
    Root → TimeM ℕ (Option Point)
  | .empty => ⟨none,1⟩
  | .live h t => Addressed.descend f merge x h t

def contact (look : ℕ → TimeM ℕ (Option Point)) (q : Point) :
    (h : ℕ) → Tree h → Option Point → TimeM ℕ (Option Point)
  | 0,t,a =>
    let z := look t.1
    ⟨choose q a z.ret,z.time+1+1⟩
  | h+1,t,a =>
    let z := look t.1
    let next := choose q a z.ret
    let rest := branch (fun k => decide (value q next<↑k)) (fun c => contact look q h c.data next) t.2.dir
    ⟨rest.ret,z.time+1+rest.time⟩

def Root.contact (f : ℕ → TimeM ℕ (Option Point)) (q : Point) :
    Root → Option Point → TimeM ℕ (Option Point)
  | .empty,a => ⟨a,1⟩
  | .live h t,a => Addressed.contact f q h t a

variable {H : Type}

private theorem page_vertical {α} (d : Directory α) (f : H → ℝ → TimeM ℕ (Option Point)) (heap : ℕ → H) (x : ℝ) (child : Child α → Route ℕ) :
    (((decoded (d.page.route child).layout).resident heap).vertical f x) =
      branch (fun k => decide (x<k)) (fun c => ((decoded (child c).layout).resident heap).vertical f x) d := by
  induction d with
  | tip => rfl
  | fork _ _ k l r il ir =>
    by_cases left : x<decode k <;> simp [Directory.page,Page.route,Route.layout,decoded,Layout.resident,Resident.vertical,branch,left,il,ir]

theorem vertical_sim (f : H → ℝ → TimeM ℕ (Option Point)) (heap : ℕ → H) (x : ℝ) (rt : Root) :
    ((decoded rt.layout).resident heap).vertical f x = rt.descend (fun u => f (heap u) x) (lower x) x := by
  cases rt with
  | empty => rfl
  | live h t =>
    change ((decoded (route h t).layout).resident heap).vertical f x = descend _ _ _ h t
    induction h with
    | zero => rfl
    | succ h ih =>
      simp only [route,Route.layout,decoded,Layout.resident,Resident.vertical,page_vertical,descend]
      have eq : (fun c : Child (Tree h) => ((decoded (route h c.data).layout).resident heap).vertical f x) =
          (fun c => descend (fun u => f (heap u) x) (lower x) x h c.data) := funext fun c => ih c.data
      rw [eq]

private theorem page_directional {α} (d : Directory α) (f : H → ℝ → TimeM ℕ (Option Point)) (heap : ℕ → H) (x : ℝ) (child : Child α → Route ℕ) :
    (((decoded (d.page.route child).layout).resident heap).directional f x) =
      branch (fun k => decide (x<k)) (fun c => ((decoded (child c).layout).resident heap).directional f x) d := by
  induction d with
  | tip => rfl
  | fork _ _ k l r il ir =>
    by_cases left : x<decode k <;> simp [Directory.page,Page.route,Route.layout,decoded,Layout.resident,Resident.directional,branch,left,il,ir]

theorem directional_sim (f : H → ℝ → TimeM ℕ (Option Point)) (heap : ℕ → H) (x : ℝ) (rt : Root) :
    ((decoded rt.layout).resident heap).directional f x = rt.descend (fun u => f (heap u) x) (directedLower x) x := by
  cases rt with
  | empty => rfl
  | live h t =>
    change ((decoded (route h t).layout).resident heap).directional f x = descend _ _ _ h t
    induction h with
    | zero => rfl
    | succ h ih =>
      simp only [route,Route.layout,decoded,Layout.resident,Resident.directional,page_directional,descend]
      have eq : (fun c : Child (Tree h) => ((decoded (route h c.data).layout).resident heap).directional f x) =
          (fun c => descend (fun u => f (heap u) x) (directedLower x) x h c.data) := funext fun c => ih c.data
      rw [eq]

private theorem page_contact {α} (d : Directory α) (f : H → Point → TimeM ℕ (Option Point)) (heap : ℕ → H)
    (q : Point) (a : Option Point) (child : Child α → Route ℕ) :
    ((decoded (d.page.route child).layout).resident heap).contact f q a =
      branch (fun k => decide (value q a<↑k)) (fun c => ((decoded (child c).layout).resident heap).contact f q a) d := by
  induction d with
  | tip => rfl
  | fork _ _ k l r il ir =>
    by_cases left : value q a<↑(decode k) <;> simp [Directory.page,Page.route,Route.layout,decoded,Layout.resident,Resident.contact,branch,left,il,ir]

theorem contact_sim (f : H → Point → TimeM ℕ (Option Point)) (heap : ℕ → H) (q : Point) (rt : Root) (a : Option Point) :
    ((decoded rt.layout).resident heap).contact f q a = rt.contact (fun u => f (heap u) q) q a := by
  cases rt with
  | empty => rfl
  | live h t =>
    change ((decoded (route h t).layout).resident heap).contact f q a = contact _ _ h t a
    induction h generalizing a with
    | zero => rfl
    | succ h ih =>
      simp only [route,Route.layout,decoded,Layout.resident,Resident.contact,page_contact,contact]
      have eq (a) : (fun c : Child (Tree h) => ((decoded (route h c.data).layout).resident heap).contact f q a) =
          (fun c => contact (fun u => f (heap u) q) q h c.data a) := funext fun c => ih a c.data
      rw [eq]

end DCH.IntervalTree.BTree.Addressed
